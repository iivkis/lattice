//! `Arr[T, n]` is a `Copy`/`Pod` value (§4.1), so an update *through* it is a
//! copy, not a second handle on one buffer (DEVIATIONS D-132).
//!
//! The record named three symptoms; each one has a test here with the number the
//! program must print, on every executor that can run it:
//!
//! * `bump(a, 1, 99)` with `a: Arr[u32, 4]` answered `99099`: the callee's
//!   `a.with(i, v)` wrote through its parameter into the caller's array, and the
//!   caller read the callee's write. Now the update lands in a copy of the value
//!   and `a[1]` stays `2` (`an_array_update_does_not_reach_the_callers_array`).
//! * `a.with(1, 99)` with an *unsuffixed* literal answered `2002`: the value was
//!   lowered before the element type was known, stayed an `i64`, and the update
//!   wrote eight bytes at an `i64` stride into a `u32` array — outside the slot it
//!   named. `with`/`set` now type their index as `usize` and their value as the
//!   element, and the erasure stores four bytes
//!   (`an_unsuffixed_literal_writes_the_element_type`).
//! * `selection_sort(back, 4)` left `back` sorted: the sort's `swap_at` wrote in
//!   place into storage its caller still held. `swap_at` now takes `own Arr`, so a
//!   plain argument is copied once at the call and `back` is untouched
//!   (`selection_sort_leaves_its_argument_alone`).
//!
//! The rule the two halves share: an `own` array is the single handle on its
//! storage, so it is updated in place; a plain array is a value, so it is
//! duplicated before it is written — by `with`/`set`, and on the way into an `own`
//! parameter, which is where a callee is licensed to write. Both halves are
//! measured below: the LIR of an `own` receiver carries no copy, the LIR of a
//! plain one carries `CopyArr`.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-d132-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// One run of `lat run`, with the JIT switched on or off. The JIT's own counters
/// are not read here: this file is about the answer, and a program with a `Cap`
/// runs interpreted on both legs — `array_after_call.rs` is where the counters
/// are the point.
fn run_leg(name: &str, src: &str, jit: &str) -> String {
    let p = scratch(name, src);
    let o = Command::new(BIN)
        .arg("run")
        .arg(p.to_str().unwrap())
        .env("LAT_JIT", jit)
        .output()
        .expect("run lat");
    assert_eq!(o.status.code(), Some(0), "LAT_JIT={jit}: {}", text(&o));
    String::from_utf8_lossy(&o.stdout).trim_end().to_string()
}

/// The program's answer on both legs of `lat run`: the interpreter, and the
/// interpreter plus the generator.
fn both_legs(name: &str, src: &str) -> (String, String) {
    (run_leg(name, src, "0"), run_leg(name, src, "1"))
}

fn view_lir(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = Command::new(BIN)
        .args(["view", p.to_str().unwrap(), "--lir"])
        .output()
        .expect("run lat");
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    text(&o)
}

/// A by-value `Arr[u32, 4]` parameter, updated with `with` and returned. The
/// caller still holds its own `a`, and the answer packs the callee's element
/// (high digits) with the caller's (low digit): `99 2` is the fixed answer,
/// `99 99` is the recorded one.
const BUMP: &str = r#"pub fn bump(a: Arr[u32, 4], i: usize, v: u32) -> Arr[u32, 4]
  requires i < 4
  ensures true
  eff() cost(work <= 8)
{
  a.with(i, v)
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 256)
{
  let a: Arr[u32, 4] = [1u32, 2u32, 3u32, 4u32];
  let b = bump(a, 1, 99u32);
  println!("{} {}", b[1], a[1]);
  0
}
"#;

#[test]
fn an_array_update_does_not_reach_the_callers_array() {
    let (vm, jit) = both_legs("bump", BUMP);
    for (leg, out) in [("vm", &vm), ("jit", &jit)] {
        assert_eq!(
            out, "99 2\n0",
            "{leg} let the callee write through its parameter: {out}"
        );
    }
}

/// The same update with the literal left unsuffixed. Before the fix the value was
/// an `i64` and the store wrote eight bytes at the wrong stride, so the copy came
/// back unchanged and the answer was `2 2` on both legs — a wrong answer the two
/// executors agreed on, which differential execution cannot see.
const LITERAL: &str = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 256)
{
  let a: Arr[u32, 4] = [1u32, 2u32, 3u32, 4u32];
  let b = a.with(1, 99);
  println!("{} {}", b[1], a[1]);
  0
}
"#;

#[test]
fn an_unsuffixed_literal_writes_the_element_type() {
    let (vm, jit) = both_legs("literal", LITERAL);
    for (leg, out) in [("vm", &vm), ("jit", &jit)] {
        assert_eq!(out, "99 2\n0", "{leg} lost the literal update: {out}");
    }
    let lir = view_lir("literal-lir", LITERAL);
    let update = lir
        .lines()
        .find(|l| l.contains("= Update {"))
        .unwrap_or_else(|| panic!("no update in the LIR:\n{lir}"));
    assert!(
        update.contains("bits: 32"),
        "the update stores the declared element width, not the literal's: {update}"
    );
    assert!(
        update.contains("ty: Int { bits: 32, signed: false }, result: Arr"),
        "the stored value and the element agree: {update}"
    );
}

/// A plain argument handed to an `own Arr` parameter is the case where a callee
/// may legitimately write: only a copy keeps the caller's array intact. `a` and
/// `b` name the same storage after `let b = a`, so without the copy at the call
/// the answer would be `99 99`.
const OWN_ARG: &str = r#"pub fn take(a: own Arr[u32, 4], i: usize, v: u32) -> Arr[u32, 4]
  requires i < 4
  eff() cost(work <= 8)
{
  a.with(i, v)
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 512)
{
  let a: Arr[u32, 4] = [1u32, 2u32, 3u32, 4u32];
  let b = a;
  let c = take(b, 1, 99u32);
  println!("{} {}", c[1], a[1]);
  0
}
"#;

#[test]
fn an_own_parameter_is_handed_a_copy() {
    let (vm, jit) = both_legs("own-arg", OWN_ARG);
    for (leg, out) in [("vm", &vm), ("jit", &jit)] {
        assert_eq!(
            out, "99 2\n0",
            "{leg} handed an `own` parameter the caller's own storage: {out}"
        );
    }
}

/// The other half of "a copy is a value": a second *name* for an array is a second
/// buffer, and so is a field or an element of a tuple. `let b = a` used to leave
/// both names on one buffer, so writing an element through `a` showed through
/// `b` — the same silent wrong answer one level down from the parameter case.
/// Each line prints the copy first and the original second.
const NAMES: &str = r#"pub struct Holder {
  arr: Arr[u32, 4],
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 256, work <= 256, mem <= 1024)
{
  let mut a: Arr[u32, 4] = [1u32, 2u32, 3u32, 4u32];
  let b = a;
  a[1] = 9u32;
  println!("name {} {}", a[1], b[1]);
  let mut c: Arr[u32, 4] = [1u32, 2u32, 3u32, 4u32];
  let s = Holder { arr: c };
  c[1] = 7u32;
  println!("field {} {}", s.arr[1], c[1]);
  let mut d: Arr[u32, 4] = [1u32, 2u32, 3u32, 4u32];
  let t = (d, 1u64);
  d[1] = 5u32;
  println!("tuple {} {}", t.0[1], d[1]);
  0
}
"#;

#[test]
fn a_second_name_field_and_tuple_element_are_copies() {
    let (vm, jit) = both_legs("names", NAMES);
    for (leg, out) in [("vm", &vm), ("jit", &jit)] {
        assert_eq!(
            out, "name 9 2\nfield 2 7\ntuple 2 5\n0",
            "{leg} shared one buffer between two places: {out}"
        );
    }
}

/// The program of the record: `std::sort`'s selection sort on an array the caller
/// keeps. `10 20 30` is the fixed answer — the sorted elements, then `back[0]`,
/// which the sort used to have rewritten to `10`.
const SORTED: &str = r#"use std::sort::selection_sort;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 65536, work <= 65536, mem <= 2048)
{
  let back: Arr[u32, 4] = [30u32, 10u32, 40u32, 20u32];
  let s = selection_sort(back, 4);
  println!("{} {} {}", s[0], s[1], back[0]);
  0
}
"#;

#[test]
fn selection_sort_leaves_its_argument_alone() {
    let (vm, jit) = both_legs("sorted", SORTED);
    for (leg, out) in [("vm", &vm), ("jit", &jit)] {
        assert_eq!(
            out, "10 20 30\n0",
            "{leg} had the sort rewrite its argument: {out}"
        );
    }
}

/// The rule in the LIR, not only in the answer: an `own` receiver is updated in
/// place (no copy), a plain one is duplicated first (`CopyArr`), and the update
/// writes through the copy. Checking both halves in one program keeps the pair of
/// shapes together, which is what a later change to either rule has to keep.
const RECEIVERS: &str = r#"pub fn in_place(a: own Arr[u32, 4], i: usize, v: u32) -> Arr[u32, 4]
  requires i < 4
  eff() cost(work <= 4)
{
  a.with(i, v)
}

pub fn by_value(a: Arr[u32, 4], i: usize, v: u32) -> Arr[u32, 4]
  requires i < 4
  eff() cost(work <= 4)
{
  a.with(i, v)
}
"#;

#[test]
fn an_own_receiver_is_updated_in_place_and_a_plain_one_copies() {
    let lir = view_lir("receivers", RECEIVERS);
    let (own, plain) = lir
        .split_once("fn by_value")
        .unwrap_or_else(|| panic!("both functions in the LIR:\n{lir}"));
    assert!(
        !own.contains("CopyArr"),
        "an `own` receiver is the only handle on its storage:\n{own}"
    );
    assert!(
        plain.contains(
            "CopyArr { src: 0, ty: Arr { elem: Int { bits: 32, signed: false }, len: 4 } }"
        ),
        "a plain receiver is a value and is copied before the write:\n{plain}"
    );
    let copy = plain
        .lines()
        .find(|l| l.contains("= CopyArr"))
        .and_then(|l| l.trim().strip_prefix('v'))
        .and_then(|rest| rest.split_whitespace().next())
        .unwrap_or_else(|| panic!("no copy in the LIR:\n{plain}"))
        .to_string();
    assert!(
        plain.contains(&format!("= Update {{ ptr: {copy},")),
        "the write lands in the copy, not in the parameter:\n{plain}"
    );
}

/// The same four answers asked of all three executors. `lat run` reaches the
/// interpreter and the generator; the native leg is behind `lat test --backend`,
/// and `--backend all` must accept the program as `vm+jit+native` rather than
/// quietly dropping a leg.
const THREE_LEGS: &str = r#"pub fn bump(a: Arr[u32, 4], i: usize, v: u32) -> Arr[u32, 4]
  requires i < 4
  eff() cost(work <= 8)
{
  a.with(i, v)
}

#[test]
pub fn an_update_does_not_reach_the_caller() -> bool
  eff() cost(time <= 64, work <= 64, mem <= 256)
{
  let a: Arr[u32, 4] = [1u32, 2u32, 3u32, 4u32];
  let b = bump(a, 1, 99u32);
  b[1] == 99u32 && a[1] == 2u32
}

#[test]
pub fn a_literal_update_writes_the_element() -> bool
  eff() cost(time <= 64, work <= 64, mem <= 256)
{
  let a: Arr[u32, 4] = [1u32, 2u32, 3u32, 4u32];
  let b = a.with(1, 99);
  b[1] == 99u32 && b[3] == 4u32 && a[1] == 2u32
}
"#;

#[test]
fn the_native_executor_keeps_the_same_values() {
    let p = scratch("three-legs", THREE_LEGS);
    for (backend, marker) in [
        ("vm", "ok      a_literal_update_writes_the_element (vm)"),
        (
            "native",
            "ok      a_literal_update_writes_the_element (native, exit 0)",
        ),
        (
            "all",
            "ok      a_literal_update_writes_the_element (vm+jit+native",
        ),
    ] {
        let o = Command::new(BIN)
            .args(["test", p.to_str().unwrap(), "--backend", backend])
            .output()
            .expect("run lat");
        let out = text(&o);
        assert_eq!(o.status.code(), Some(0), "--backend {backend}: {out}");
        assert!(out.contains(marker), "--backend {backend}: {out}");
        assert!(
            out.contains("2 passed, 0 failed"),
            "--backend {backend}: {out}"
        );
    }
}
