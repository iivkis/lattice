//! An array read *after* another call in the same function (DEVIATIONS D-117).
//!
//! D-117 recorded a silent wrong answer: `let a: Arr[u8, 3] = [1u8, 2u8, 3u8]`,
//! two calls taking `&a[0..3]`, then `println!("{} {} {}", a[0], a[1], a[2])`
//! printing `1 1 1` where the array had never been written again. A wrong byte
//! that both executors agree on is invisible to differential execution, and the
//! `sha256` vectors were split one call per function because of it.
//!
//! On this tree the recorded program prints `1 2 3` twice, and so do the seven
//! other shapes the record named (55- and 64-element arrays, the homogeneous
//! literal, the declaration order swapped, an early `println!`, a borrow held
//! across the call, a by-value `Arr[u8, 3]` parameter, a returned `Arr[u8, 32]`
//! digest). The mechanism was never named, so what is left of the record is this
//! test: the shape stays measured instead of trusted, and `hash_sha256.rs` went
//! back to all eight calls in one function because that shape is now the one
//! under test.
//!
//! Three things about the legs, all measured rather than assumed:
//!
//! - The recorded program itself produces **no machine code** — `LAT_JIT=1
//!   LAT_JIT_STATS=1` says `entries 0 compiled 0` for it, so `LAT_JIT=1` runs the
//!   interpreter a second time. The record's "both executors are wrong" therefore
//!   never covered codegen; `machine_code_reads_the_array_after_a_call` uses a
//!   program the generator does compile (`compiled 1`) and insists the counters
//!   say so, or the comparison would again be the interpreter with itself.
//! - The native leg goes through `lat test --backend native`, which needs a C
//!   compiler; the last test asks the program of all three executors and of
//!   `--backend all`, so a missing leg is a failure rather than a silence.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-reread-{}", std::process::id()));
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

/// The interpreter answers, then the same program with `LAT_JIT=1`. Both are asked
/// because D-117 says the wrong byte was the same on both legs; what the second
/// run actually executes is the business of the test that reads the counters.
fn both_legs(name: &str, src: &str) -> (String, String) {
    (run_leg(name, src, "0").0, run_leg(name, src, "1").0)
}

/// One executor, plus the JIT's counters when it was asked for machine code:
/// `entries` is body entries in the chain, `compiled` the regions the generator
/// emitted machine code for. A region the generator refuses still runs in the
/// interpreted chain, so "machine code ran" needs both numbers, not one.
fn run_leg(name: &str, src: &str, jit: &str) -> (String, u64, u64) {
    let p = scratch(name, src);
    let o = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(
            &["run", p.to_str().unwrap()],
            &[("LAT_JIT", jit), ("LAT_JIT_STATS", "1")],
            None,
        )
        .into_output()
    });
    assert_eq!(o.status.code(), Some(0), "LAT_JIT={jit}: {}", text(&o));
    let err = String::from_utf8_lossy(&o.stderr).to_string();
    let count = |word: &str| {
        err.split_whitespace()
            .position(|w| w == word)
            .and_then(|at| err.split_whitespace().nth(at + 1))
            .and_then(|n| n.parse().ok())
            .unwrap_or(0)
    };
    (
        String::from_utf8_lossy(&o.stdout).trim_end().to_string(),
        count("entries"),
        count("compiled"),
    )
}

/// The program the record prints, verbatim: a heterogeneous literal, two calls
/// that take a slice of it, and the same three elements read before and after.
const RECORDED: &str = r#"pub fn sum(xs: &[u8]) -> u64
  requires true
  ensures true
  eff() cost(time <= 8 * (xs.len() + 1), work <= 8 * (xs.len() + 1), mem = 0)
{
  fold (i = 0u64, acc = 0u64)
    meas(xs.len() - i, LINEAR) inv(i <= xs.len()) init by lia
  {
    if i < xs.len() {
      next i = i + 1u64, acc = acc + (xs[i] as u64);
    } else { done acc; }
  }
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 8)
{
  let a: Arr[u8, 3] = [1u8, 2u8, 3u8];
  let b: Arr[u8, 3] = [9u8, 9u8, 9u8];
  println!("a {} {} {}", a[0], a[1], a[2]);
  let s = sum(&a[0..3]);
  let t = sum(&b[0..3]);
  println!("slice {} {}", s, t);
  println!("a {} {} {}", a[0], a[1], a[2]);
  0
}
"#;

#[test]
fn the_recorded_array_read_after_a_call_keeps_its_bytes() {
    let (vm, jit) = both_legs("recorded", RECORDED);
    for (leg, out) in [("vm", &vm), ("jit", &jit)] {
        assert_eq!(
            out, "a 1 2 3\nslice 6 27\na 1 2 3\n0",
            "{leg} printed the array wrong after the call: {out}"
        );
    }
}

/// The same question asked of a returned array instead of a local one: `sha256`
/// builds `Arr[u8, 32]` in its own frame and hands it back, and the byte is read
/// before and after an unrelated call. The two reads must agree — this is the
/// shape `hash_sha256.rs` was split to avoid.
const RETURNED: &str = r#"use core::hash::sha256;
use core::hash::sha256_word;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 67108864, work <= 67108864, mem <= 1024)
{
  let m: Arr[u8, 3] = [97u8, 98u8, 99u8];
  let d = sha256(&m[0..3]);
  println!("first {}", d[0]);
  let w = sha256_word(&m[0..3], 0u64);
  println!("word {}", w);
  println!("again {}", d[0]);
  0
}
"#;

#[test]
fn a_returned_array_is_read_the_same_after_another_call() {
    let (vm, jit) = both_legs("returned", RETURNED);
    for (leg, out) in [("vm", &vm), ("jit", &jit)] {
        assert_eq!(
            out, "first 186\nword 3128432319\nagain 186\n0",
            "{leg} read a returned digest differently after a call: {out}"
        );
    }
}

/// A borrow of the array, held across a call that does not touch it: the view is
/// where a stale frame slot would show up first, because the view names the
/// buffer rather than a copy of it.
const BORROW_HELD: &str = r#"pub fn sum2(xs: &[u8]) -> u64
  requires true
  ensures true
  eff() cost(time <= 8 * (xs.len() + 1), work <= 8 * (xs.len() + 1), mem = 0)
{
  fold (i = 0u64, acc = 0u64)
    meas(xs.len() - i, LINEAR) inv(i <= xs.len()) init by lia
  {
    if i < xs.len() {
      next i = i + 1u64, acc = acc + (xs[i] as u64);
    } else { done acc; }
  }
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 8)
{
  let a: Arr[u8, 3] = [1u8, 2u8, 3u8];
  let b: Arr[u8, 3] = [9u8, 9u8, 9u8];
  let r = &a[0..3];
  let w = sum2(&b[0..3]);
  println!("borrow {} {} {} w {}", r[0], r[1], r[2], w);
  0
}
"#;

#[test]
fn a_borrow_held_across_a_call_still_names_the_same_bytes() {
    let (vm, jit) = both_legs("borrow", BORROW_HELD);
    for (leg, out) in [("vm", &vm), ("jit", &jit)] {
        assert_eq!(
            out, "borrow 1 2 3 w 27\n0",
            "{leg} read the held view wrong after the call: {out}"
        );
    }
}

/// The one leg that is really machine code: no `Cap`, no `println!`, no `eff`
/// clause — a `main` the generator compiles (`compiled 1`, measured). The answer
/// is the three bytes of `a` packed as `123`, read after two calls that take an
/// element each; the record's corruption (`1 1 1`) would print `111`, and the
/// arithmetic that keeps `s` and `t` from being dead makes the answer differ if
/// either element was read wrong before the calls too.
const COMPILED: &str = r#"pub fn bump(x: u64) -> u64 {
  x + 1u64
}

pub fn main() -> i64 {
  let a: Arr[u8, 3] = [1u8, 2u8, 3u8];
  let s = bump(a[0] as u64);
  let t = bump(a[1] as u64);
  ((a[0] as u64) * 100u64 + (a[1] as u64) * 10u64 + (a[2] as u64) + (s - 2u64) + (t - 3u64)) as i64
}
"#;

#[test]
fn machine_code_reads_the_array_after_a_call() {
    let (vm, _, _) = run_leg("compiled-vm", COMPILED, "0");
    let (jit, entries, compiled) = run_leg("compiled-jit", COMPILED, "1");
    assert_eq!(vm, "123", "the interpreter read the array wrong: {vm}");
    assert_eq!(jit, "123", "machine code read the array wrong: {jit}");
    assert!(
        entries > 0 && compiled > 0,
        "the second leg did not leave the interpreter: entries {entries}, compiled {compiled}"
    );
}

/// The third executor. `lat run` reaches the interpreter and the generator; the
/// native leg is behind `lat test --backend native`, which needs a C compiler
/// (`clang`, here a `zig cc` driver — `scripts/native-check.sh` proves it works).
/// The same program is asked of all three, and `--backend all` must accept it as
/// `vm+jit+native` rather than quietly dropping the leg that is missing.
const THREE_LEGS: &str = r#"pub fn sum(xs: &[u8]) -> u64
  requires true
  ensures true
  eff() cost(time <= 8 * (xs.len() + 1), work <= 8 * (xs.len() + 1), mem = 0)
{
  fold (i = 0u64, acc = 0u64)
    meas(xs.len() - i, LINEAR) inv(i <= xs.len()) init by lia
  {
    if i < xs.len() {
      next i = i + 1u64, acc = acc + (xs[i] as u64);
    } else { done acc; }
  }
}

#[test]
pub fn a_local_array_survives_a_call() -> bool
  eff() cost(time <= 4096, work <= 4096, mem <= 64)
{
  let a: Arr[u8, 3] = [1u8, 2u8, 3u8];
  let b: Arr[u8, 9] = [9u8, 9u8, 9u8, 9u8, 9u8, 9u8, 9u8, 9u8, 9u8];
  let first_ok = a[0] == 1u8 && a[1] == 2u8 && a[2] == 3u8;
  let s = sum(&a[0..3]);
  let t = sum(&b[0..9]);
  let after_ok = a[0] == 1u8 && a[1] == 2u8 && a[2] == 3u8;
  first_ok && after_ok && s == 6u64 && t == 81u64
}
"#;

#[test]
fn the_native_executor_reads_the_array_after_a_call_too() {
    let p = scratch("three-legs", THREE_LEGS);
    for (backend, marker) in [
        ("vm", "ok      a_local_array_survives_a_call (vm)"),
        (
            "native",
            "ok      a_local_array_survives_a_call (native, exit 0)",
        ),
        (
            "all",
            "ok      a_local_array_survives_a_call (vm+jit+native",
        ),
    ] {
        let o = lattice_tool::driver::with_driver(BIN, |d| d.run(&["test", p.to_str().unwrap(), "--backend", backend], &[], None).into_output());
        let out = text(&o);
        assert_eq!(o.status.code(), Some(0), "--backend {backend}: {out}");
        assert!(out.contains(marker), "--backend {backend}: {out}");
        assert!(
            out.contains("1 passed, 0 failed"),
            "--backend {backend}: {out}"
        );
    }
}
