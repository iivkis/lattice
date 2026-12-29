//! The §12.2 `std::num` arithmetic modes: `wrapping_*`, `checked_*` and
//! `saturating_*` (DEVIATIONS D-01.6).
//!
//! They are library functions, not intrinsics: the surface has one arithmetic
//! mode (`checked`, where `a + b` traps on overflow, §3.3), so each mode is
//! written as the branch that keeps the machine arithmetic inside the range —
//! `wrapping_add` decides on `a > u64::MAX - b` and subtracts in the other arm,
//! and the multiplications are the schoolbook double-and-add, where every
//! addition is `wrapping_add`. What these tests measure is therefore the
//! *library*: the numbers are `u64::wrapping_add`/`checked_mul`/`saturating_*`
//! answers, edge cases included, and both executors have to agree on them.
//!
//! The contrast test is the point of the whole section: `u64::MAX + 1` traps in
//! this language, and `wrapping_add(u64::MAX, 1)` is `0` — the two are different
//! operations, and a library built out of the wrapping one must not be a library
//! built out of a proven bound on the checked one.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-nummodes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// Every function at its edges, in one program: `0`, `1`, `u64::MAX`, the
/// operand order that overflows only one way, and the products that sit just
/// below and just above `2^64`.
///
/// `opt` prints an `Option` as its payload or as `999999`, which is not a valid
/// answer for any call here — a `None` that should have been `Some` therefore
/// fails the comparison instead of passing as `0`.
const EDGES: &str = r#"use std::numeric::{checked_add, checked_mul, checked_sub, saturating_add,
                   saturating_mul, saturating_sub, wrapping_add, wrapping_mul, wrapping_sub};

fn opt(v: Option[u64]) -> u64 { match v { Some(x) => x, None => 999999u64 } }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 512, work <= 512, mem <= 128)
{
  let m = 18446744073709551615u64;
  println!("add {} {} {} {} {} {}", wrapping_add(0u64, 0u64), wrapping_add(1u64, 2u64),
           wrapping_add(m, 1u64), wrapping_add(m, m), wrapping_add(m - 1u64, 1u64),
           wrapping_add(m - 1u64, 2u64));
  println!("sub {} {} {} {} {} {}", wrapping_sub(0u64, 0u64), wrapping_sub(5u64, 3u64),
           wrapping_sub(0u64, 1u64), wrapping_sub(m, m), wrapping_sub(3u64, m),
           wrapping_sub(m, 0u64));
  println!("mul {} {} {} {} {} {} {} {}",
    wrapping_mul(0u64, m), wrapping_mul(1u64, m), wrapping_mul(m, m), wrapping_mul(m, 2u64),
    wrapping_mul(4294967296u64, 4294967296u64), wrapping_mul(9223372036854775808u64, 2u64),
    wrapping_mul(3u64, 4u64), wrapping_mul(4611686018427387904u64, 4u64));
  println!("cadd {} {} {} {}", opt(checked_add(0u64, 0u64)), opt(checked_add(m, 0u64)),
           opt(checked_add(m, 1u64)), opt(checked_add(m - 1u64, 1u64)));
  println!("csub {} {} {} {}", opt(checked_sub(5u64, 3u64)), opt(checked_sub(0u64, 0u64)),
           opt(checked_sub(0u64, 1u64)), opt(checked_sub(m, m)));
  println!("cmul {} {} {} {} {} {} {} {}",
    opt(checked_mul(4611686018427387904u64, 1u64)), opt(checked_mul(4611686018427387904u64, 4u64)),
    opt(checked_mul(4294967296u64, 4294967296u64)), opt(checked_mul(m, m)), opt(checked_mul(0u64, m)),
    opt(checked_mul(3u64, 4u64)), opt(checked_mul(9223372036854775808u64, 2u64)),
    opt(checked_mul(4611686018427387904u64, 2u64)));
  println!("sadd {} {} {} {}", saturating_add(1u64, 2u64), saturating_add(m, 1u64),
           saturating_add(m, m), saturating_add(m - 1u64, 1u64));
  println!("ssub {} {} {} {}", saturating_sub(5u64, 3u64), saturating_sub(1u64, 2u64),
           saturating_sub(m, m), saturating_sub(0u64, m));
  println!("smul {} {} {} {}", saturating_mul(3u64, 4u64), saturating_mul(m, 2u64),
           saturating_mul(m, m), saturating_mul(0u64, m));
  0
}
"#;

/// The values `u64::wrapping_add`/`wrapping_sub`/`wrapping_mul`,
/// `u64::checked_*` and `u64::saturating_*` give for the same operands.
///
/// The two products worth naming: `(2^32)^2` is exactly `2^64`, so the wrapping
/// answer is `0` and the checked answer is `None`; and `2^62 * 2` is exactly
/// `2^63`, which *fits*, so `checked_mul` must answer `Some` there while
/// `2^62 * 4` must not.
const EDGES_OUT: &str = "\
add 0 3 0 18446744073709551614 18446744073709551615 0
sub 0 2 18446744073709551615 0 4 18446744073709551615
mul 0 18446744073709551615 1 18446744073709551614 0 0 12 0
cadd 0 18446744073709551615 999999 18446744073709551615
csub 2 0 999999 0
cmul 4611686018427387904 999999 999999 999999 0 12 999999 9223372036854775808
sadd 3 18446744073709551615 18446744073709551615 18446744073709551615
ssub 2 0 0 0
smul 12 18446744073709551615 18446744073709551615 0
0
";

#[test]
fn the_three_modes_answer_the_rust_values() {
    let p = scratch("edges", EDGES);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    assert_eq!(String::from_utf8_lossy(&o.stdout), EDGES_OUT);
}

/// The same answers through the native leg: `lat test --backend both` runs the
/// interpreter and the native executable and compares their verdicts.
#[test]
fn the_three_modes_agree_between_the_executors() {
    let src = r#"use std::numeric::{checked_add, checked_mul, checked_sub, saturating_add,
                   saturating_mul, saturating_sub, wrapping_add, wrapping_mul, wrapping_sub};

#[test]
fn modes_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 64)
{
  let m = 18446744073709551615u64;
  wrapping_add(m, 1u64) == 0u64
    && wrapping_add(m, m) == 18446744073709551614u64
    && wrapping_sub(0u64, 1u64) == m
    && wrapping_sub(3u64, m) == 4u64
    && wrapping_mul(m, m) == 1u64
    && wrapping_mul(m, 2u64) == 18446744073709551614u64
    && wrapping_mul(4294967296u64, 4294967296u64) == 0u64
    && saturating_add(m, 1u64) == m
    && saturating_sub(1u64, 2u64) == 0u64
    && saturating_mul(m, m) == m
    && saturating_mul(3u64, 4u64) == 12u64
}
"#;
    let p = scratch("both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("vm == native"), "{t}");
    assert!(!t.contains("DIVERGED"), "{t}");
}

/// `checked_*` is the observable one: the `None` arm is a branch a program can
/// take, so the test reads it directly instead of through a helper.
#[test]
fn checked_reports_the_overflow_it_could_not_hold() {
    let src = r#"use std::numeric::{checked_add, checked_mul, checked_sub};

fn is_none(v: Option[u64]) -> bool { match v { Some(_) => false, None => true } }

fn is_value(v: Option[u64], want: u64) -> bool {
  match v {
    Some(x) => x == want,
    None => false,
  }
}

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 16)
{
  let m = 18446744073709551615u64;
  let mut bad = 0i64;
  if is_none(checked_add(m, 1u64)) { bad = bad + 1; }
  if is_none(checked_sub(0u64, 1u64)) { bad = bad + 1; }
  if is_none(checked_mul(m, 2u64)) { bad = bad + 1; }
  if is_value(checked_add(m - 1u64, 1u64), m) { bad = bad + 1; }
  if is_value(checked_mul(4611686018427387904u64, 2u64), 9223372036854775808u64) { bad = bad + 1; }
  bad
}
"#;
    let p = scratch("checked", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert_eq!(String::from_utf8_lossy(&o.stdout), "5\n");
}

/// The contrast the section exists for: the checked operator traps on the very
/// operand `wrapping_add` answers with `0`. A library that "proved" a bound on
/// `+` instead of wrapping would be wrong here, so the two behaviours are pinned
/// side by side.
#[test]
fn plain_addition_traps_where_wrapping_add_does_not() {
    let src = r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  let x: u64 = 18446744073709551615u64 + 1u64;
  println!("{}", x);
  0
}
"#;
    let p = scratch("trap", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert!(
        t.contains("does not fit in u64") || t.contains("E5005"),
        "checked `+` must trap on overflow:\n{t}"
    );
    let src = r#"use std::numeric::wrapping_add;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  println!("{}", wrapping_add(18446744073709551615u64, 1u64));
  0
}
"#;
    let p = scratch("nowrap", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "0\n0\n");
}

/// The link closure reaches the callee a wrapping body names (`wrapping_mul`
/// calls `wrapping_add` twice), and still stops at the module boundary: the
/// program names `wrapping_mul`, so `saturating_sub` — a sibling nothing in the
/// linked closure calls — must not be in its core (D-110, function-granular
/// linking).
#[test]
fn linking_brings_the_callee_a_wrapping_body_names() {
    let src = r#"use std::numeric::wrapping_mul;

pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem = 0)
{
  let x = wrapping_mul(3u64, 4u64);
  if x == 12u64 { 0 } else { 1 }
}
"#;
    let p = scratch("callee", src);
    let o = lat(&["view", p.to_str().unwrap(), "--core"]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("wrapping_mul"), "{t}");
    assert!(
        t.contains("std::numeric::wrapping_add"),
        "the callee the body names must be linked:\n{t}"
    );
    assert!(
        !t.contains("saturating_sub") && !t.contains("checked_add"),
        "an uncalled sibling must not be linked:\n{t}"
    );
}
