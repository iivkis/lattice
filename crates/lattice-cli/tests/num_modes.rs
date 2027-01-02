//! The §12.2 `std::num` arithmetic modes, at both widths the library ships: `wrapping_*`, `checked_*` and
//! `saturating_*` (DEVIATIONS D-01.6).
//!
//! They are library functions, not intrinsics: the surface has one arithmetic
//! mode (`checked`, where `a + b` traps on overflow, §3.3), so each mode is
//! written as the branch that keeps the machine arithmetic inside the range —
//! `wrapping_add_u64` decides on `a > u64::MAX - b` and subtracts in the other arm,
//! and the multiplications are the schoolbook double-and-add, where every
//! addition is `wrapping_add_u64`. What these tests measure is therefore the
//! *library*: the numbers are `u64::wrapping_add_u64`/`checked_mul_u64`/`saturating_*`
//! answers, edge cases included, and both executors have to agree on them.
//!
//! The contrast test is the point of the whole section: `u64::MAX + 1` traps in
//! this language, and `wrapping_add_u64(u64::MAX, 1)` is `0` — the two are different
//! operations, and a library built out of the wrapping one must not be a library
//! built out of a proven bound on the checked one.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-nummodes-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    // Integration fixtures: `#[test]` roots here print to the real stdout so
    // the executors' bytes can be compared — under the default `strict`
    // profile that sys instantiation at a test root is refused
    // (`E3005/UNPROVIDED`, TESTABILITY §2 rule 6), so the scratch project
    // declares `standard`, the announced choice (as in `tests/buffers.rs`).
    static MANIFEST: std::sync::Once = std::sync::Once::new();
    MANIFEST.call_once(|| {
        std::fs::write(
            dir.join("lat.toml"),
            "[package]\nname = \"nummodes\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
        )
        .unwrap();
    });
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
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
const EDGES: &str = r#"use core::numeric::{checked_add_u64, checked_mul_u64, checked_sub_u64, saturating_add_u64,
                   saturating_mul_u64, saturating_sub_u64, wrapping_add_u64, wrapping_mul_u64, wrapping_sub_u64};

fn opt(v: Option[u64]) -> u64 { match v { Some(x) => x, None => 999999u64 } }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 512, work <= 512, mem <= 128)
{
  let m = 18446744073709551615u64;
  println!("add {} {} {} {} {} {}", wrapping_add_u64(0u64, 0u64), wrapping_add_u64(1u64, 2u64),
           wrapping_add_u64(m, 1u64), wrapping_add_u64(m, m), wrapping_add_u64(m - 1u64, 1u64),
           wrapping_add_u64(m - 1u64, 2u64));
  println!("sub {} {} {} {} {} {}", wrapping_sub_u64(0u64, 0u64), wrapping_sub_u64(5u64, 3u64),
           wrapping_sub_u64(0u64, 1u64), wrapping_sub_u64(m, m), wrapping_sub_u64(3u64, m),
           wrapping_sub_u64(m, 0u64));
  println!("mul {} {} {} {} {} {} {} {}",
    wrapping_mul_u64(0u64, m), wrapping_mul_u64(1u64, m), wrapping_mul_u64(m, m), wrapping_mul_u64(m, 2u64),
    wrapping_mul_u64(4294967296u64, 4294967296u64), wrapping_mul_u64(9223372036854775808u64, 2u64),
    wrapping_mul_u64(3u64, 4u64), wrapping_mul_u64(4611686018427387904u64, 4u64));
  println!("cadd {} {} {} {}", opt(checked_add_u64(0u64, 0u64)), opt(checked_add_u64(m, 0u64)),
           opt(checked_add_u64(m, 1u64)), opt(checked_add_u64(m - 1u64, 1u64)));
  println!("csub {} {} {} {}", opt(checked_sub_u64(5u64, 3u64)), opt(checked_sub_u64(0u64, 0u64)),
           opt(checked_sub_u64(0u64, 1u64)), opt(checked_sub_u64(m, m)));
  println!("cmul {} {} {} {} {} {} {} {}",
    opt(checked_mul_u64(4611686018427387904u64, 1u64)), opt(checked_mul_u64(4611686018427387904u64, 4u64)),
    opt(checked_mul_u64(4294967296u64, 4294967296u64)), opt(checked_mul_u64(m, m)), opt(checked_mul_u64(0u64, m)),
    opt(checked_mul_u64(3u64, 4u64)), opt(checked_mul_u64(9223372036854775808u64, 2u64)),
    opt(checked_mul_u64(4611686018427387904u64, 2u64)));
  println!("sadd {} {} {} {}", saturating_add_u64(1u64, 2u64), saturating_add_u64(m, 1u64),
           saturating_add_u64(m, m), saturating_add_u64(m - 1u64, 1u64));
  println!("ssub {} {} {} {}", saturating_sub_u64(5u64, 3u64), saturating_sub_u64(1u64, 2u64),
           saturating_sub_u64(m, m), saturating_sub_u64(0u64, m));
  println!("smul {} {} {} {}", saturating_mul_u64(3u64, 4u64), saturating_mul_u64(m, 2u64),
           saturating_mul_u64(m, m), saturating_mul_u64(0u64, m));
  0
}
"#;

/// The values `u64::wrapping_add_u64`/`wrapping_sub_u64`/`wrapping_mul_u64`,
/// `u64::checked_*` and `u64::saturating_*` give for the same operands.
///
/// The two products worth naming: `(2^32)^2` is exactly `2^64`, so the wrapping
/// answer is `0` and the checked answer is `None`; and `2^62 * 2` is exactly
/// `2^63`, which *fits*, so `checked_mul_u64` must answer `Some` there while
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
    let src = r#"use core::numeric::{checked_add_u64, checked_mul_u64, checked_sub_u64, saturating_add_u64,
                   saturating_mul_u64, saturating_sub_u64, wrapping_add_u64, wrapping_mul_u64, wrapping_sub_u64};

#[test]
fn modes_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 64)
{
  let m = 18446744073709551615u64;
  wrapping_add_u64(m, 1u64) == 0u64
    && wrapping_add_u64(m, m) == 18446744073709551614u64
    && wrapping_sub_u64(0u64, 1u64) == m
    && wrapping_sub_u64(3u64, m) == 4u64
    && wrapping_mul_u64(m, m) == 1u64
    && wrapping_mul_u64(m, 2u64) == 18446744073709551614u64
    && wrapping_mul_u64(4294967296u64, 4294967296u64) == 0u64
    && saturating_add_u64(m, 1u64) == m
    && saturating_sub_u64(1u64, 2u64) == 0u64
    && saturating_mul_u64(m, m) == m
    && saturating_mul_u64(3u64, 4u64) == 12u64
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
    let src = r#"use core::numeric::{checked_add_u64, checked_mul_u64, checked_sub_u64};

// §8: the spelling is written once, and the two predicates read one name.
pub type OptionU64 = Option[u64];

fn is_none(v: OptionU64) -> bool { match v { Some(_) => false, None => true } }

fn is_value(v: OptionU64, want: u64) -> bool {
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
  if is_none(checked_add_u64(m, 1u64)) { bad = bad + 1; }
  if is_none(checked_sub_u64(0u64, 1u64)) { bad = bad + 1; }
  if is_none(checked_mul_u64(m, 2u64)) { bad = bad + 1; }
  if is_value(checked_add_u64(m - 1u64, 1u64), m) { bad = bad + 1; }
  if is_value(checked_mul_u64(4611686018427387904u64, 2u64), 9223372036854775808u64) { bad = bad + 1; }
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
/// operand `wrapping_add_u64` answers with `0`. A library that "proved" a bound on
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
    let src = r#"use core::numeric::wrapping_add_u64;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 8, work <= 8, mem <= 8)
{
  println!("{}", wrapping_add_u64(18446744073709551615u64, 1u64));
  0
}
"#;
    let p = scratch("nowrap", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    assert_eq!(String::from_utf8_lossy(&o.stdout), "0\n0\n");
}

/// The link closure reaches the callee a wrapping body names (`wrapping_mul_u64`
/// calls `wrapping_add_u64` twice), and still stops at the module boundary: the
/// program names `wrapping_mul_u64`, so `saturating_sub_u64` — a sibling nothing in the
/// linked closure calls — must not be in its core (D-110, function-granular
/// linking).
#[test]
fn linking_brings_the_callee_a_wrapping_body_names() {
    let src = r#"use core::numeric::wrapping_mul_u64;

pub fn main() -> i64
  eff() cost(time <= 4096, work <= 4096, mem = 0)
{
  let x = wrapping_mul_u64(3u64, 4u64);
  if x == 12u64 { 0 } else { 1 }
}
"#;
    let p = scratch("callee", src);
    let o = lat(&["view", p.to_str().unwrap(), "--core"]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("wrapping_mul_u64"), "{t}");
    assert!(
        t.contains("core::numeric::wrapping_add_u64"),
        "the callee the body names must be linked:\n{t}"
    );
    assert!(
        !t.contains("saturating_sub_u64") && !t.contains("checked_add_u64"),
        "an uncalled sibling must not be linked:\n{t}"
    );
}

/// The `u32` instances of the same nine functions: §12.2 names the modes once,
/// the surface has no overloading, so the width is in the name and each width is
/// its own body. The values are `u32::wrapping_*`/`checked_*`/`saturating_*`
/// answers, and the two products worth naming are `(2^16)^2 = 2^32` (wrapping `0`,
/// checked `None`) and `2^16 * (2^16 - 1)`, which *fits* and must answer
/// `4294901760` rather than saturate.
#[test]
fn the_u32_modes_answer_the_rust_values() {
    let src = r#"use core::numeric::{checked_add_u32, checked_mul_u32, checked_sub_u32, saturating_add_u32,
                   saturating_mul_u32, saturating_sub_u32, wrapping_add_u32, wrapping_mul_u32,
                   wrapping_sub_u32};

fn opt(v: Option[u32]) -> u32 { match v { Some(x) => x, None => 999999u32 } }

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 64)
{
  let m = 4294967295u32;
  println!("add {} {} {}", wrapping_add_u32(m, 1u32), wrapping_add_u32(1u32, 2u32),
           wrapping_add_u32(m, m));
  println!("sub {} {} {}", wrapping_sub_u32(0u32, 1u32), wrapping_sub_u32(5u32, 3u32),
           wrapping_sub_u32(3u32, m));
  println!("mul {} {} {} {}", wrapping_mul_u32(m, m), wrapping_mul_u32(65536u32, 65536u32),
           wrapping_mul_u32(m, 2u32), wrapping_mul_u32(3u32, 4u32));
  println!("cadd {} {}", opt(checked_add_u32(m, 1u32)), opt(checked_add_u32(m - 1u32, 1u32)));
  println!("csub {} {}", opt(checked_sub_u32(0u32, 1u32)), opt(checked_sub_u32(5u32, 3u32)));
  println!("cmul {} {} {}", opt(checked_mul_u32(65536u32, 65536u32)),
           opt(checked_mul_u32(65536u32, 65535u32)), opt(checked_mul_u32(m, m)));
  println!("sadd {} {}", saturating_add_u32(m, 1u32), saturating_add_u32(1u32, 2u32));
  println!("ssub {} {}", saturating_sub_u32(1u32, 2u32), saturating_sub_u32(5u32, 3u32));
  println!("smul {} {}", saturating_mul_u32(m, 2u32), saturating_mul_u32(3u32, 4u32));
  0
}
"#;
    let p = scratch("u32", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert_eq!(
        String::from_utf8_lossy(&o.stdout),
        "add 0 3 4294967294\n\
         sub 4294967295 2 4\n\
         mul 1 0 4294967294 12\n\
         cadd 999999 4294967295\n\
         csub 999999 2\n\
         cmul 999999 4294901760 999999\n\
         sadd 4294967295 3\n\
         ssub 0 2\n\
         smul 4294967295 12\n\
         0\n"
    );
}

/// …and the `u32` path has to agree between the executors too: the native leg
/// emits 32-bit arithmetic, where a wrapping add is a plain `add` on `i32` and
/// the interpreter masks, so this is exactly the place a backend can diverge.
#[test]
fn the_u32_modes_agree_between_the_executors() {
    let src = r#"use core::numeric::{saturating_mul_u32, wrapping_add_u32, wrapping_mul_u32};

#[test]
fn u32_modes_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 64)
{
  let m = 4294967295u32;
  wrapping_add_u32(m, 1u32) == 0u32
    && wrapping_add_u32(m, m) == 4294967294u32
    && wrapping_mul_u32(m, m) == 1u32
    && wrapping_mul_u32(4294901760u32, 65536u32) == 0u32
    && saturating_mul_u32(m, m) == m
}
"#;
    let p = scratch("u32both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("vm == native"), "{t}");
    assert!(!t.contains("DIVERGED"), "{t}");
}
