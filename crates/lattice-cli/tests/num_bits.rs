//! The §12.4 `std::num` bit-count functions: `popcount`, `clz`, `ctz`, `bitlen`,
//! `pow2` (DEVIATIONS D-01.6).
//!
//! They are ordinary checked `.lat` loops — a constant 64-step `fold` over
//! bitwise operators, with the shift amount bounded by the same guard — so what
//! these tests measure is that the *library* works, not that the compiler grew a
//! bit-vector model: the VM answers, the native executable answers the same, and
//! a program that names only `bitlen` still gets the `clz` its body calls.
//!
//! The values are the ones `u64::count_ones`/`leading_zeros`/`trailing_zeros`
//! give, including the two edges where a naive loop is wrong: `0` (all 64 bits
//! are counted) and `u64::MAX` (none are).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-numbits-{}", std::process::id()));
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
            "[package]\nname = \"numbits\"\nedition = \"3.0.6\"\n\n[quality]\nprofile = \"standard\"\n",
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

/// One program printing every function's edge cases, so a wrong loop shows up as
/// a wrong number rather than as a passing `lat check`.
const EDGES: &str = r#"use std::numeric::{bitlen, clz, ctz, popcount, pow2};

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 64, work <= 64, mem <= 16)
{
  // 64 is the u64 width: the three count functions must agree with it at both
  // ends, and a 0 bit or a 0 count is the case a loop body usually forgets.
  println!("{} {} {}", popcount(0u64), popcount(11u64), popcount(18446744073709551615u64));
  println!("{} {} {}", clz(0u64), clz(1u64), clz(18446744073709551615u64));
  println!("{} {} {}", ctz(0u64), ctz(8u64), ctz(18446744073709551615u64));
  println!("{} {} {}", bitlen(0u64), bitlen(255u64), bitlen(18446744073709551615u64));
  println!("{} {} {}", pow2(0u64), pow2(5u64), pow2(63u64));
  0
}
"#;

#[test]
fn the_bit_functions_answer_the_rust_values() {
    let p = scratch("edges", EDGES);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", text(&o));
    assert_eq!(
        String::from_utf8_lossy(&o.stdout),
        "0 3 64\n64 63 0\n64 3 0\n0 8 64\n1 32 9223372036854775808\n0\n"
    );
}

/// The same answers through the native leg: `lat test --backend both` runs the
/// interpreter and the native executable and compares their verdicts.
#[test]
fn the_bit_functions_agree_between_the_executors() {
    let src = r#"use std::numeric::{bitlen, clz, ctz, popcount, pow2};

#[test]
fn bit_functions_agree(cap: &Cap[stdio]) -> bool
  eff(stdio) cost(time <= 2048, work <= 2048, mem <= 64)
{
  popcount(0u64) == 0u64
    && popcount(11u64) == 3u64
    && popcount(18446744073709551615u64) == 64u64
    && clz(0u64) == 64u64
    && clz(1u64) == 63u64
    && ctz(0u64) == 64u64
    && ctz(8u64) == 3u64
    && bitlen(0u64) == 0u64
    && bitlen(255u64) == 8u64
    && pow2(5u64) == 32u64
    && pow2(63u64) == 9223372036854775808u64
}
"#;
    let p = scratch("both", src);
    let o = lat(&["test", p.to_str().unwrap(), "--backend", "both"]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("vm == native"), "{t}");
    assert!(!t.contains("DIVERGED"), "{t}");
}

/// A spliced library body may call a sibling (`bitlen` calls `clz`), and the
/// program that names only `bitlen` never names `clz`. Before the link closure
/// this was `E1004/UNKNOWN_NAME` inside the library — a program the checker
/// accepted the call to and could not compile. D-110.
#[test]
fn a_library_body_brings_the_sibling_it_calls() {
    let src = r#"use std::numeric::bitlen;

pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 16, work <= 16, mem <= 8)
{
  println!("{}", bitlen(255u64));
  0
}
"#;
    let p = scratch("sibling", src);
    let o = lat(&["run", p.to_str().unwrap()]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert_eq!(String::from_utf8_lossy(&o.stdout), "8\n0\n");
    assert!(!t.contains("UNKNOWN_NAME"), "{t}");
}

/// …and the closure stays function-granular: naming `bitlen` must not drag in
/// the rest of `std::numeric`, which is what "link the function, not the module"
/// means (D-01.4).
#[test]
fn linking_a_sibling_does_not_link_the_module() {
    let src = r#"use std::numeric::bitlen;

pub fn main() -> i64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  let n = bitlen(255u64);
  if n == 8u64 { 0 } else { 1 }
}
"#;
    let p = scratch("granular", src);
    let o = lat(&["view", p.to_str().unwrap(), "--core"]);
    let t = text(&o);
    assert_eq!(o.status.code(), Some(0), "{t}");
    assert!(t.contains("bitlen"), "{t}");
    assert!(t.contains("clz"), "the callee must be linked:\n{t}");
    assert!(
        !t.contains("factorial") && !t.contains("sum_to"),
        "an uncalled sibling must not be linked:\n{t}"
    );
}
