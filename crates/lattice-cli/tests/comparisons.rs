//! Ordering comparisons on integers (D-69).
//!
//! `LirTy::Int` carries signedness, but the LLVM backend emitted `slt`/`sle`/
//! `sgt`/`sge` for every `cmp:` instruction, so an unsigned operand above its
//! signed midpoint was read as negative. `255u8 > 1u8` was false natively and
//! `1u64 < 9223372036854775808u64` was true, while the VM — whose values are
//! untyped `i128` — answered correctly. The two executors disagreed on ordinary
//! source.
//!
//! The dangerous half is the guard: `Vec::get(i)` lowers to `i < len` before the
//! element load, so an index of `2^63` compared less than a length of one and the
//! `Some` edge executed, reading an element that is not there — in a program with
//! no `unsafe` in it. Equality (`eq`/`ne`) is sign-agnostic and unchanged, and a
//! value whose type the emitter does not know still gets the signed predicate.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-compare-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn answer(name: &str, src: &str) -> i64 {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    stdout(&o)
        .trim()
        .parse()
        .unwrap_or_else(|_| panic!("`{name}` printed {}", stdout(&o)))
}

/// A native `main -> i64` reaches the shell as one byte, so the comparison is
/// against the VM answer modulo 256 (two's complement, like the C exit status).
fn native(name: &str, src: &str) -> i64 {
    let p = scratch(name, src);
    let exe = p.with_extension("native");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
    ]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}{}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
    Command::new(exe)
        .status()
        .expect("run native program")
        .code()
        .unwrap() as i64
}

fn agree(name: &str, src: &str, expected: i64) {
    let vm = answer(name, src);
    assert_eq!(vm, expected, "the VM answers {expected}");
    let byte = ((vm % 256) + 256) % 256;
    assert_eq!(native(name, src), byte, "the two executors agree");
}

/// An unsigned operand is ordered by value at its own width, all the way up to
/// `u64::MAX` — not by its bit pattern read as signed.
#[test]
fn unsigned_order_is_by_value() {
    let src = r#"
pub fn main() -> i64 {
  let ok =
    (255u8 > 1u8) && (1u8 < 255u8) && (255u8 >= 255u8) && (1u8 <= 255u8)
    && (65535u16 > 1u16) && (1u16 < 65535u16)
    && (4294967295u32 > 1u32) && (1u32 < 4294967295u32)
    && (9223372036854775808u64 > 1u64) && (1u64 < 9223372036854775808u64)
    && (18446744073709551615u64 > 1u64)
    && (2u8 == 2u8) && (3u32 != 4u32);
  if ok { 42 } else { 99 }
}
"#;
    agree("unsigned", src, 42);
}

/// A signed operand keeps its sign: `-1` is less than `1` at every width. A
/// blanket switch to unsigned predicates would break exactly these cases.
#[test]
fn signed_order_keeps_its_sign() {
    let src = r#"
pub fn main() -> i64 {
  let ok =
    (-1i8 < 1i8) && (1i8 > -1i8) && (127i8 > 1i8)
    && (-1i16 < 1i16) && (-1i32 < 1i32) && (-1i64 < 1i64)
    && (1i64 > -1i64) && (-9223372036854775808i64 < 0i64);
  if ok { 42 } else { 99 }
}
"#;
    agree("signed", src, 42);
}

/// `Vec::get` past `i64::MAX`: the guard must send the index to `None`, not let
/// it through to an element load. Before the fix the native answer was `7` (the
/// index times the element size wrapped onto element 0).
#[test]
fn a_bounds_guard_above_i64_max_reports_none() {
    let src = r#"
pub fn main() -> i64 {
  let mut v: own Vec[u64] = Vec::new();
  v.push(7u64);
  let got = match v.get(9223372036854775808u64) { Some(x) => x as i64, None => -1 };
  let far = match v.get(18446744073709551615u64) { Some(x) => x as i64, None => -2 };
  v.free();
  got + far
}
"#;
    agree("guard", src, -3);
}

/// The predicate is chosen from the operand's type, and the IR says so: an
/// unsigned comparison is `icmp u*`, a signed one `icmp s*`.
#[test]
fn the_emitted_predicate_follows_the_operand_type() {
    let src = r#"
pub fn main() -> i64 {
  let hi = 200u8;
  let lo = 3u8;
  let a = if hi > lo { 1i64 } else { 0i64 };
  let b = if hi < lo { 1i64 } else { 0i64 };
  let s = -5i64;
  let t = 5i64;
  let c = if s < t { 1i64 } else { 0i64 };
  a + b + c
}
"#;
    let p = scratch("predicate", src);
    let out = p.with_extension("ll");
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let text = std::fs::read_to_string(out).expect("read IR");
    assert!(text.contains("icmp ugt i8"), "{text}");
    assert!(text.contains("icmp ult i8"), "{text}");
    assert!(text.contains("icmp slt i64"), "{text}");
    assert!(!text.contains("icmp sgt i8"), "{text}");
    assert!(!text.contains("icmp slt i8"), "{text}");
}
