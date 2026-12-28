//! The backend is not trusted (D-71): every integer operation it emits is compared
//! with an independent table of what the LIR operation means for its operand type,
//! and a disagreement fails the build instead of shipping a similar instruction.
//!
//! These are the two cells that actually disagreed — a signed predicate on an
//! unsigned operand (D-69) and an arithmetic shift on an unsigned value — checked
//! end to end, through code generation and both executors.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn file(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-translation-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(name);
    std::fs::write(&p, src).unwrap();
    p
}

fn stdout(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

/// `u64::MAX > 1` is true, and `u64::MAX >> 1` is `2^63-1`. Both live in the half of
/// the range where a signed predicate or an arithmetic shift answers differently,
/// and both used to answer differently natively.
#[test]
fn unsigned_ordering_and_shifts_survive_the_backend() {
    let p = file(
        "unsigned-edges.lat",
        "#[test]\npub fn compares() -> bool\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  u64::MAX > 1u64 && 1u64 < u64::MAX && u64::MAX >= u64::MAX\n}\n\n#[test]\npub fn shifts() -> bool\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  (u64::MAX >> 1u64) == 9223372036854775807u64\n}\n",
    );
    let out = lat(&["test", p.to_str().unwrap()]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(0), "{text}");
    // The default is every executor the host has: the answer is one answer, and
    // the note says which executors produced it.
    assert!(
        text.contains("ok      compares (vm+jit+native, jit: no machine code)"),
        "{text}"
    );
    assert!(
        text.contains("ok      shifts (vm+jit+native, jit: no machine code)"),
        "{text}"
    );
}

/// The emitted IR is the thing that was checked, so its shape is worth pinning: an
/// unsigned comparison uses `ult`, an unsigned right shift uses `lshr`.
#[test]
fn the_emitted_instructions_carry_the_operand_signedness() {
    let p = file(
        "emit-shape.lat",
        "pub fn below(a: u64, b: u64) -> bool\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  a < b\n}\n\npub fn half(a: u64) -> u64\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  a >> 1u64\n}\n",
    );
    let ir = p.with_extension("ll");
    let out = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    let text = std::fs::read_to_string(&ir).unwrap();
    assert!(text.contains("icmp ult i64"), "{text}");
    assert!(text.contains("lshr i64"), "{text}");
    assert!(
        !text.contains("icmp slt i64"),
        "a signed predicate is wrong here"
    );
    assert!(
        !text.contains("ashr i64"),
        "an arithmetic shift is wrong here"
    );
}
