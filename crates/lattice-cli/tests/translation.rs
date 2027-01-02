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
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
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

/// A `bool` that crosses a region exit keeps its kind in all three executors.
///
/// The chain used to answer `Value::Int` for every value it returned, whatever the
/// plan said the lane held, so `pub fn main(n: u64) -> bool` with a loop in it
/// printed `0` under `LAT_JIT=0` and `false` under `LAT_JIT=1` — the one place the
/// second executor and machine code disagreed about a value's *kind* rather than
/// its number. The per-operation matrix in `lattice-vm/tests/op_semantics.rs`
/// found it; this test is what keeps it found, and it is the shape the benchmark
/// gate could never see: nine benchmarks return integers.
#[test]
fn a_bool_survives_the_region_exit_in_every_executor() {
    let p = file(
        "bool-exit.lat",
        "pub fn main(n: u64) -> bool {\n    let mut i = 0u64;\n    let mut f = false;\n    while i < n {\n        f = i < 2u64;\n        i = i + 1u64;\n    }\n    f\n}\n",
    );
    let answers = [
        // The interpreted chain: the plan, run by the interpreter (this is the leg
        // that was wrong).
        ("chain", vec![("LAT_JIT", "0")]),
        // The instrumented interpreter: no plan at all.
        ("interpreter", vec![("LAT_JIT", "0"), ("LAT_STATS", "1")]),
        // Machine code, with the counters on so the test can see that it ran.
        (
            "machine code",
            vec![("LAT_JIT", "1"), ("LAT_JIT_STATS", "1")],
        ),
    ];
    for (who, env) in answers {
        let pairs: Vec<(&str, &str)> = env.iter().copied().collect();
        let out = lattice_tool::driver::with_driver(BIN, |d| {
            d.run(
                &["run", p.to_str().unwrap(), "--arg", "5"],
                &pairs,
                None,
            )
            .into_output()
        });
        let text = stdout(&out);
        assert_eq!(out.status.code(), Some(0), "{who}: {text}");
        assert!(
            text.contains("false"),
            "{who} answered `{}` for a `-> bool` function",
            text.trim()
        );
        if who == "machine code" {
            assert!(
                text.contains("compiled 1"),
                "{who}: no machine code ran: {text}"
            );
        }
    }
}
