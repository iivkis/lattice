//! Shift amounts: the obligation is `shift < width`, and the boundary is the
//! whole point.
//!
//! D-77: the goal was stated as `amount - width <= 0`, i.e. `amount <= width`,
//! because goals are non-positive expressions and the strict inequality was not
//! written as one. Exactly one amount fell through — `x << width` — and that is
//! the one amount LLVM defines as poison, while the VM wrapped it to zero: the
//! same program answered `0` in one executor and `1` in the other. The accepted
//! boundary is tested next to the rejected one, because a test that only checks
//! "too large is rejected" would pass for an implementation that rejects
//! every shift.

use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn write(name: &str, src: &str) -> std::path::PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-shift-amount-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    path
}

fn check(name: &str, src: &str) -> (i32, String) {
    let path = write(name, src);
    let out = lat(&["check", path.to_str().unwrap(), "--json"]);
    (out.status.code().unwrap_or(-1), stdout(&out))
}

fn clean(name: &str, src: &str) {
    let (code, out) = check(name, src);
    assert_eq!(code, 0, "{out}");
}

fn rejected(name: &str, src: &str, diagnostic: &str) {
    let (code, out) = check(name, src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains(diagnostic), "{out}");
}

fn shifted(ty: &str, amount: &str, op: &str) -> String {
    format!("pub fn sh(x: {ty}) -> {ty} {{\n  x {op} {amount}{ty}\n}}\n")
}

/// `x << width` is the amount LLVM leaves undefined; it is a rejection now.
///
/// The file names are distinct per test on purpose: tests in one binary run on
/// several threads, and both boundary tests originally wrote `left-{ty}.lat`
/// into the same directory, so `clean` sometimes read the rejecting program and
/// the suite failed about one run in three — a race in the fixture, not in the
/// checker.
#[test]
fn a_shift_by_the_full_width_is_rejected() {
    for (ty, width) in [("u64", 64), ("u32", 32), ("u8", 8)] {
        let src = shifted(ty, &width.to_string(), "<<");
        rejected(
            &format!("full-{ty}"),
            &src,
            &format!("shift amount below {width}"),
        );
    }
}

/// …and the largest legal amount still compiles, so the boundary did not move
/// one step too far: `width - 1` is exactly what `x << width` must not be.
#[test]
fn a_shift_by_one_less_than_the_width_is_accepted() {
    for (ty, width) in [("u64", 64), ("u32", 32), ("u8", 8)] {
        let src = shifted(ty, &(width - 1).to_string(), "<<");
        clean(&format!("last-{ty}"), &src);
    }
}

/// A right shift carries the same obligation: `>> width` is poison as well.
#[test]
fn a_right_shift_has_the_same_boundary() {
    rejected(
        "right-too-far",
        &shifted("u64", "64", ">>"),
        "shift amount below 64",
    );
    clean("right-last", &shifted("u64", "63", ">>"));
}

/// An amount the solver cannot bound is rejected, and the witness names the
/// width — not `width + 1`, which is what the off-by-one used to produce.
#[test]
fn an_unknown_amount_is_rejected_with_the_width_as_the_witness() {
    let src = "pub fn sh(x: u64, n: u64) -> u64 {\n  x << n\n}\n";
    rejected("unknown-amount", src, "shift amount below 64");
    let (_, out) = check("unknown-amount", src);
    assert!(out.contains("n=64"), "{out}");
}

/// The obligation is about the source expression, so a `requires` clause on the
/// amount discharges it: `x << n` is legal when the caller promises `n < 64`.
#[test]
fn a_requirement_on_the_amount_makes_the_shift_provable() {
    let src = "pub fn sh(x: u64, n: u64) -> u64\n  requires n < 64u64\n{\n  x << n\n}\n";
    clean("bounded-amount", src);
}

/// The rejection happens before any executor runs, so no backend can disagree
/// about a program that is not accepted: this is the program D-77 measured
/// (`DIVERGED t_shift_amount`), and it no longer reaches the executors at all.
#[test]
fn a_rejected_shift_never_reaches_the_executors() {
    let src = "pub fn sh(x: u64) -> u64 {\n  x << 64u64\n}\n\n\
               #[test]\nfn t_shift() -> bool {\n  sh(1u64) == 0u64\n}\n";
    let path = write("both-backends", src);
    let out = lat(&["test", path.to_str().unwrap(), "--backend", "both"]);
    let text = stdout(&out);
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("shift amount below 64"), "{text}");
    assert!(!text.contains("DIVERGED"), "{text}");
    assert!(!text.contains("passed"), "{text}");
}
