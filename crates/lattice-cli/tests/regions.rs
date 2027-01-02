//! Region parameters and capture (D-15).
//!
//! A region may only read values it defines itself or receives as a parameter
//! (§5). `lattice-expand` used to lower `if x > 0 { x + 1 }` into a `then`
//! region that read `x` and `1` straight from the enclosing region: legal as
//! text, meaningless as data flow. Erasure mapped the parameters positionally,
//! the extra operands became ghosts, and `add` lowered to a function that
//! returned its first argument — silently, with no diagnostic anywhere.
//!
//! The fix is `lattice_expand::sew`, which threads every out-of-region read as
//! a fresh region parameter and rewires the edges that supply it. These tests
//! pin the *observable* consequences: a program that reads an outer value
//! computes the arithmetic it says, and the LLVM backend emits SSA whose
//! `phi`s name real incoming edges instead of a placeholder.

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
    let dir = lattice_tool::scratch::base().join(format!("lat-regions-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run(name: &str, src: &str, entry: &str, args: &[&str]) -> String {
    let p = scratch(name, src);
    let mut argv = vec!["run", p.to_str().unwrap(), "--entry", entry];
    for a in args {
        argv.push("--arg");
        argv.push(a);
    }
    let o = lat(&argv);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    stdout(&o).trim().to_string()
}

/// A single arm reading two values from the enclosing region.
#[test]
fn an_if_arm_reads_outer_values() {
    let src = r#"
pub fn pick(x: u64) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  if x > 3 { x + 1 } else { x }
}
"#;
    assert_eq!(run("pick_hi", src, "pick", &["5"]), "6");
    assert_eq!(run("pick_lo", src, "pick", &["1"]), "1");
}

/// Both arms capture, and the join's parameter is fed by both edges.
#[test]
fn both_arms_of_an_if_capture() {
    let src = r#"
pub fn scale(x: u64) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  if x > 1 { x * 2 } else { x + 10 }
}
"#;
    assert_eq!(run("scale_hi", src, "scale", &["4"]), "8");
    assert_eq!(run("scale_lo", src, "scale", &["1"]), "11");
}

/// Nested `if`: a capture in an inner region has to be threaded twice.
#[test]
fn a_nested_if_threads_outwards() {
    let src = r#"
pub fn grade(x: u64) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  if x > 10 {
    if x > 20 { x + 2 } else { x + 1 }
  } else {
    x
  }
}
"#;
    assert_eq!(run("grade_hi", src, "grade", &["30"]), "32");
    assert_eq!(run("grade_mid", src, "grade", &["15"]), "16");
    assert_eq!(run("grade_lo", src, "grade", &["5"]), "5");
}

/// `for`: the induction variable, the bound and the accumulator all live in the
/// head region, and the back edge has to pass the *current* ones.
#[test]
fn a_for_loop_sums_its_range() {
    let src = r#"
pub fn sum4() -> u64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  let s = for i in 0..4 with (acc = 0) { acc = acc + i; };
  s
}
"#;
    assert_eq!(run("sum4", src, "sum4", &[]), "6");
}

/// `while`: the guard reads a value that the body updates.
#[test]
fn a_while_loop_counts_up() {
    let src = r#"
pub fn count(n: u64) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  let r = while (k > 0) with (k = n, i = 0) meas(k, LINEAR) inv(i + k == n) {
    i = i + 1;
    k = k - 1;
  };
  i
}
"#;
    assert_eq!(run("count", src, "count", &["5"]), "5");
}

/// The backend half of D-15: the emitted IR must define what it uses, and a
/// region parameter must be a `phi` over the real incoming edges.
#[test]
fn the_backend_emits_ssa_for_branchy_code() {
    let src = r#"
pub fn pick(x: u64) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  if x > 3 { x + 1 } else { x }
}
"#;
    let p = scratch("ir_pick", src);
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
    let ir = std::fs::read_to_string(&out).unwrap();
    assert!(
        ir.contains("phi i64 [ %v") && ir.contains(", %R"),
        "region parameters must be phis over incoming edges:\n{ir}"
    );
    assert!(
        !ir.contains("[ 0, %R"),
        "a phi must not name itself as its predecessor:\n{ir}"
    );
    // The comparison has to be typed by its operands: `icmp sgt i1 %v0, %v1`
    // was emitted for `x > 3` because a comparison's *result* is a bool. The
    // operand is `u64`, so the ordering predicate itself is unsigned (D-69).
    assert!(
        ir.contains("icmp ugt i64 "),
        "comparison operands keep their own type:\n{ir}"
    );
}
