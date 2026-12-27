//! Numeric widths at an operation (§2 literals, §4 types) — D-17.
//!
//! Types are checked, but an operation still has to be told at what width it
//! runs. Lowering used to pass the operands through untouched, so `b + a` with
//! `b: u64` and `a: u32` reached the backend as `add i64 %v1, %v0` with an
//! `i32` operand, and the `fold` with a `u32` bound declared a `u64` region
//! parameter fed by an `i32`. clang rejected both; the VM computed them, because
//! its values are untyped.
//!
//! The fix is at lowering: the narrower operand gets an explicit `Op::Cast`, and
//! an unsuffixed literal takes its context's type instead of the default `i64`.
//! These tests pin the values (VM) and the fact that the same program compiles
//! (backend), because a silent widening in one place and not the other is
//! exactly how the two disagree.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-numeric-{}", std::process::id()));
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

/// `lat build --target llvm-ir` must succeed; the point is that the IR is
/// well-typed, which is what clang's verifier checks.
fn emits_ir(name: &str, src: &str) -> String {
    let p = scratch(name, src);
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
    std::fs::read_to_string(&out).unwrap()
}

const MIXED: &str = r#"
pub fn add(a: u32, b: u64) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  b + a
}

pub fn below(a: u32, b: u64) -> bool
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  b < a
}

pub fn signed_mix(a: u32, b: i32) -> i64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  b + a
}
"#;

#[test]
fn mixed_widths_compute_at_the_wider_type() {
    let src = format!(
        "{MIXED}\n{}\n",
        "pub fn shift_guard(a: u64, b: u32) -> u64\n  requires b < 64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  a << b\n}\n"
    );
    assert_eq!(run("add", &src, "add", &["3", "10"]), "13");
    assert_eq!(run("below_true", &src, "below", &["3", "10"]), "false");
    assert_eq!(run("below_false", &src, "below", &["30", "10"]), "true");
    assert_eq!(run("signed_mix", &src, "signed_mix", &["5", "-2"]), "3");
    // The shift amount is a guarded parameter: LIA proves `b < 64`, which the
    // bit-vector tactic could not (it rejected `a << 3` as well).
    assert_eq!(run("shift_guard", &src, "shift_guard", &["1", "3"]), "8");
}

#[test]
fn mixed_widths_emit_well_typed_ir() {
    let ir = emits_ir("mixed", MIXED);
    // An unsigned narrow operand is `zext`, a signed one `sext`: the cast is
    // explicit in the IR, which is what the assembler needs.
    assert!(
        ir.contains("zext i32 ") && ir.contains(" to i64"),
        "the unsigned narrow operand is extended in the IR:\n{ir}"
    );
    assert!(
        ir.contains("sext i32 ") && ir.contains(" to i64"),
        "the signed narrow operand is sign-extended in the IR:\n{ir}"
    );
    // Every comparison names the type of its operands; mixing widths would show
    // up as a `icmp` whose operand was defined at another width, which the
    // backend cannot emit — the build succeeding is the real check here. Both
    // operands of `below` are `u64` after the `zext`, so the ordering predicate
    // is unsigned (D-69; it used to be `slt`, which mis-ordered values above
    // `2^63`).
    assert!(ir.contains("icmp ult i64 "), "comparison is typed:\n{ir}");
}

/// An unsuffixed literal takes the type of its context (§2) instead of the
/// default `i64`: `a + 1` in a function returning `u32` must return `u32`.
#[test]
fn a_literal_adopts_the_operands_type() {
    let src = r#"
pub fn inc(a: u32) -> u32
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a + 1
}

pub fn cmp(a: u32) -> bool
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a == 7
}

pub fn div(a: u32) -> u32
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a / 2
}
"#;
    assert_eq!(run("inc", src, "inc", &["41"]), "42");
    assert_eq!(run("cmp_true", src, "cmp", &["7"]), "true");
    assert_eq!(run("cmp_false", src, "cmp", &["8"]), "false");
    assert_eq!(run("div", src, "div", &["7"]), "3");
    emits_ir("literal_ty", src);
}

/// The original symptom: a `fold` whose parameter is `u32` and whose counter is
/// `u64` — the region head was declared `u64` and fed an `i32`.
#[test]
fn a_fold_with_a_narrow_parameter_builds() {
    let src = r#"
pub fn pow10(n: u32) -> u64
  requires n <= 19
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (acc = 1, i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
    if i < n { next acc = acc * 10, i = i + 1; } else { done acc; }
  }
}
"#;
    assert_eq!(run("pow10", src, "pow10", &["3"]), "1000");
    emits_ir("fold_narrow", src);
}

/// A `for` whose bound is narrower than the index: the bound is converted once,
/// before the head, and the loop still counts to the right place.
#[test]
fn a_for_bound_narrower_than_the_index() {
    let src = r#"
pub fn sum(n: u32) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) { acc = acc + i; };
  s
}
"#;
    assert_eq!(run("sum", src, "sum", &["4"]), "6");
    emits_ir("for_narrow", src);
}

/// `--arg` is read as the parameter's type: `3` for an `f64` parameter is `3.0`.
#[test]
fn a_float_argument_may_be_written_as_an_integer() {
    let src = r#"
pub fn scale(a: u32, b: f64) -> f64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  b * (a as f64)
}
"#;
    assert_eq!(run("scale", src, "scale", &["3", "3"]), "9");
}

/// A float literal is not an integer context: `a < 2.5` with `a: u64` compares
/// at `f64`. Adopting the operand's type there turned `2.5` into `2`, and the
/// answer was silently wrong; `add double 1.5e0, 0` (a constant introduced with
/// an integer instruction) is not IR either. The literal is now a bitcast so
/// signed zero and NaN bits survive.
#[test]
fn a_float_literal_widens_the_operation() {
    let src = r#"
pub fn below(a: u64) -> bool
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a < 2.5
}

pub fn scaled(a: u64) -> f64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a + 1.5
}

pub fn twos(a: f64) -> f64
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  a * 2
}
"#;
    assert_eq!(run("below_float", src, "below", &["2"]), "true");
    assert_eq!(run("below_float_no", src, "below", &["3"]), "false");
    assert_eq!(run("scaled", src, "scaled", &["2"]), "3.5");
    assert_eq!(run("twos", src, "twos", &["1.5"]), "3");
    let ir = emits_ir("float_literal", src);
    assert!(
        ir.contains("uitofp i64 "),
        "the unsigned integer operand is converted:\n{ir}"
    );
    assert!(
        !ir.contains("= add double "),
        "a float constant is introduced without integer arithmetic:\n{ir}"
    );
    assert!(
        ir.contains("bitcast i64 "),
        "float literal bits are preserved:\n{ir}"
    );
    assert!(
        ir.contains("fcmp olt double "),
        "the comparison is a float one:\n{ir}"
    );
}
