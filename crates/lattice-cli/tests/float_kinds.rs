//! The 16-bit float formats (D-13): `f16` is IEEE binary16, `bf16` is
//! bfloat16, and the two are different types that happen to share a width.
//! Arithmetic rounds to the operand format — at the source level (a sum of
//! two `f16` values is an `f16`, not an `f32` wearing a narrower name), in
//! the VM, and in the native build — and a literal that does not fit its
//! solved format is refused instead of silently becoming an infinity.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-float-kinds-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    path
}

fn stdout(output: &Output) -> String {
    let mut text = String::from_utf8_lossy(&output.stdout).to_string();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    text
}

const HEADER: &str = "eff() cost(time <= 16, work <= 16, mem = 0)";

/// A program whose `main` returns 0 exactly when its assertion holds.
fn prog(body: &str) -> String {
    format!("pub fn main() -> i64 {HEADER} {{\n{body}\n}}\n")
}

fn run_ok(name: &str, src: &str) {
    let path = scratch(name, src);
    let output = lat(&["run", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert_eq!(text.trim(), "0", "{text}");
}

/// The same program, built natively: the exit code is `main`'s return value.
fn native_ok(name: &str, src: &str) {
    use lattice_llvm::toolchain::Toolchain;
    if !Toolchain::detect().can_build_native() {
        return;
    }
    let path = scratch(name, src);
    let bin = path.with_extension("");
    let output = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        bin.to_str().unwrap(),
    ]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    let output = Command::new(&bin).output().expect("run native binary");
    assert_eq!(output.status.code(), Some(0), "native exit");
}

fn check_reject(name: &str, src: &str, want: &str) {
    let path = scratch(name, src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains(want), "{text}");
}

fn check_ok(name: &str, src: &str) {
    let path = scratch(name, src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
}

const TIE: &str = "    let a: f16 = 0.1f16;\n    let b: f16 = 0.2f16;\n    let c: f16 = a + b;\n    if c == 0.2998046875f16 { 0 } else { 1 }";
const OVERFLOW: &str =
    "    let a: f16 = 300.0f16;\n    let c: f16 = a * a;\n    if c - c == 0.0f16 { 1 } else { 0 }";
const EDGE_TIE: &str = "    let m: f16 = 65504.0f16;\n    let s: f16 = 16.0f16;\n    let a: f16 = m + s;\n    if a - a == 0.0f16 { 1 } else { 0 }";
const COMPUTED: &str = "    let m: f16 = 1.5f16;\n    let s: f16 = 2.25f16;\n    let a: f16 = m + s;\n    let b: f16 = a * a;\n    if b == 14.0625f16 { 0 } else { 1 }";
const SUBNORMAL: &str =
    "    let y: f16 = 5.9604644775390625e-8f16;\n    if y > 0.0f16 { 0 } else { 1 }";
const BF_WIDE: &str = "    let a: bf16 = 1.0e30bf16;\n    if a - a == 0.0bf16 { 0 } else { 1 }";
const BF_TIE: &str = "    let x: bf16 = 1.0bf16;\n    let y: bf16 = 0.00390625bf16;\n    let z: bf16 = x + y;\n    if z == x { 0 } else { 1 }";
const BF_NAN: &str = "    let a: bf16 = 1.0e30bf16;\n    let i: bf16 = a * a;\n    let n: bf16 = i - i;\n    if n == n { 1 } else { 0 }";
const CAST_F16_INF: &str =
    "    let a: f16 = 65520.0f32 as f16;\n    if a - a == 0.0f16 { 1 } else { 0 }";
const CAST_BF_FINITE: &str =
    "    let a: bf16 = 65520.0f32 as bf16;\n    if a - a == 0.0bf16 { 0 } else { 1 }";
const INT_CAST: &str = "    let a: bf16 = 70000 as bf16;\n    if a == 70144.0bf16 { 0 } else { 1 }";

#[test]
fn f16_addition_rounds_once_to_binary16() {
    // 0.1f16 + 0.2f16 is exactly 0.2999267578125 — the exact midpoint of the
    // two neighbouring binary16 values. Ties-to-even takes the even one
    // (0.2998046875), which is not the nearest decimal 0.3f16 (0.300048828125):
    // a wide intermediate that forgot to round would answer differently.
    run_ok("f16-tie", &prog(TIE));
    native_ok("f16-tie", &prog(TIE));
}

#[test]
fn f16_overflow_is_infinity_at_the_format_not_wide() {
    // 300^2 = 90000 fits an f64 (and an f32) but not binary16, whose largest
    // finite is 65504: the product is the format's infinity, and inf - inf
    // is NaN, not zero.
    run_ok("f16-overflow", &prog(OVERFLOW));
    native_ok("f16-overflow", &prog(OVERFLOW));
}

#[test]
fn f16_tie_at_the_overflow_edge_goes_to_infinity() {
    // 65504 + 16 is the exact midpoint between the largest binary16 (odd
    // significand) and the would-be next binade; ties-to-even lands on the
    // binade, which the format spells infinity.
    run_ok("f16-edge-tie", &prog(EDGE_TIE));
    native_ok("f16-edge-tie", &prog(EDGE_TIE));
}

#[test]
fn f16_operations_on_computed_values_stay_f16() {
    // Not literals in disguise: `a` is a computed value, and `a * a` must
    // still be an f16 operation (before D-13 it promoted to f32 and the
    // annotation was a type error).
    run_ok("f16-computed", &prog(COMPUTED));
    native_ok("f16-computed", &prog(COMPUTED));
}

#[test]
fn f16_smallest_subnormal_is_positive() {
    run_ok("f16-subnormal", &prog(SUBNORMAL));
    native_ok("f16-subnormal", &prog(SUBNORMAL));
}

#[test]
fn bf16_keeps_the_wide_exponent_range() {
    // 1e30 is unrepresentable in binary16 at any rounding; bfloat16 holds
    // it comfortably (its range is f32's), so a - a is a genuine zero.
    run_ok("bf16-wide", &prog(BF_WIDE));
    native_ok("bf16-wide", &prog(BF_WIDE));
}

#[test]
fn bf16_rounding_is_bfloat_not_binary16() {
    // 1 + 2^-8 is the exact midpoint of the two bf16 neighbours of 1.0;
    // ties-to-even keeps 1.0. In binary16 the same sum would be exact.
    run_ok("bf16-tie", &prog(BF_TIE));
    native_ok("bf16-tie", &prog(BF_TIE));
}

#[test]
fn bf16_nan_from_infinity_minus_itself() {
    run_ok("bf16-nan", &prog(BF_NAN));
    native_ok("bf16-nan", &prog(BF_NAN));
}

#[test]
fn the_same_magnitude_casts_differently_per_format() {
    // 65520: binary16 rounds it to infinity (the tie above), bfloat16 to
    // the finite 65536. One numeric value, two formats, two answers.
    run_ok("cast-f16-inf", &prog(CAST_F16_INF));
    native_ok("cast-f16-inf", &prog(CAST_F16_INF));
    run_ok("cast-bf-finite", &prog(CAST_BF_FINITE));
    native_ok("cast-bf-finite", &prog(CAST_BF_FINITE));
}

#[test]
fn int_casts_round_once_from_the_integer() {
    // 70000 at the bf16 grid (ulp 256 up there) is 70144.
    run_ok("int-cast", &prog(INT_CAST));
    native_ok("int-cast", &prog(INT_CAST));
}

#[test]
fn out_of_range_literals_are_refused() {
    check_reject(
        "lit-f16-used",
        &prog("    let a: f16 = 70000.0f16;\n    if a > 0.0f16 { 0 } else { 1 }"),
        "FLOAT_LIT_RANGE",
    );
    check_reject(
        "lit-f16-unused",
        &prog("    let a = 70000.0f16;\n    0"),
        "FLOAT_LIT_RANGE",
    );
    check_reject(
        "lit-f32-annotated",
        &prog("    let a: f32 = 1.0e100;\n    if a > 0.0f32 { 0 } else { 1 }"),
        "FLOAT_LIT_RANGE",
    );
    check_reject(
        "lit-f16-annotated",
        &prog("    let a: f16 = 70000.0;\n    if a > 0.0f16 { 0 } else { 1 }"),
        "FLOAT_LIT_RANGE",
    );
    check_reject(
        "lit-const-f32",
        "pub const X: f32 = 1.0e100;\n\npub fn main() -> i64 eff() cost(time <= 8, work <= 8, mem = 0) {\n    0\n}\n",
        "FLOAT_LIT_RANGE",
    );
    check_reject(
        "lit-const-f16",
        "pub const X: f16 = 70000.0;\n\npub fn main() -> i64 eff() cost(time <= 8, work <= 8, mem = 0) {\n    0\n}\n",
        "FLOAT_LIT_RANGE",
    );
}

#[test]
fn in_range_literals_still_pass() {
    check_ok(
        "lit-f16-max",
        &prog("    let a: f16 = 65504.0f16;\n    if a > 0.0f16 { 0 } else { 1 }"),
    );
    check_ok(
        "lit-unsuffixed-f64",
        &prog("    let a = 1.0e100;\n    if a > 0.0 { 0 } else { 1 }"),
    );
    check_ok(
        "lit-bf16-wide",
        &prog("    let a: bf16 = 1.0e30bf16;\n    if a > 0.0bf16 { 0 } else { 1 }"),
    );
}

/// A move is not arithmetic. A single-lane `par` join reaches the emitter's
/// `Copy` arm, which used to emit `fadd %v, 0.0` — turning -0 into +0
/// natively while the VM's value copy kept it (found 2026-12-30, P0).
/// `1.0 / -0.0` is -inf, so the sign of zero is observable after the move
/// on both legs, for every format.
#[test]
fn signed_zero_survives_a_move() {
    for (name, kind) in [
        ("move-f64", ""),
        ("move-f32", "f32"),
        ("move-f16", "f16"),
        ("move-bf16", "bf16"),
    ] {
        let src = prog(&format!(
            "    let w = par {{ let a = -0.0{kind}; }};\n    let r = 1.0{kind} / w;\n    if r < 0.0{kind} {{ 0 }} else {{ 1 }}"
        ));
        run_ok(name, &src);
        native_ok(name, &src);
    }
}

const ROUNDING: &str = "    let a: f64 = -1.5;\n    let p: f64 = 2.75;\n    let mut bad: i64 = 0;\n    if a.floor() != -2.0 { bad += 1; }\n    if a.ceil() != -1.0 { bad += 1; }\n    if a.trunc() != -1.0 { bad += 1; }\n    if p.floor() != 2.0 { bad += 1; }\n    if p.ceil() != 3.0 { bad += 1; }\n    if p.trunc() != 2.0 { bad += 1; }\n    bad";
const ROUNDING_WIDTHS: &str = "    let a: f32 = -1.5f32;\n    let b: f16 = 1.75f16;\n    let c: bf16 = -1.5bf16;\n    let mut bad: i64 = 0;\n    if a.floor() != -2.0f32 { bad += 1; }\n    if a.trunc() != -1.0f32 { bad += 1; }\n    if b.floor() != 1.0f16 { bad += 1; }\n    if b.ceil() != 2.0f16 { bad += 1; }\n    if c.ceil() != -1.0bf16 { bad += 1; }\n    if c.floor() != -2.0bf16 { bad += 1; }\n    bad";
const ROUNDING_NAN: &str =
    "    let m: f64 = 1.0e300;\n    let i: f64 = m * m;\n    let n: f64 = i - i;\n    if n.floor() == n.floor() { 1 } else { 0 }";

#[test]
fn floor_ceil_trunc_are_methods_on_both_legs() {
    // §5 float ops at the surface (D-49): x.floor()/ceil()/trunc() lower to
    // the FFloor/FCeil/FTrunc Core ops the op-matrix already checks, so the
    // pin here is the surface form itself, on both executors.
    run_ok("rounding-methods", &prog(ROUNDING));
    native_ok("rounding-methods", &prog(ROUNDING));
}

#[test]
fn floor_ceil_trunc_keep_the_receiver_width() {
    run_ok("rounding-widths", &prog(ROUNDING_WIDTHS));
    native_ok("rounding-widths", &prog(ROUNDING_WIDTHS));
}

#[test]
fn rounding_a_nan_stays_a_nan() {
    run_ok("rounding-nan", &prog(ROUNDING_NAN));
    native_ok("rounding-nan", &prog(ROUNDING_NAN));
}
