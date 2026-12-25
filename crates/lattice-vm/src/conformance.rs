//! `lat conformance --op-matrix all` (SPEC v3.0.6 §11.4, §15.2).
//!
//! The matrix runs each VM opcode family over the applicable types and the
//! edge operands named by §11.4 (`0, ±0, ±1, MIN, MAX, ±∞, qNaN, sNaN,
//! subnormals`, filtered by applicability). Every VM result is compared with
//! an independent reference: IEEE 754 / exact integer arithmetic on the host,
//! with `f32` results rounded to single precision.
//!
//! The §11.4 gate is `VM ≡ LLVM`. The LLVM side needs a clang toolchain; when
//! none is available the matrix reports the native side as `skipped` and does
//! not claim it. The VM side is always checked.

use crate::machine::{bin_op, cast_op, tern_op, un_op};
use crate::value::Value;
use lattice_lir::lir::LirTy;
use lattice_llvm::toolchain::Toolchain;

mod native;
use native::{float_bits, Native, Op};

/// The two §15.2 FP modes. `Strict` is the CONFORMANCE gate; `Fast` samples
/// the γ bounds only.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FpMode {
    Strict,
    Fast,
}

impl FpMode {
    pub fn parse(s: &str) -> Option<FpMode> {
        match s {
            "strict" => Some(FpMode::Strict),
            "fast" => Some(FpMode::Fast),
            _ => None,
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            FpMode::Strict => "strict",
            FpMode::Fast => "fast",
        }
    }
}

/// One checked case: the operation, its operands, and the outcome.
#[derive(Clone, Debug)]
pub struct Case {
    pub family: &'static str,
    pub ty: String,
    pub operands: Vec<String>,
    pub expected: String,
    pub actual: String,
    pub ok: bool,
}

#[derive(Clone, Debug, Default)]
pub struct Report {
    pub mode: &'static str,
    pub cases: Vec<Case>,
    /// Number of cases actually compared with emitted LLVM code.
    pub native_checked: usize,
    /// The LLVM side of `VM ≡ LLVM` was not run (no clang on this host).
    pub native_skipped: Option<String>,
    /// `fast` mode: the γ-bound sampling of §11.3 is not implemented, so the
    /// fast run records that it did not check the bounds.
    pub gamma_skipped: Option<String>,
}

impl Report {
    pub fn passed(&self) -> usize {
        self.cases.iter().filter(|c| c.ok).count()
    }

    pub fn failed(&self) -> usize {
        self.cases.len() - self.passed()
    }

    /// Green means every VM case agrees with the reference AND the native side
    /// was checked. A skipped native side keeps the gate red: §11.4 requires
    /// `VM ≡ LLVM` on each target, and an unchecked side must not pass.
    pub fn green(&self) -> bool {
        !self.cases.is_empty()
            && self.failed() == 0
            && self.native_checked == self.cases.len()
            && self.native_skipped.is_none()
            && self.gamma_skipped.is_none()
    }
}

const F64: LirTy = LirTy::Float { bits: 64 };
const F32: LirTy = LirTy::Float { bits: 32 };

fn int(bits: u8, signed: bool) -> LirTy {
    LirTy::Int { bits, signed }
}

/// Edge operands for a float type (§11.4).
fn float_edges(bits: u8) -> Vec<f64> {
    let mut v = vec![
        0.0,
        -0.0,
        1.0,
        -1.0,
        2.0,
        0.5,
        3.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::NAN,
        // A subnormal in the target width.
        if bits == 32 {
            f32::from_bits(1) as f64
        } else {
            f64::from_bits(1)
        },
        if bits == 32 {
            f32::MIN_POSITIVE as f64
        } else {
            f64::MIN_POSITIVE
        },
        if bits == 32 {
            f32::MAX as f64
        } else {
            f64::MAX
        },
        if bits == 32 {
            -(f32::MAX as f64)
        } else {
            -f64::MAX
        },
    ];
    // Ensure the NaN edge is the canonical qNaN; sNaN is covered by a
    // signalling bit pattern that the VM must canonicalise.
    v.push(f64::from_bits(0x7ff0_0000_0000_0001));
    v
}

/// Edge operands for an integer type (`0, ±1, MIN, MAX`).
fn int_edges(bits: u8, signed: bool) -> Vec<i128> {
    let (min, max) = if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    };
    let mut v = vec![0, 1, max];
    if signed {
        v.push(-1);
        v.push(min);
    }
    v
}

/// Round an `f64` to the operation width, matching the VM contract.
fn to_width(x: f64, bits: u8) -> f64 {
    if bits == 32 {
        x as f32 as f64
    } else {
        x
    }
}

/// Bit-level equality for floats, with every NaN treated as one value: the VM
/// canonicalises NaN (§11.3), so payload differences are not a failure.
fn same_float(a: f64, b: f64) -> bool {
    if a.is_nan() || b.is_nan() {
        return a.is_nan() && b.is_nan();
    }
    a.to_bits() == b.to_bits()
}

fn show_value(v: &Value) -> String {
    match v {
        Value::Float(_) => {
            let f = v.as_float().unwrap_or(f64::NAN);
            if f.is_nan() {
                "NaN".into()
            } else {
                format!("{f:?}")
            }
        }
        Value::Int(i) => i.to_string(),
        Value::Bool(b) => b.to_string(),
        other => format!("{other:?}"),
    }
}

fn record_float(
    report: &mut Report,
    native: &mut Native,
    op: Op,
    bits: u8,
    operands: Vec<f64>,
    expected: f64,
    actual: Option<Value>,
) {
    let family = match &op {
        Op::Bin(name, _) | Op::Tern(name, _) | Op::Un(name, _) => family_name(name),
        _ => "float",
    };
    let ty = format!("f{bits}");
    let shown: Vec<String> = operands.iter().map(|x| format!("{x:?}")).collect();
    let x = operands.first().copied().unwrap_or(0.0);
    let y = operands.get(1).copied().unwrap_or(x);
    if let Some(z) = operands.get(2).copied() {
        native.record3(
            report.cases.len(),
            op,
            float_bits(x, bits),
            float_bits(y, bits),
            float_bits(z, bits),
            actual.as_ref(),
        );
    } else {
        native.record(
            report.cases.len(),
            op,
            float_bits(x, bits),
            float_bits(y, bits),
            actual.as_ref(),
        );
    }
    let (actual_s, ok) = match actual {
        Some(v) => {
            let got = v.as_float().unwrap_or(f64::NAN);
            (show_value(&v), same_float(got, expected))
        }
        None => ("trap".into(), false),
    };
    report.cases.push(Case {
        family,
        ty,
        operands: shown,
        expected: if expected.is_nan() {
            "NaN".into()
        } else {
            format!("{expected:?}")
        },
        actual: actual_s,
        ok,
    });
}

struct IntInput {
    shown: Vec<String>,
    raw: (u64, u64),
}

impl IntInput {
    fn ints(x: i128, y: i128) -> Self {
        Self {
            shown: vec![x.to_string(), y.to_string()],
            raw: (x as u64, y as u64),
        }
    }

    fn float(x: f64, bits: u8) -> Self {
        Self {
            shown: vec![format!("{x:?}")],
            raw: (float_bits(x, bits), 0),
        }
    }
}

fn record_int(
    report: &mut Report,
    native: &mut Native,
    op: Op,
    ty: String,
    operands: IntInput,
    expected: Option<i128>,
    actual: Option<Value>,
) {
    let family = if matches!(&op, Op::Cast(_, _)) {
        "cast"
    } else {
        "int"
    };
    native.record(
        report.cases.len(),
        op,
        operands.raw.0,
        operands.raw.1,
        actual.as_ref(),
    );
    let got = actual.as_ref().and_then(|v| v.as_int());
    let ok = match (expected, got) {
        (Some(e), Some(g)) => e == g,
        // The reference traps (division by zero, overflow) and the VM traps too.
        (None, None) => true,
        _ => false,
    };
    report.cases.push(Case {
        family,
        ty,
        operands: operands.shown,
        expected: expected.map_or("trap".into(), |e| e.to_string()),
        actual: actual.map_or("trap".into(), |v| show_value(&v)),
        ok,
    });
}

/// Float arithmetic, comparison and unary families.
fn float_family(report: &mut Report, native: &mut Native, bits: u8) {
    let ty = if bits == 32 { F32 } else { F64 };
    let edges = float_edges(bits);

    for &x in &edges {
        for &y in &edges {
            let ops: [(&'static str, f64); 6] = [
                ("fadd", x + y),
                ("fsub", x - y),
                ("fmul", x * y),
                ("fdiv", x / y),
                ("fmin", ieee_min(x, y)),
                ("fmax", ieee_max(x, y)),
            ];
            for (name, want) in ops {
                let want = to_width(want, bits);
                let got = bin_op(name, &ty, &Value::float(x), &Value::float(y));
                record_float(
                    report,
                    native,
                    Op::Bin(name, ty.clone()),
                    bits,
                    vec![x, y],
                    want,
                    got.ok(),
                );
            }
            // Comparisons follow IEEE: any comparison with NaN is false except `!=`.
            for (pred, want) in [
                ("Eq", x == y),
                ("Ne", x != y),
                ("Lt", x < y),
                ("Le", x <= y),
                ("Gt", x > y),
                ("Ge", x >= y),
            ] {
                let op = format!("fcmp:{pred}");
                let got = bin_op(&op, &ty, &Value::float(x), &Value::float(y)).ok();
                native.record(
                    report.cases.len(),
                    Op::FloatCmp(pred, ty.clone()),
                    float_bits(x, bits),
                    float_bits(y, bits),
                    got.as_ref(),
                );
                let actual = got.and_then(|v| match v {
                    Value::Bool(b) => Some(b),
                    _ => None,
                });
                report.cases.push(Case {
                    family: "fcmp",
                    ty: format!("f{bits}"),
                    operands: vec![format!("{x:?}"), format!("{y:?}")],
                    expected: want.to_string(),
                    actual: actual.map_or("trap".into(), |b| b.to_string()),
                    ok: actual == Some(want),
                });
            }
        }
    }

    // These are genuinely unary LIR operations; no fictitious second operand
    // is needed (or allowed) in either the VM or the native harness.
    for &x in &edges {
        for (name, want) in [
            ("ffloor", x.floor()),
            ("fceil", x.ceil()),
            ("ftrunc", x.trunc()),
        ] {
            let want = to_width(want, bits);
            let got = un_op(name, &ty, &Value::float(x));
            record_float(
                report,
                native,
                Op::Un(name, ty.clone()),
                bits,
                vec![x],
                want,
                got.ok(),
            );
        }
    }

    // FMA has three operands. Use the operation width for both the reference
    // and the VM so the third operand cannot be lost or double-rounded.
    for &x in &edges {
        for &y in &edges {
            for &z in &edges {
                let want = if bits == 32 {
                    (x as f32).mul_add(y as f32, z as f32) as f64
                } else {
                    x.mul_add(y, z)
                };
                let got = tern_op(
                    "ffma",
                    &ty,
                    &Value::float(x),
                    &Value::float(y),
                    &Value::float(z),
                );
                record_float(
                    report,
                    native,
                    Op::Tern("ffma", ty.clone()),
                    bits,
                    vec![x, y, z],
                    to_width(want, bits),
                    got.ok(),
                );
            }
        }
    }

    for &x in &edges {
        let unary = [("fneg", -x), ("fabs", x.abs()), ("fsqrt", x.sqrt())];
        for (name, want) in unary {
            let want = to_width(want, bits);
            let got = un_op(name, &ty, &Value::float(x));
            record_float(
                report,
                native,
                Op::Un(name, ty.clone()),
                bits,
                vec![x],
                want,
                got.ok(),
            );
        }
    }
}

fn family_name(op: &str) -> &'static str {
    match op {
        "fadd" => "fadd",
        "fsub" => "fsub",
        "fmul" => "fmul",
        "fdiv" => "fdiv",
        "fmin" => "fmin",
        "fmax" => "fmax",
        "fneg" => "fneg",
        "fabs" => "fabs",
        "fsqrt" => "fsqrt",
        "ffloor" => "ffloor",
        "fceil" => "fceil",
        "ftrunc" => "ftrunc",
        "ffma" => "ffma",
        _ => "float",
    }
}

fn ieee_min(x: f64, y: f64) -> f64 {
    if x.is_nan() || y.is_nan() {
        f64::NAN
    } else if x == 0.0 && y == 0.0 {
        if x.is_sign_negative() {
            x
        } else {
            y
        }
    } else {
        x.min(y)
    }
}

fn ieee_max(x: f64, y: f64) -> f64 {
    if x.is_nan() || y.is_nan() {
        f64::NAN
    } else if x == 0.0 && y == 0.0 {
        if x.is_sign_positive() {
            x
        } else {
            y
        }
    } else {
        x.max(y)
    }
}

/// Integer arithmetic families: exact reference with trap on overflow and
/// division by zero, wrapping variants reduced modulo the width.
fn int_family(report: &mut Report, native: &mut Native, bits: u8, signed: bool) {
    let ty = int(bits, signed);
    let name = format!("{}{bits}", if signed { "i" } else { "u" });
    let (min, max) = if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    };
    let fits = |v: i128| v >= min && v <= max;
    let edges = int_edges(bits, signed);
    for &x in &edges {
        for &y in &edges {
            let checked: [(&'static str, Option<i128>); 5] = [
                ("add", x.checked_add(y)),
                ("sub", x.checked_sub(y)),
                ("mul", x.checked_mul(y)),
                ("div", if y == 0 { None } else { x.checked_div(y) }),
                ("mod", if y == 0 { None } else { x.checked_rem(y) }),
            ];
            for (op, want) in checked {
                // `div`/`mod` by zero is a trap; overflow is a trap.
                let want = want.filter(|v| fits(*v));
                let got = bin_op(op, &ty, &Value::Int(x), &Value::Int(y));
                record_int(
                    report,
                    native,
                    Op::Bin(op, ty.clone()),
                    name.clone(),
                    IntInput::ints(x, y),
                    want,
                    got.ok(),
                );
            }
            // Wrapping add/sub/mul reduce to the width.
            for (op, raw) in [
                ("addWrap", x.wrapping_add(y)),
                ("subWrap", x.wrapping_sub(y)),
                ("mulWrap", x.wrapping_mul(y)),
            ] {
                let want = wrap(raw, bits, signed);
                let got = bin_op(op, &ty, &Value::Int(x), &Value::Int(y));
                record_int(
                    report,
                    native,
                    Op::Bin(op, ty.clone()),
                    name.clone(),
                    IntInput::ints(x, y),
                    Some(want),
                    got.ok(),
                );
            }
        }
    }
}

fn wrap(raw: i128, bits: u8, signed: bool) -> i128 {
    if bits >= 128 {
        return raw;
    }
    let m = raw & ((1i128 << bits) - 1);
    if signed && (m >> (bits - 1)) & 1 == 1 {
        m - (1i128 << bits)
    } else {
        m
    }
}

/// Inclusive bounds of an integer type.
fn int_bounds(bits: u8, signed: bool) -> (i128, i128) {
    if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    }
}

/// The integer types the cast matrix covers (`(bits, signed)`).
const CAST_INTS: [(u8, bool); 4] = [(8, true), (32, true), (64, true), (64, false)];

/// Float→int and int→float casts over the edge operands (§11.4, §5).
///
/// Reference for float→int (`fptosi.sat`/`fptoui.sat`): NaN becomes 0,
/// otherwise truncate toward zero and saturate at the bounds of the TARGET
/// type. The reference uses exact `f64` truncation and an `i128` clamp, not the
/// VM's code path.
fn cast_family(report: &mut Report, native: &mut Native, bits: u8) {
    let ft = if bits == 32 { F32 } else { F64 };
    for (ib, signed) in CAST_INTS {
        let (lo, hi) = int_bounds(ib, signed);
        let name = format!("f{bits}->{}{ib}", if signed { "i" } else { "u" });
        for &x in &float_edges(bits) {
            let want = if x.is_nan() {
                0
            } else {
                (x.trunc() as i128).clamp(lo, hi)
            };
            let target = int(ib, signed);
            let got = cast_op(&ft, &target, &Value::float(x));
            record_int(
                report,
                native,
                Op::Cast(ft.clone(), target),
                name.clone(),
                IntInput::float(x, bits),
                Some(want),
                got.ok(),
            );
        }
    }
}

/// int→float: the reference is the host's correctly rounded conversion to the
/// target width (`i as f32` / `i as f64`).
fn int_to_float_family(report: &mut Report, native: &mut Native) {
    for (ib, signed) in CAST_INTS {
        let src = if signed { "i" } else { "u" };
        for &i in &int_edges(ib, signed) {
            for fb in [32u8, 64] {
                let fty = if fb == 32 { F32 } else { F64 };
                let want = if fb == 32 { i as f32 as f64 } else { i as f64 };
                let source = int(ib, signed);
                let got = cast_op(&source, &fty, &Value::Int(i)).ok();
                native.record(
                    report.cases.len(),
                    Op::Cast(source, fty),
                    i as u64,
                    0,
                    got.as_ref(),
                );
                let ok = got
                    .as_ref()
                    .and_then(|v| v.as_float())
                    .is_some_and(|g| same_float(g, want));
                report.cases.push(Case {
                    family: "cast",
                    ty: format!("{src}{ib}->f{fb}"),
                    operands: vec![i.to_string()],
                    expected: format!("{want:?}"),
                    actual: got.as_ref().map_or("trap".into(), show_value),
                    ok,
                });
            }
        }
    }
}

/// `fast` mode, per-op error (§11.3): for `fadd fsub fmul fdiv fsqrt` the
/// result must satisfy `|got − exact| ≤ 2u·|exact|`, sampled on the edge
/// operands. Exact values are taken in `f64`, which is itself exact for the
/// product of two `f32`s and carries far less error than the `2u` budget.
/// Results that are subnormal (§11.3: no intermediate underflow) or that
/// overflow the target width (no intermediate overflow) are outside the bound's
/// hypotheses and are not sampled. The overflow limit is `MAX·(1−u)`: values
/// above it may round to infinity.
fn fast_bound_family(report: &mut Report, native: &mut Native, bits: u8) {
    let ty = if bits == 32 { F32 } else { F64 };
    let (u, min_normal, max_finite) = if bits == 32 {
        (2f64.powi(-24), f32::MIN_POSITIVE as f64, f32::MAX as f64)
    } else {
        (2f64.powi(-53), f64::MIN_POSITIVE, f64::MAX)
    };
    let overflow_limit = max_finite * (1.0 - u);
    let edges = float_edges(bits);
    let push = |report: &mut Report,
                native: &mut Native,
                op: Op,
                name: &'static str,
                operands: Vec<f64>,
                exact: f64,
                got: Option<Value>| {
        if !exact.is_finite() || exact.abs() < min_normal || exact.abs() > overflow_limit {
            return;
        }
        let g = got.as_ref().and_then(|v| v.as_float());
        let ok = g.is_some_and(|g| g.is_finite() && (g - exact).abs() <= 2.0 * u * exact.abs());
        let x = operands.first().copied().unwrap_or(0.0);
        let y = operands.get(1).copied().unwrap_or(x);
        native.record(
            report.cases.len(),
            op,
            float_bits(x, bits),
            float_bits(y, bits),
            got.as_ref(),
        );
        report.cases.push(Case {
            family: "fast-bound",
            ty: format!("f{bits}"),
            operands: operands.iter().map(|x| format!("{x:?}")).collect(),
            expected: format!("{name} exact {exact:?} within 2u"),
            actual: got.as_ref().map_or("trap".into(), show_value),
            ok,
        });
    };
    for &x in &edges {
        for &y in &edges {
            let ops: [(&'static str, f64); 4] = [
                ("fadd", x + y),
                ("fsub", x - y),
                ("fmul", x * y),
                ("fdiv", x / y),
            ];
            for (name, exact) in ops {
                let got = bin_op(name, &ty, &Value::float(x), &Value::float(y)).ok();
                push(
                    report,
                    native,
                    Op::Bin(name, ty.clone()),
                    family_name(name),
                    vec![x, y],
                    exact,
                    got,
                );
            }
        }
        if x >= 0.0 {
            let got = un_op("fsqrt", &ty, &Value::float(x)).ok();
            push(
                report,
                native,
                Op::Un("fsqrt", ty.clone()),
                "fsqrt",
                vec![x],
                x.sqrt(),
                got,
            );
        }
    }
}

/// Run the matrix. `op_matrix` must be `all` (§15.2 accepts only that value).
pub fn run(op_matrix: &str, mode: FpMode) -> Result<Report, String> {
    if op_matrix != "all" {
        return Err(format!("--op-matrix accepts only `all`, got `{op_matrix}`"));
    }
    run_with_toolchain(op_matrix, mode, &Toolchain::detect())
}

fn run_with_toolchain(
    op_matrix: &str,
    mode: FpMode,
    toolchain: &Toolchain,
) -> Result<Report, String> {
    if op_matrix != "all" {
        return Err(format!("--op-matrix accepts only `all`, got `{op_matrix}`"));
    }
    let mut report = Report {
        mode: mode.name(),
        ..Report::default()
    };
    let mut native = Native::default();
    float_family(&mut report, &mut native, 64);
    float_family(&mut report, &mut native, 32);
    int_family(&mut report, &mut native, 8, true);
    int_family(&mut report, &mut native, 8, false);
    int_family(&mut report, &mut native, 32, true);
    int_family(&mut report, &mut native, 64, true);
    int_family(&mut report, &mut native, 64, false);
    cast_family(&mut report, &mut native, 64);
    cast_family(&mut report, &mut native, 32);
    int_to_float_family(&mut report, &mut native);
    if mode == FpMode::Fast {
        fast_bound_family(&mut report, &mut native, 64);
        fast_bound_family(&mut report, &mut native, 32);
        // Reductions carry the γ_n bound (§11.3); the matrix has no reduce
        // family, so that part is not sampled and `fast` stays red.
        report.gamma_skipped = Some("fast-mode reduction γ-bound sampling not run".into());
    }
    if !toolchain.can_build_native() {
        report.native_skipped = Some("no clang on PATH: LLVM side of VM ≡ LLVM not run".into());
    } else {
        match native.execute(toolchain, mode) {
            Ok(results) => report.native_checked = native.compare(&mut report.cases, &results),
            Err(error) => report.cases.push(Case {
                family: "llvm",
                ty: "native".into(),
                operands: Vec::new(),
                expected: "LLVM execution".into(),
                actual: error,
                ok: false,
            }),
        }
    }
    Ok(report)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn strict_matrix_agrees_with_the_reference() {
        let r = run("all", FpMode::Strict).expect("matrix runs");
        let bad: Vec<_> = r.cases.iter().filter(|c| !c.ok).take(12).collect();
        for c in &bad {
            eprintln!(
                "MISMATCH {} {} {:?}: expected {} actual {}",
                c.family, c.ty, c.operands, c.expected, c.actual
            );
        }
        assert_eq!(r.failed(), 0, "{} cases disagree", r.failed());
        assert!(r.passed() > 1000, "matrix too small: {}", r.passed());
    }

    #[test]
    fn fma_uses_its_addend_and_unary_rounding_ops_are_unary() {
        let got = tern_op(
            "ffma",
            &F64,
            &Value::float(2.0),
            &Value::float(3.0),
            &Value::float(4.0),
        )
        .expect("fma")
        .as_float();
        assert_eq!(got, Some(10.0));
        let got = un_op("ffloor", &F64, &Value::float(2.75))
            .expect("floor")
            .as_float();
        assert_eq!(got, Some(2.0));
    }

    #[test]
    fn float_to_int_saturates_at_the_target_width() {
        let f64t = F64;
        let i32t = int(32, true);
        let u64t = int(64, false);
        let got = |ft: &LirTy, to: &LirTy, x: f64| {
            cast_op(ft, to, &Value::float(x))
                .ok()
                .and_then(|v| v.as_int())
        };
        // Above i32::MAX the result is i32::MAX, not a wrapped value.
        assert_eq!(got(&f64t, &i32t, 3.0e9), Some(i32::MAX as i128));
        assert_eq!(got(&f64t, &i32t, -3.0e9), Some(i32::MIN as i128));
        // Unsigned targets saturate at 0 below zero.
        assert_eq!(got(&f64t, &u64t, -1.0), Some(0));
        assert_eq!(got(&f64t, &u64t, 1.0e30), Some(u64::MAX as i128));
        // NaN is 0 for every target.
        assert_eq!(got(&f64t, &i32t, f64::NAN), Some(0));
    }

    #[test]
    fn int_to_f32_rounds_to_single_precision() {
        let i64t = int(64, true);
        let f32t = F32;
        // 2^24 + 1 is not representable in f32; it rounds to 2^24.
        let v = cast_op(&i64t, &f32t, &Value::Int(16_777_217))
            .ok()
            .and_then(|v| v.as_float());
        assert_eq!(v, Some(16_777_216.0));
    }

    #[test]
    fn unknown_matrix_is_rejected() {
        assert!(run("some", FpMode::Strict).is_err());
    }

    #[test]
    fn fast_mode_is_never_green() {
        let r = run("all", FpMode::Fast).expect("runs");
        assert!(
            !r.green(),
            "fast mode must stay red until γ bounds are sampled"
        );
    }

    #[test]
    fn strict_is_red_without_a_native_side() {
        let toolchain = Toolchain {
            clang: None,
            opt: None,
            llc: None,
            triple: None,
        };
        let r = run_with_toolchain("all", FpMode::Strict, &toolchain).expect("runs");
        assert!(r.native_skipped.is_some());
        assert_eq!(r.native_checked, 0);
        assert!(!r.green());
    }

    #[test]
    fn strict_is_green_only_after_every_case_is_compared_with_llvm() {
        let toolchain = Toolchain::detect();
        let r = run_with_toolchain("all", FpMode::Strict, &toolchain).expect("runs");
        if toolchain.can_build_native() {
            assert_eq!(
                r.failed(),
                0,
                "{:?}",
                r.cases
                    .iter()
                    .filter(|c| !c.ok)
                    .take(12)
                    .collect::<Vec<_>>()
            );
            assert_eq!(r.native_checked, r.cases.len());
            assert!(r.native_skipped.is_none());
            assert!(r.green());
        } else {
            assert!(r.native_skipped.is_some());
            assert!(!r.green());
        }
    }
}
