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

use crate::machine::{bin_op, cast_op, reduce_trace, tern_op, un_op, Trap};
use crate::value::Value;
use lattice_ast::core::{FloatTy, ReduceOrder};
use lattice_lir::lir::LirTy;
use lattice_llvm::toolchain::Toolchain;

mod native;
use native::{float_bits, Aarch64Compile, Native, Op};

/// The two §15.2 FP modes. `Strict` is the CONFORMANCE gate; `Fast` additionally
/// samples the per-operation and reduction γ bounds from §11.3.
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
    /// `fast` mode: reduction γ-bound sampling could not be represented. An
    /// empty sample set is never treated as a successful check.
    pub gamma_skipped: Option<String>,
    /// The matrix IR compiled for `aarch64-linux-gnu` (compile evidence only;
    /// AArch64 execution is not claimed — no AArch64 host or emulator, D-11).
    pub aarch64_compiled: bool,
    /// The AArch64 compile leg was not run (no clang, or no AArch64 backend).
    pub aarch64_skipped: Option<String>,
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
            && self.aarch64_skipped.is_none()
    }
}

// The f64/f32 LirTy aliases used by the unit tests below; the op-matrix
// itself works off FLOAT_KINDS (D-13).
#[cfg(test)]
const F64: LirTy = LirTy::float(FloatTy::F64);
#[cfg(test)]
const F32: LirTy = LirTy::float(FloatTy::F32);

/// Every floating-point format, widest first. The two 16-bit formats are
/// separate citizens (D-13): they share a width and nothing else.
const FLOAT_KINDS: [FloatTy; 4] = [FloatTy::F64, FloatTy::F32, FloatTy::F16, FloatTy::BF16];

fn int(bits: u8, signed: bool) -> LirTy {
    LirTy::Int { bits, signed }
}

/// Edge operands for a float format (§11.4). Each format's own extremes:
/// binary16 tops out at 65504 with a 2^-24 subnormal step, bfloat16 keeps
/// the f32 exponent range (D-13).
fn float_edges(kind: FloatTy) -> Vec<f64> {
    let (min_subnormal, min_normal, max_finite) = match kind {
        FloatTy::F16 => (FloatTy::F16.from_bits(1), 2f64.powi(-14), 65504.0),
        FloatTy::BF16 => (
            FloatTy::BF16.from_bits(1),
            2f64.powi(-126),
            FloatTy::BF16.from_bits(0x7f7f),
        ),
        FloatTy::F32 => (
            f32::from_bits(1) as f64,
            f32::MIN_POSITIVE as f64,
            f32::MAX as f64,
        ),
        FloatTy::F64 => (f64::from_bits(1), f64::MIN_POSITIVE, f64::MAX),
    };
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
        // A subnormal in the target format.
        min_subnormal,
        min_normal,
        max_finite,
        -max_finite,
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

/// Bit-level equality for floats, with every NaN treated as one value: the VM
/// canonicalises NaN (§11.3), so payload differences are not a failure.
fn same_float(a: f64, b: f64) -> bool {
    if a.is_nan() || b.is_nan() {
        return a.is_nan() && b.is_nan();
    }
    a.to_bits() == b.to_bits()
}

/// An exact binary rational used only by the gamma reference. `num * 2^exp`
/// avoids asking an f64 to represent the exact sum/product of its own inputs.
/// The sampled operands are deliberately small enough for checked i128
/// arithmetic; unsupported samples are rejected rather than approximated.
#[derive(Clone, Copy, Debug)]
struct BinaryRational {
    num: i128,
    exp: i32,
}

impl BinaryRational {
    fn zero() -> Self {
        Self { num: 0, exp: 0 }
    }

    fn from_int(value: i128) -> Self {
        let mut out = Self { num: value, exp: 0 };
        out.normalize();
        out
    }

    fn from_f64(value: f64) -> Option<Self> {
        if !value.is_finite() {
            return None;
        }
        let bits = value.to_bits();
        let negative = bits >> 63 != 0;
        let exponent = ((bits >> 52) & 0x7ff) as i32;
        let fraction = bits & 0x000f_ffff_ffff_ffff;
        let (mantissa, exp) = if exponent == 0 {
            (fraction, -1074)
        } else {
            (fraction | (1u64 << 52), exponent - 1023 - 52)
        };
        if mantissa == 0 {
            return Some(Self::zero());
        }
        let mut out = Self {
            num: (mantissa as i128) * if negative { -1 } else { 1 },
            exp,
        };
        out.normalize();
        Some(out)
    }

    fn normalize(&mut self) {
        while self.num != 0 && self.num % 2 == 0 {
            self.num /= 2;
            self.exp += 1;
        }
        if self.num == 0 {
            self.exp = 0;
        }
    }

    fn add(self, other: Self) -> Option<Self> {
        if self.num == 0 {
            return Some(other);
        }
        if other.num == 0 {
            return Some(self);
        }
        let exp = self.exp.min(other.exp);
        let a_shift = self.exp - exp;
        let b_shift = other.exp - exp;
        // Keeping the shifts bounded makes the reference conservative: an
        // unsupported sample is not silently rounded into a passing case.
        if a_shift > 120 || b_shift > 120 {
            return None;
        }
        let a = self.num.checked_mul(1i128.checked_shl(a_shift as u32)?)?;
        let b = other.num.checked_mul(1i128.checked_shl(b_shift as u32)?)?;
        let mut out = Self {
            num: a.checked_add(b)?,
            exp,
        };
        out.normalize();
        Some(out)
    }

    fn sub(self, other: Self) -> Option<Self> {
        self.add(Self {
            num: other.num.checked_neg()?,
            exp: other.exp,
        })
    }

    fn mul(self, other: Self) -> Option<Self> {
        let mut out = Self {
            num: self.num.checked_mul(other.num)?,
            exp: self.exp.checked_add(other.exp)?,
        };
        out.normalize();
        Some(out)
    }

    fn abs(self) -> Option<Self> {
        Some(Self {
            num: self.num.checked_abs()?,
            exp: self.exp,
        })
    }

    fn to_f64(self) -> f64 {
        self.num as f64 * 2f64.powi(self.exp)
    }

    /// Compare absolute values without rounding either operand to f64.
    ///
    /// First compare the exact binary orders of magnitude. Only when they are
    /// equal can alignment overflow; in that case the required shifted
    /// significands have at most 127 bits and checked i128 arithmetic suffices.
    fn cmp_abs(self, other: Self) -> Option<std::cmp::Ordering> {
        let a = self.abs()?;
        let b = other.abs()?;
        if a.num == 0 || b.num == 0 {
            return Some(a.num.cmp(&b.num));
        }
        let a_bits = (i128::BITS - a.num.leading_zeros()) as i64;
        let b_bits = (i128::BITS - b.num.leading_zeros()) as i64;
        let a_order = a.exp as i64 + a_bits - 1;
        let b_order = b.exp as i64 + b_bits - 1;
        match a_order.cmp(&b_order) {
            std::cmp::Ordering::Less => return Some(std::cmp::Ordering::Less),
            std::cmp::Ordering::Greater => return Some(std::cmp::Ordering::Greater),
            std::cmp::Ordering::Equal => {}
        }
        let exp = a.exp.min(b.exp);
        let a_shift = a.exp - exp;
        let b_shift = b.exp - exp;
        let a_num = a.num.checked_mul(1i128.checked_shl(a_shift as u32)?)?;
        let b_num = b.num.checked_mul(1i128.checked_shl(b_shift as u32)?)?;
        Some(a_num.cmp(&b_num))
    }
}

/// Check §11.3's reduction bound
/// `|actual-exact| <= γ_ops · Σ|y_i|`, with
/// `γ_ops = ops·u / (1 - ops·u)` and IEEE unit roundoff `u = 2^-p`.
/// Cross-multiplication gives the exact rational comparison
/// `|actual-exact|·(2^p-ops) <= ops·Σ|y_i|`. In particular, the right-hand
/// side is the sum of absolute *inputs*, not the exact reduction result.
fn gamma_within(
    actual: BinaryRational,
    exact: BinaryRational,
    abs_sum: BinaryRational,
    ops: usize,
    p: u8,
) -> bool {
    let Some(error) = actual.sub(exact) else {
        return false;
    };
    let denominator = (1i128 << p) - ops as i128;
    if denominator <= 0 || ops == 0 {
        return false;
    }
    let Some(error_abs) = error.abs() else {
        return false;
    };
    let Some(lhs) = error_abs.mul(BinaryRational::from_int(denominator)) else {
        return false;
    };
    let Some(abs_sum_abs) = abs_sum.abs() else {
        return false;
    };
    let Some(rhs) = abs_sum_abs.mul(BinaryRational::from_int(ops as i128)) else {
        return false;
    };
    lhs.cmp_abs(rhs)
        .map(|ordering| ordering != std::cmp::Ordering::Greater)
        .unwrap_or(false)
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
    kind: FloatTy,
    operands: Vec<f64>,
    expected: f64,
    actual: Option<Value>,
) {
    let family = match &op {
        Op::Bin(name, _) | Op::Tern(name, _) | Op::Un(name, _) => family_name(name),
        _ => "float",
    };
    let ty = kind.name().to_string();
    let shown: Vec<String> = operands.iter().map(|x| format!("{x:?}")).collect();
    let x = operands.first().copied().unwrap_or(0.0);
    let y = operands.get(1).copied().unwrap_or(x);
    if let Some(z) = operands.get(2).copied() {
        native.record3(
            report.cases.len(),
            op,
            float_bits(x, kind),
            float_bits(y, kind),
            float_bits(z, kind),
            actual.as_ref(),
        );
    } else {
        native.record(
            report.cases.len(),
            op,
            float_bits(x, kind),
            float_bits(y, kind),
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

    fn float(x: f64, kind: FloatTy) -> Self {
        Self {
            shown: vec![format!("{x:?}")],
            raw: (float_bits(x, kind), 0),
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
fn float_family(report: &mut Report, native: &mut Native, kind: FloatTy) {
    let ty = LirTy::float(kind);
    let edges = float_edges(kind);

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
                let want = kind.round(want);
                let got = bin_op(name, &ty, &Value::float(x), &Value::float(y));
                record_float(
                    report,
                    native,
                    Op::Bin(name, ty.clone()),
                    kind,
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
                    float_bits(x, kind),
                    float_bits(y, kind),
                    got.as_ref(),
                );
                let actual = got.and_then(|v| match v {
                    Value::Bool(b) => Some(b),
                    _ => None,
                });
                report.cases.push(Case {
                    family: "fcmp",
                    ty: kind.name().to_string(),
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
            let want = kind.round(want);
            let got = un_op(name, &ty, &Value::float(x));
            record_float(
                report,
                native,
                Op::Un(name, ty.clone()),
                kind,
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
                let want = match kind {
                    FloatTy::F32 => (x as f32).mul_add(y as f32, z as f32) as f64,
                    FloatTy::F64 => x.mul_add(y, z),
                    // Widened exactly to f32, fused there, rounded once to
                    // the 16-bit format: at 24 intermediate bits that double
                    // rounding is innocuous (2p + 2 <= 24, Roux 2014).
                    other => other.round((x as f32).mul_add(y as f32, z as f32) as f64),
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
                    kind,
                    vec![x, y, z],
                    kind.round(want),
                    got.ok(),
                );
            }
        }
    }

    for &x in &edges {
        let unary = [("fneg", -x), ("fabs", x.abs()), ("fsqrt", x.sqrt())];
        for (name, want) in unary {
            let want = kind.round(want);
            let got = un_op(name, &ty, &Value::float(x));
            record_float(
                report,
                native,
                Op::Un(name, ty.clone()),
                kind,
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
            // Certified sites (P3): a discharged certificate excluded the
            // overflow, so the machine runs the plain operation and no trap path
            // exists for the opcode. The row therefore feeds only pairs the
            // receipt allows — an operand pair that overflows is not a program
            // this instruction can come from — and both executors must answer
            // with the exact value there.
            for (op, exact) in [
                ("addNocheck", x.checked_add(y)),
                ("subNocheck", x.checked_sub(y)),
                ("mulNocheck", x.checked_mul(y)),
            ] {
                let Some(want) = exact.filter(|v| fits(*v)) else {
                    continue;
                };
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
            // Bitwise logic and the select family (min/max/mid): single
            // instructions in both executors that the matrix never
            // enumerated — a gap in coverage, not a proof (D-11 audit,
            // 2026-12-30). References are the mathematical operations
            // on the typed values; `mid` is the floor midpoint, which
            // is what `(a & b) + ((a ^ b) >> 1)` computes.
            for (op, want) in [
                ("bit:And", wrap(x & y, bits, signed)),
                ("bit:Or", wrap(x | y, bits, signed)),
                ("bit:Xor", wrap(x ^ y, bits, signed)),
                ("min", x.min(y)),
                ("max", x.max(y)),
                ("mid", (x + y) >> 1),
            ] {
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

/// Integer comparisons over the boundary operands (D-71).
///
/// The arithmetic family enumerates operations on edge *values*; nothing looked at
/// comparison at all, which is why a signed predicate on an unsigned operand could
/// keep 13266 arithmetic cases green. The reference here is the ordering of the
/// mathematical integers the operands denote: for an unsigned type every operand is
/// non-negative, so `i128` ordering *is* the unsigned ordering, and for a signed
/// type it is the signed one.
fn int_cmp_family(report: &mut Report, native: &mut Native, bits: u8, signed: bool) {
    let ty = int(bits, signed);
    let name = format!("{}{bits}", if signed { "i" } else { "u" });
    let edges = int_edges(bits, signed);
    for &x in &edges {
        for &y in &edges {
            for (pred, want) in [
                ("Eq", x == y),
                ("Ne", x != y),
                ("Lt", x < y),
                ("Le", x <= y),
                ("Gt", x > y),
                ("Ge", x >= y),
            ] {
                let op = format!("cmp:{pred}");
                let got = bin_op(&op, &ty, &Value::Int(x), &Value::Int(y)).ok();
                native.record(
                    report.cases.len(),
                    Op::IntCmp(pred, ty.clone()),
                    x as u64,
                    y as u64,
                    got.as_ref(),
                );
                let actual = got.and_then(|v| match v {
                    Value::Bool(b) => Some(b),
                    _ => None,
                });
                report.cases.push(Case {
                    family: "cmp",
                    ty: name.clone(),
                    operands: vec![x.to_string(), y.to_string()],
                    expected: want.to_string(),
                    actual: actual.map_or("trap".into(), |b| b.to_string()),
                    ok: actual == Some(want),
                });
            }
        }
    }
}

/// Shifts over the boundary operands (D-71).
///
/// A right shift is the second place where signedness hides: `lshr` and `ashr`
/// agree below `2^(w-1)` and disagree everywhere above it, and an unsigned `>>`
/// lowered as `ashr` answers `-1` for `u64::MAX >> 1` instead of `2^63-1`. The
/// shift amounts stay below the width, where both backends define the result.
/// Integer negation over the edge operands.
///
/// `negTrap` is the checked form: the reference is the mathematical
/// negation kept iff it fits the type (`MIN` for a signed type, only 0
/// for an unsigned one). Plain `neg` is not rowed: the pipeline's
/// fail-closed sweep marks every uncertified `Neg` as a trap, so plain
/// `neg` never reaches LIR — and at `MIN` the executors would disagree
/// on it if it did (VM traps, emitter wraps). `negNocheck` is fed only
/// values the certificate allows, mirroring the arithmetic rows.
fn int_neg_family(report: &mut Report, native: &mut Native, bits: u8, signed: bool) {
    let ty = int(bits, signed);
    let name = format!("{}{bits}", if signed { "i" } else { "u" });
    let (lo, hi) = int_bounds(bits, signed);
    for &x in &int_edges(bits, signed) {
        let negated = -x;
        let fits = (lo..=hi).contains(&negated);
        let input = IntInput {
            shown: vec![x.to_string()],
            raw: (x as u64, 0),
        };
        let got = un_op("negTrap", &ty, &Value::Int(x));
        record_int(
            report,
            native,
            Op::Un("negTrap", ty.clone()),
            name.clone(),
            IntInput {
                shown: input.shown.clone(),
                raw: input.raw,
            },
            fits.then_some(negated),
            got.ok(),
        );
        if fits {
            let got = un_op("negNocheck", &ty, &Value::Int(x));
            record_int(
                report,
                native,
                Op::Un("negNocheck", ty.clone()),
                name.clone(),
                input,
                Some(negated),
                got.ok(),
            );
        }
    }
}

fn int_shift_family(report: &mut Report, native: &mut Native, bits: u8, signed: bool) {
    let ty = int(bits, signed);
    let name = format!("{}{bits}", if signed { "i" } else { "u" });
    let edges = int_edges(bits, signed);
    for &x in &edges {
        for amount in [0i128, 1, (bits - 1) as i128] {
            // A left shift discards the bits it pushes past the width: that is
            // what `shl` computes, what the VM computes, and the only obligation a
            // shift carries is the amount (DEVIATIONS D-75). The exact result is
            // therefore compared wrapped, not expected to trap.
            let shifted = wrap(x << amount, bits, signed);
            for (op, want) in [
                ("bit:Shl", Some(shifted)),
                // An arithmetic shift of a negative value is floor division by
                // `2^k`, which is exactly what `i128 >>` does here.
                ("bit:Shr", Some(wrap(x >> amount, bits, signed))),
            ] {
                let got = bin_op(op, &ty, &Value::Int(x), &Value::Int(amount)).ok();
                record_int(
                    report,
                    native,
                    Op::Bin(op, ty.clone()),
                    name.clone(),
                    IntInput::ints(x, amount),
                    want,
                    got,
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
fn cast_family(report: &mut Report, native: &mut Native, kind: FloatTy) {
    let ft = LirTy::float(kind);
    for (ib, signed) in CAST_INTS {
        let (lo, hi) = int_bounds(ib, signed);
        let name = format!("{}->{}{ib}", kind.name(), if signed { "i" } else { "u" });
        for &x in &float_edges(kind) {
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
                IntInput::float(x, kind),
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
            for kind in FLOAT_KINDS {
                let fty = LirTy::float(kind);
                let want = match kind {
                    FloatTy::F32 => i as f32 as f64,
                    FloatTy::F64 => i as f64,
                    // Rounded once from the integer (D-13), not via f64.
                    other => other.from_int(i),
                };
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
                    ty: format!("{src}{ib}->{}", kind.name()),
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
/// float→float casts over the edge operands (§11.4 casts).
///
/// The reference rounds once from `f64` — for `f32` targets by the
/// host's own correctly-rounded conversion, for the 16-bit formats by
/// `FloatTy::round`. The VM spells its cast the same way; the rows
/// exist to pin the *native* lowering, where a double rounding
/// through an intermediate format (or an `f32` detour that is exact
/// for one pair and lossy for another) would diverge.
fn float_cast_family(report: &mut Report, native: &mut Native) {
    for src in FLOAT_KINDS {
        for dst in FLOAT_KINDS {
            if src == dst {
                continue;
            }
            let from = LirTy::float(src);
            let to = LirTy::float(dst);
            for &x in &float_edges(src) {
                let want = match dst {
                    FloatTy::F32 => x as f32 as f64,
                    FloatTy::F64 => x,
                    other => other.round(x),
                };
                let got = cast_op(&from, &to, &Value::float(x));
                record_float(
                    report,
                    native,
                    Op::Cast(from.clone(), to.clone()),
                    src,
                    vec![x],
                    want,
                    got.ok(),
                );
            }
        }
    }
}

/// int→int casts over the edge operands.
///
/// The reference is the mathematical operand truncated to the target
/// width — a cast truncates (`wrap`), it never checks, which is what
/// distinguishes it from an arithmetic overflow. Source-level
/// narrowing casts are contractual (D-58 audit), but at LIR level the
/// instruction is total, and §11.4 casts cover it.
fn int_cast_family(report: &mut Report, native: &mut Native) {
    for (sb, ss) in CAST_INTS {
        for (db, ds) in CAST_INTS {
            if (sb, ss) == (db, ds) {
                continue;
            }
            let from = int(sb, ss);
            let to = int(db, ds);
            let name = format!(
                "{}{sb}->{}{db}",
                if ss { "i" } else { "u" },
                if ds { "i" } else { "u" }
            );
            for &x in &int_edges(sb, ss) {
                let got = cast_op(&from, &to, &Value::Int(x));
                record_int(
                    report,
                    native,
                    Op::Cast(from.clone(), to.clone()),
                    name.clone(),
                    IntInput {
                        shown: vec![x.to_string()],
                        raw: (x as u64, 0),
                    },
                    Some(wrap(x, db, ds)),
                    got.ok(),
                );
            }
        }
    }
}

fn fast_bound_family(report: &mut Report, native: &mut Native, kind: FloatTy) {
    let ty = LirTy::float(kind);
    let (u, min_normal, max_finite) = match kind {
        FloatTy::F16 => (2f64.powi(-11), 2f64.powi(-14), 65504.0),
        FloatTy::BF16 => (
            2f64.powi(-8),
            2f64.powi(-126),
            FloatTy::BF16.from_bits(0x7f7f),
        ),
        FloatTy::F32 => (2f64.powi(-24), f32::MIN_POSITIVE as f64, f32::MAX as f64),
        FloatTy::F64 => (2f64.powi(-53), f64::MIN_POSITIVE, f64::MAX),
    };
    let overflow_limit = max_finite * (1.0 - u);
    let edges = float_edges(kind);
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
            float_bits(x, kind),
            float_bits(y, kind),
            got.as_ref(),
        );
        report.cases.push(Case {
            family: "fast-bound",
            ty: kind.name().to_string(),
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

fn exact_reduction(values: &[f64], op: &str) -> Option<(BinaryRational, BinaryRational)> {
    let mut exact = BinaryRational::from_int(if op == "fadd" { 0 } else { 1 });
    let mut abs_sum = BinaryRational::zero();
    for value in values {
        let value = BinaryRational::from_f64(*value)?;
        exact = if op == "fadd" {
            exact.add(value)?
        } else {
            exact.mul(value)?
        };
        abs_sum = abs_sum.add(value.abs()?)?;
    }
    Some((exact, abs_sum))
}

/// Small, exactly representable inputs for the reduction samples. The first
/// sum family exercises ordinary rounding; the second has cancellation, which
/// distinguishes Σ|y_i| from the exact sum. Product inputs use a 31-bit
/// significand for f64 (and 24 bits for f32), so four exact products still fit
/// the checked i128 reference while rounding in the operation width.
fn gamma_samples(kind: FloatTy, op: &str, len: usize, variant: usize) -> Vec<f64> {
    // True precision of the format, and the sample significand width: f64
    // samples stay at 31 bits so four exact products fit the i128 reference;
    // the narrower formats keep their own whole significand.
    let p: i32 = match kind {
        FloatTy::F16 => 11,
        FloatTy::BF16 => 8,
        FloatTy::F32 => 24,
        FloatTy::F64 => 53,
    };
    let sp: i32 = match kind {
        FloatTy::F64 => 31,
        _ => p,
    };
    let eps = if op == "fmul" {
        2f64.powi(-(sp - 1))
    } else {
        2f64.powi(-p)
    };
    let raw: Vec<f64> = match (op, variant) {
        // At four inputs, these make the left fold and the balanced tree
        // round differently. Keeping the first three cases ordinary also
        // exercises the shorter plans without changing their sample count.
        ("fadd", 0) if len == 4 => {
            let large = 2f64.powi(p);
            vec![large, 1.0, -large, -1.0]
        }
        ("fadd", 0) => vec![0.1, 0.2, 0.3, 0.4][..len].to_vec(),
        ("fadd", _) => {
            let half_ulp = 2f64.powi(-p);
            vec![1.0, half_ulp, -1.0, half_ulp][..len].to_vec()
        }
        // These dyadic inputs have at most 24 (f32) or 31 (f64) significand
        // bits. Their fourfold exact product still fits the i128 reference,
        // while the two evaluation orders produce different rounded results.
        ("fmul", _) if len == 4 => {
            // Hand-tuned per format: the products must round differently in
            // the two orders (the unit test below pins that), which is a
            // property of the exact constants, not of a formula. The 16-bit
            // constants were found the same way the f32/f64 ones were —
            // searched, then pinned.
            match kind {
                FloatTy::F64 => vec![
                    1.0 + 2f64.powi(-30),
                    1.0 + 2f64.powi(-30),
                    1.0 + 2f64.powi(-30),
                    1.0 + 63.0 * 2f64.powi(-30),
                ],
                FloatTy::F32 => vec![
                    1.0 + 2f64.powi(-23),
                    1.0 + 2f64.powi(-23),
                    1.0 + 3.0 * 2f64.powi(-23),
                    1.0 + 1_048_575.0 * 2f64.powi(-23),
                ],
                FloatTy::F16 => vec![
                    1.0 + 2f64.powi(-10),
                    1.0 + 2f64.powi(-10),
                    1.0 + 2f64.powi(-10),
                    1.0 + 171.0 * 2f64.powi(-10),
                ],
                FloatTy::BF16 => vec![
                    1.0 + 2f64.powi(-7),
                    1.0 + 2f64.powi(-7),
                    1.0 + 2f64.powi(-7),
                    1.0 + 22.0 * 2f64.powi(-7),
                ],
            }
        }
        ("fmul", _) => {
            let plus = 1.0 + eps;
            let minus = 1.0 - eps;
            vec![plus, minus, plus, minus][..len].to_vec()
        }
        _ => return Vec::new(),
    };
    raw.into_iter().map(|x| kind.round(x)).collect()
}

/// Every intermediate result of the selected order, in evaluation order.
/// Keeping the trace lets the gamma check enforce §11.3's no-overflow and
/// no-subnormal hypotheses instead of checking only the final value.
fn reduction_intermediates(
    op: &str,
    ty: &LirTy,
    values: &[Value],
    order: ReduceOrder,
) -> Result<Vec<Value>, Trap> {
    reduce_trace(op, ty, values, order)
}

/// Sample both reduction orders against an exact reference and against LLVM.
/// `Op::Reduce` is the shared structured LIR operation used by VM and LLVM.
/// This is scalar reduction conformance, not a claim that source-level tensor
/// reduction has already been lowered.
fn gamma_reduction_family(
    report: &mut Report,
    native: &mut Native,
    kind: FloatTy,
    op: &'static str,
    order: ReduceOrder,
) {
    let ty = LirTy::float(kind);
    let (p, min_normal) = match kind {
        FloatTy::F16 => (11, 2f64.powi(-14)),
        FloatTy::BF16 => (8, 2f64.powi(-126)),
        FloatTy::F32 => (24, f32::MIN_POSITIVE as f64),
        FloatTy::F64 => (53, f64::MIN_POSITIVE),
    };
    let order_name = match order {
        ReduceOrder::Seq => "seq",
        ReduceOrder::Tree => "tree",
    };
    let variants = if op == "fadd" { 2 } else { 1 };
    for variant in 0..variants {
        for len in 2..=4usize {
            let values = gamma_samples(kind, op, len, variant);
            let input_values: Vec<Value> = values.iter().map(|x| Value::float(*x)).collect();
            let trace = reduction_intermediates(op, &ty, &input_values, order).ok();
            let actual = trace
                .as_ref()
                .and_then(|trace| trace.last().or_else(|| input_values.first()))
                .cloned();
            let exact = exact_reduction(&values, op);
            let actual_rational = actual
                .as_ref()
                .and_then(|v| v.as_float())
                .and_then(BinaryRational::from_f64);
            let safe = trace.as_ref().is_some_and(|trace| {
                input_values.iter().chain(trace.iter()).all(|value| {
                    value
                        .as_float()
                        .is_some_and(|x| x.is_finite() && (x == 0.0 || x.abs() >= min_normal))
                })
            });
            let (exact, abs_sum) = match exact {
                Some(value) => value,
                None => {
                    report.gamma_skipped =
                        Some("a reduction sample exceeded the exact reference domain".into());
                    continue;
                }
            };
            if !safe || actual_rational.is_none() {
                report.gamma_skipped = Some(
                    "a reduction sample violated the §11.3 no-overflow/underflow hypotheses".into(),
                );
                continue;
            }
            let actual_rational = actual_rational.expect("checked above");
            let ok = gamma_within(actual_rational, exact, abs_sum, len - 1, p);
            let mut raw = [0u64; 4];
            for (i, value) in values.iter().enumerate() {
                raw[i] = float_bits(*value, kind);
            }
            native.record4(
                report.cases.len(),
                Op::Reduce {
                    op,
                    ty: ty.clone(),
                    count: len,
                    order,
                },
                raw,
                actual.as_ref(),
            );
            report.cases.push(Case {
                family: "gamma-reduction",
                ty: kind.name().to_string(),
                operands: values.iter().map(|x| format!("{x:?}")).collect(),
                expected: format!(
                    "{order_name} {op} exact {:?} within γ_{}·Σ|y_i|",
                    exact.to_f64(),
                    len - 1
                ),
                actual: actual.as_ref().map_or("trap".into(), show_value),
                ok,
            });
        }
    }
}

/// Independent host-IEEE evaluation used by the strict reduction family. The
/// VM's `bin_op` is deliberately not used here: this reference performs each
/// operation at the declared width and then applies the requested order.
fn reference_reduce<T: Copy>(
    values: &[T],
    order: ReduceOrder,
    op: impl Fn(T, T) -> T + Copy,
) -> Option<T> {
    let first = *values.first()?;
    match order {
        ReduceOrder::Seq => {
            let mut acc = first;
            for value in &values[1..] {
                acc = op(acc, *value);
            }
            Some(acc)
        }
        ReduceOrder::Tree => {
            let mut current = values.to_vec();
            while current.len() > 1 {
                let mut next = Vec::with_capacity(current.len().div_ceil(2));
                for pair in current.chunks(2) {
                    if pair.len() == 2 {
                        next.push(op(pair[0], pair[1]));
                    } else {
                        next.push(pair[0]);
                    }
                }
                current = next;
            }
            current.first().copied()
        }
    }
}

fn strict_reference(values: &[f64], op: &str, kind: FloatTy, order: ReduceOrder) -> Option<f64> {
    match kind {
        FloatTy::F32 => {
            let values: Vec<f32> = values.iter().map(|x| *x as f32).collect();
            reference_reduce(&values, order, |a, b| match op {
                "fadd" => a + b,
                "fmul" => a * b,
                _ => f32::NAN,
            })
            .map(|x| x as f64)
        }
        FloatTy::F64 => reference_reduce(values, order, |a, b| match op {
            "fadd" => a + b,
            "fmul" => a * b,
            _ => f64::NAN,
        }),
        // The 16-bit formats ride the f64 carrier: operands are exact there
        // and each step rounds once to the format, as the VM does.
        other => reference_reduce(values, order, |a, b| {
            other.round(match op {
                "fadd" => a + b,
                "fmul" => a * b,
                _ => f64::NAN,
            })
        }),
    }
}

/// Strict reduction cases use the ordered IEEE result, not a gamma interval.
/// The native request is the same structured scalar operation as in fast mode;
/// VM and LLVM both lower it through `reduction_plan`.
fn strict_reduction_family(report: &mut Report, native: &mut Native) {
    for kind in FLOAT_KINDS {
        let ty = LirTy::float(kind);
        for op in ["fadd", "fmul"] {
            for order in [ReduceOrder::Seq, ReduceOrder::Tree] {
                let order_name = match order {
                    ReduceOrder::Seq => "seq",
                    ReduceOrder::Tree => "tree",
                };
                let variants = if op == "fadd" { 2 } else { 1 };
                for variant in 0..variants {
                    for len in 2..=4usize {
                        let values = gamma_samples(kind, op, len, variant);
                        let input_values: Vec<Value> =
                            values.iter().map(|x| Value::float(*x)).collect();
                        let actual = reduction_intermediates(op, &ty, &input_values, order)
                            .ok()
                            .and_then(|trace| trace.last().cloned());
                        let expected = strict_reference(&values, op, kind, order);
                        let ok = match (actual.as_ref().and_then(|v| v.as_float()), expected) {
                            (Some(actual), Some(expected)) => same_float(actual, expected),
                            _ => false,
                        };
                        let mut raw = [0u64; 4];
                        for (i, value) in values.iter().enumerate() {
                            raw[i] = float_bits(*value, kind);
                        }
                        native.record4(
                            report.cases.len(),
                            Op::Reduce {
                                op,
                                ty: ty.clone(),
                                count: len,
                                order,
                            },
                            raw,
                            actual.as_ref(),
                        );
                        report.cases.push(Case {
                            family: "reduction-strict",
                            ty: kind.name().to_string(),
                            operands: values.iter().map(|x| format!("{x:?}")).collect(),
                            expected: format!(
                                "{order_name} {op} ordered IEEE {:?}",
                                expected.unwrap_or(f64::NAN)
                            ),
                            actual: actual.as_ref().map_or("trap".into(), show_value),
                            ok,
                        });
                    }
                }
            }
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
    float_family(&mut report, &mut native, FloatTy::F64);
    float_family(&mut report, &mut native, FloatTy::F32);
    float_family(&mut report, &mut native, FloatTy::F16);
    float_family(&mut report, &mut native, FloatTy::BF16);
    int_family(&mut report, &mut native, 8, true);
    int_family(&mut report, &mut native, 8, false);
    int_family(&mut report, &mut native, 32, true);
    int_family(&mut report, &mut native, 64, true);
    int_family(&mut report, &mut native, 64, false);
    // Comparisons are their own family: the operations above all answer in the
    // operand type, and the predicate's signedness is a separate translation step
    // (D-69 → D-71).
    int_cmp_family(&mut report, &mut native, 8, true);
    int_cmp_family(&mut report, &mut native, 8, false);
    int_cmp_family(&mut report, &mut native, 32, true);
    int_cmp_family(&mut report, &mut native, 64, true);
    int_cmp_family(&mut report, &mut native, 64, false);
    int_shift_family(&mut report, &mut native, 8, true);
    int_shift_family(&mut report, &mut native, 8, false);
    int_shift_family(&mut report, &mut native, 32, true);
    int_shift_family(&mut report, &mut native, 64, true);
    int_shift_family(&mut report, &mut native, 64, false);
    int_neg_family(&mut report, &mut native, 8, true);
    int_neg_family(&mut report, &mut native, 8, false);
    int_neg_family(&mut report, &mut native, 32, true);
    int_neg_family(&mut report, &mut native, 64, true);
    int_neg_family(&mut report, &mut native, 64, false);
    cast_family(&mut report, &mut native, FloatTy::F64);
    cast_family(&mut report, &mut native, FloatTy::F32);
    cast_family(&mut report, &mut native, FloatTy::F16);
    cast_family(&mut report, &mut native, FloatTy::BF16);
    int_to_float_family(&mut report, &mut native);
    float_cast_family(&mut report, &mut native);
    int_cast_family(&mut report, &mut native);
    if mode == FpMode::Strict {
        strict_reduction_family(&mut report, &mut native);
    }
    if mode == FpMode::Fast {
        fast_bound_family(&mut report, &mut native, FloatTy::F64);
        fast_bound_family(&mut report, &mut native, FloatTy::F32);
        fast_bound_family(&mut report, &mut native, FloatTy::F16);
        fast_bound_family(&mut report, &mut native, FloatTy::BF16);
        let before_gamma = report.cases.len();
        for kind in FLOAT_KINDS {
            for op in ["fadd", "fmul"] {
                for order in [ReduceOrder::Seq, ReduceOrder::Tree] {
                    gamma_reduction_family(&mut report, &mut native, kind, op, order);
                }
            }
        }
        if report.cases.len() == before_gamma {
            report.gamma_skipped = Some("no reduction samples could be represented exactly".into());
        }
    }
    if !toolchain.can_build_native() {
        report.native_skipped = Some("no clang on PATH: LLVM side of VM ≡ LLVM not run".into());
        report.aarch64_skipped = Some("no clang on PATH: AArch64 compile leg not run".into());
    } else {
        match native.execute(toolchain, mode) {
            Ok(results) => {
                report.native_checked = native.compare(&mut report.cases, &results);
                match native.compile_aarch64(toolchain, mode) {
                    Aarch64Compile::Compiled => report.aarch64_compiled = true,
                    Aarch64Compile::Skipped(reason) => {
                        report.aarch64_skipped =
                            Some(format!("AArch64 compile leg not run: {reason}"));
                    }
                    Aarch64Compile::Failed(error) => report.cases.push(Case {
                        family: "llvm-aarch64",
                        ty: "aarch64-linux-gnu".into(),
                        operands: Vec::new(),
                        expected: "matrix IR compiles for AArch64".into(),
                        actual: error,
                        ok: false,
                    }),
                }
            }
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

    /// The comparison and shift families exist because the matrix used to enumerate
    /// arithmetic only: 13266 green cases said nothing about `cmp`, and D-69 lived
    /// exactly there. Both families must cover the boundary operands of every
    /// signedness, and both must be compared with the emitted LLVM, not only with
    /// the reference.
    #[test]
    fn comparisons_and_shifts_are_in_the_matrix_at_the_boundaries() {
        let r = run("all", FpMode::Strict).expect("matrix runs");
        let u64_max = u64::MAX.to_string();
        assert!(
            r.cases
                .iter()
                .any(|c| c.family == "cmp" && c.ty == "u64" && c.operands.contains(&u64_max)),
            "a `u64` comparison must see `u64::MAX`; D-69 hid above 2^63"
        );
        for ty in ["u8", "i8", "i32", "i64", "u64"] {
            assert!(
                r.cases
                    .iter()
                    .any(|c| c.family == "cmp" && c.ty == ty && c.operands.len() == 2),
                "no comparison cell for {ty}"
            );
        }
        assert!(
            r.cases
                .iter()
                .any(|c| c.family == "int" && c.ty == "u64" && c.operands.contains(&u64_max)),
            "an unsigned shift must see `u64::MAX`"
        );
        if r.native_skipped.is_none() {
            assert_eq!(
                r.native_checked,
                r.cases.len(),
                "every case, comparisons included, must be compared with the LLVM side"
            );
        }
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
        for (name, expected) in [("ffloor", 2.0), ("fceil", 3.0), ("ftrunc", 2.0)] {
            let got = un_op(name, &F64, &Value::float(2.75))
                .expect("unary rounding operation")
                .as_float();
            assert_eq!(got, Some(expected), "{name}");
        }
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
    fn exact_absolute_comparison_handles_wide_exponent_alignment() {
        // The operands have the same binary order, but aligning them requires
        // a 126-bit shift. An f64 fallback or a fixed 120-bit cutoff would
        // incorrectly report that the exact comparison is unavailable.
        let a = BinaryRational::from_f64(2f64.powi(100)).expect("exact power of two");
        let b = BinaryRational {
            num: i128::MAX,
            exp: -26,
        };
        assert_eq!(a.cmp_abs(b), Some(std::cmp::Ordering::Less));
        assert_eq!(b.cmp_abs(a), Some(std::cmp::Ordering::Greater));
    }

    #[test]
    fn fast_mode_samples_reduction_gamma_bounds() {
        // The four-input samples must be sensitive to evaluation order;
        // otherwise a backend could accidentally use the same order for both
        // `Seq` and `Tree` and still pass every gamma comparison.
        for kind in FLOAT_KINDS {
            let ty = LirTy::float(kind);
            for op in ["fadd", "fmul"] {
                let values = gamma_samples(kind, op, 4, 0);
                let inputs: Vec<Value> = values.iter().map(|x| Value::float(*x)).collect();
                let seq = reduction_intermediates(op, &ty, &inputs, ReduceOrder::Seq)
                    .expect("sequential reduction")
                    .last()
                    .cloned();
                let tree = reduction_intermediates(op, &ty, &inputs, ReduceOrder::Tree)
                    .expect("tree reduction")
                    .last()
                    .cloned();
                assert_ne!(
                    seq,
                    tree,
                    "{} {op} samples do not distinguish orders",
                    kind.name()
                );
            }
        }
        let r = run("all", FpMode::Fast).expect("runs");
        assert!(r.gamma_skipped.is_none(), "{:?}", r.gamma_skipped);
        let gamma: Vec<_> = r
            .cases
            .iter()
            .filter(|c| c.family == "gamma-reduction")
            .collect();
        assert_eq!(
            gamma.len(),
            72,
            "all four formats, operations, orders and samples"
        );
        assert!(gamma.iter().all(|c| c.ok), "{gamma:?}");
        let toolchain = Toolchain::detect();
        if toolchain.can_build_native() && r.aarch64_compiled {
            assert!(
                r.green(),
                "fast mode should be green after native, gamma and AArch64 compile checks"
            );
        } else if toolchain.can_build_native() {
            assert!(r.aarch64_skipped.is_some());
            assert!(
                !r.green(),
                "no AArch64 backend: suite 20 evidence incomplete"
            );
        } else {
            assert!(!r.green(), "an unchecked native side is still red");
        }
    }

    #[test]
    fn strict_is_red_without_a_native_side() {
        let toolchain = Toolchain {
            clang: None,
            opt: None,
            llc: None,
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
            if r.aarch64_compiled {
                assert!(r.green());
            } else {
                assert!(r.aarch64_skipped.is_some(), "no backend, no compile claim");
                assert!(
                    !r.green(),
                    "no AArch64 backend: suite 20 evidence incomplete"
                );
            }
        } else {
            assert!(r.native_skipped.is_some());
            assert!(!r.green());
        }
    }
}
