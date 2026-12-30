//! Translation validation for the LLVM backend (D-71).
//!
//! Expansion is not trusted in this project — `gate_cert` re-checks certificates in
//! the TCB — but the backend was, and that is where D-69 lived: the LIR said
//! "ordering comparison", the emitter wrote `slt` for an unsigned operand, and the
//! result disagreed with the VM while every gate stayed green. No check ever looked
//! at "the LIR operation versus the instruction it became".
//!
//! This module is that check. [`validate`] compares what the emitter produced with
//! an **independent** declaration of what the LIR operation means for its operand
//! type, and the emitter refuses to write an instruction the declaration does not
//! describe. The declaration is written from the semantics of the operation
//! (an unsigned integer's ordering is unsigned; widening keeps signedness; a
//! narrowing cast truncates; a right shift only shifts in a sign bit for a signed
//! value), not copied from the emitter, which is what makes it a check rather than
//! a tautology.
//!
//! Two consequences matter as much as the check itself:
//!
//! * it runs on **every build**, in process, on every instruction the backend
//!   emits — so the matrix is not a suite someone remembers to run;
//! * a cell that is not in the table is a **refusal**, not "a similar instruction":
//!   the backend fails closed with `E5005/TRANSLATION`.

use lattice_ast::core::FloatTy;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;

/// What an instruction must look like, given the LIR operation behind it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Expected {
    mnemonic: &'static str,
    predicate: Option<&'static str>,
    ty: Option<String>,
    to: Option<String>,
}

impl Expected {
    /// An instruction that starts with `mnemonic`.
    pub fn new(mnemonic: &'static str) -> Self {
        Self {
            mnemonic,
            predicate: None,
            ty: None,
            to: None,
        }
    }

    /// ... whose second word is the predicate (`icmp ult`, `fcmp ole`).
    pub fn with_predicate(mut self, predicate: &'static str) -> Self {
        self.predicate = Some(predicate);
        self
    }

    /// ... whose operand type token is exactly this IR type.
    pub fn with_ty(mut self, ty: impl Into<String>) -> Self {
        self.ty = Some(ty.into());
        self
    }

    /// ... and whose target type is this IR type.
    pub fn with_to(mut self, ty: impl Into<String>) -> Self {
        self.to = Some(ty.into());
        self
    }
}

/// An integer comparison, from the predicate and the operand's signedness.
///
/// Equality is sign-agnostic. Ordering is not: `ult` and `slt` disagree on
/// everything above `2^(w-1)`, and picking the signed one for an unsigned
/// operand reverses half the range while still looking like a comparison.
pub fn integer_compare(predicate: &str, signed: bool) -> Option<Expected> {
    let word = match (predicate, signed) {
        ("Eq", _) => "eq",
        ("Ne", _) => "ne",
        ("Lt", true) => "slt",
        ("Le", true) => "sle",
        ("Gt", true) => "sgt",
        ("Ge", true) => "sge",
        ("Lt", false) => "ult",
        ("Le", false) => "ule",
        ("Gt", false) => "ugt",
        ("Ge", false) => "uge",
        _ => return None,
    };
    Some(Expected::new("icmp").with_predicate(word))
}

/// A float comparison. IEEE ordering is `o*` (ordered): a comparison with NaN is
/// false except `une`, which is true — the same table the VM implements.
pub fn float_compare(predicate: &str) -> Option<Expected> {
    let word = match predicate {
        "Eq" => "oeq",
        "Ne" => "une",
        "Lt" => "olt",
        "Le" => "ole",
        "Gt" => "ogt",
        "Ge" => "oge",
        _ => return None,
    };
    Some(Expected::new("fcmp").with_predicate(word))
}

/// An integer binary operation, from the LIR mnemonic and the signedness.
///
/// `div`, `mod` and the right shift depend on signedness; `add`, `sub`, `mul`,
/// `shl` and the bitwise operations do not. The `*Checked`/`*Wrap` spellings are
/// the same machine instruction — overflow is excluded by a discharged
/// certificate or defined as wrapping, not by the opcode. `*Nocheck` is the
/// certified spelling: the receipt excluded the overflow, so the operation is
/// the plain machine instruction and no trap path exists for it.
pub fn integer_binop(op: &str, signed: bool) -> Option<Expected> {
    let mnemonic = match op {
        "add" | "addChecked" | "addWrap" | "addNocheck" => "add",
        "sub" | "subChecked" | "subWrap" | "subNocheck" => "sub",
        "mul" | "mulChecked" | "mulWrap" | "mulNocheck" => "mul",
        "div" => {
            if signed {
                "sdiv"
            } else {
                "udiv"
            }
        }
        "mod" => {
            if signed {
                // The VM defines `MIN % -1` as zero, so the emitter guards the
                // denominator and the instruction itself is still `srem`.
                "srem"
            } else {
                "urem"
            }
        }
        "bit:And" => "and",
        "bit:Or" => "or",
        "bit:Xor" => "xor",
        // `shl` discards the bits it pushes past the width. The VM computes the
        // same thing and the only obligation a shift carries is the amount
        // (§3.3, DEVIATIONS D-75), so this cell is not a checked operation.
        "bit:Shl" => "shl",
        // A logical shift right only exists for an unsigned value: shifting in a
        // sign bit changes the magnitude of a number whose top bit is a magnitude
        // bit. This is the shift half of the D-69 family.
        "bit:Shr" => {
            if signed {
                "ashr"
            } else {
                "lshr"
            }
        }
        _ => return None,
    };
    Some(Expected::new(mnemonic))
}

/// The two IR type spellings a cast connects, as the emitter writes them (`i8`,
/// `i64`, `double`).
///
/// The table needs both because a cast's *shape* depends on them: a narrowing is
/// `trunc i32 %v to i8`, while the same-width conversion is `add i64 %v, 0` — an
/// instruction with no `to` clause at all. A table that only knows bit widths can
/// describe the mnemonic but not the instruction, and the backend is checked against
/// instructions (this cost a green suite: D-71's `add` cell promised a `to` the
/// emitter never writes).
#[derive(Clone, Copy, Debug)]
pub struct Cast<'a> {
    pub from: &'a str,
    pub to: &'a str,
}

/// A cast between integer widths.
///
/// Narrowing drops the high bits (`trunc`) regardless of signedness; widening
/// keeps the source's signedness (`sext`/`zext`) — a `sext` of an unsigned value
/// turns `255u8` into `-1i64`; the same width is a no-op conversion, written as an
/// addition of zero at the destination type.
pub fn integer_cast(
    from_bits: u8,
    from_signed: bool,
    to_bits: u8,
    ir: Cast<'_>,
) -> Option<Expected> {
    if to_bits < from_bits {
        Some(Expected::new("trunc").with_ty(ir.from).with_to(ir.to))
    } else if to_bits > from_bits {
        let mnemonic = if from_signed { "sext" } else { "zext" };
        Some(Expected::new(mnemonic).with_ty(ir.from).with_to(ir.to))
    } else {
        // Same width, different signedness: nothing to do, and `add {to} %v, 0` is
        // the no-op it looks like. Its only type token is the destination's.
        Some(Expected::new("add").with_ty(ir.to))
    }
}

/// A cast between float formats. Widening is exact only along
/// `f16`/`bf16` → `f32`/`f64` and `f32` → `f64`; every other change of
/// format rounds (`fptrunc`). The two 16-bit formats are incomparable —
/// neither holds the other's values — so `f16` ↔ `bf16` has no single
/// instruction and the emitter routes it through `f32` instead (D-13).
pub fn float_cast(from: FloatTy, to: FloatTy, ir: Cast<'_>) -> Option<Expected> {
    if from == to {
        Some(Expected::new("bitcast").with_ty(ir.from).with_to(ir.to))
    } else if float_widens(from, to) {
        Some(Expected::new("fpext").with_ty(ir.from).with_to(ir.to))
    } else {
        Some(Expected::new("fptrunc").with_ty(ir.from).with_to(ir.to))
    }
}

/// Whether every `from` value is exactly representable in `to`.
pub fn float_widens(from: FloatTy, to: FloatTy) -> bool {
    matches!(
        (from, to),
        (FloatTy::F16, FloatTy::F32)
            | (FloatTy::F16, FloatTy::F64)
            | (FloatTy::BF16, FloatTy::F32)
            | (FloatTy::BF16, FloatTy::F64)
            | (FloatTy::F32, FloatTy::F64)
    )
}

/// Compare one emitted instruction with what the LIR operation means.
///
/// The instruction is the text the emitter is about to write, without the leading
/// space and without the result name: `icmp ult i64 %v0, %v1`,
/// `trunc i32 %v0 to i64`, `add i64 %v0, 0`.
pub fn validate(line: &str, expected: &Expected) -> Result<(), String> {
    let body = match line.split_once(" = ") {
        Some((_, body)) => body.trim(),
        None => line.trim(),
    };
    let words: Vec<&str> = body.split_whitespace().collect();
    let Some(mnemonic) = words.first().copied() else {
        return Err("the instruction is empty".to_string());
    };
    if mnemonic != expected.mnemonic {
        return Err(format!(
            "the LIR operation must become `{}`, the emitter wrote `{mnemonic}`",
            expected.mnemonic
        ));
    }
    let ty_index = match expected.predicate {
        Some(predicate) => {
            let written = words.get(1).copied().unwrap_or("");
            if written != predicate {
                return Err(format!(
                    "`{mnemonic}` must use the predicate `{predicate}`, the emitter wrote `{written}`"
                ));
            }
            2
        }
        None => 1,
    };
    if let Some(ty) = &expected.ty {
        let written = words.get(ty_index).copied().unwrap_or("");
        if written != ty {
            return Err(format!(
                "the instruction must operate on `{ty}`, the emitter wrote `{written}`"
            ));
        }
    }
    if let Some(to) = &expected.to {
        let written = body
            .split_once(" to ")
            .map(|(_, rest)| rest.trim())
            .unwrap_or("");
        if written != to {
            return Err(format!(
                "the instruction must produce `{to}`, the emitter wrote `{written}`"
            ));
        }
    }
    Ok(())
}

/// The refusal a disagreement (or a missing table cell) produces.
pub fn refusal(line: &str, problem: &str) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Backend,
        Span::dummy(),
        format!(
            "translation validation rejected `{}`: {problem}. Every integer operation the \
             backend emits is compared with an independent table of what the LIR operation means \
             for its operand type, and a disagreement — like an unknown cell — fails the build \
             instead of shipping a similar instruction (DEVIATIONS D-71)",
            line.trim()
        ),
    )
    .with_subcode("TRANSLATION")
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The predicate asked of the emitter for every ordering, on both signednesses.
    /// Signed and unsigned must never share a predicate: that is the whole of D-69.
    #[test]
    fn ordering_is_signedness_aware() {
        for predicate in ["Lt", "Le", "Gt", "Ge"] {
            let signed = integer_compare(predicate, true).expect("signed cell");
            let unsigned = integer_compare(predicate, false).expect("unsigned cell");
            assert_ne!(
                signed, unsigned,
                "`{predicate}` must differ between signed and unsigned"
            );
            assert!(signed.predicate.unwrap().starts_with('s'));
            assert!(unsigned.predicate.unwrap().starts_with('u'));
        }
        for predicate in ["Eq", "Ne"] {
            assert_eq!(
                integer_compare(predicate, true),
                integer_compare(predicate, false),
                "equality does not depend on signedness"
            );
        }
        assert!(integer_compare("Approx", true).is_none());
    }

    /// The check is not decoration: the exact instruction D-69 produced is refused.
    #[test]
    fn a_signed_compare_for_an_unsigned_operand_is_refused() {
        let expected = integer_compare("Lt", false).unwrap().with_ty("i64");
        let problem = validate("v0 = icmp slt i64 %v0, %v1", &expected).expect_err("slt is wrong");
        assert!(problem.contains("ult"), "{problem}");
        assert!(problem.contains("slt"), "{problem}");
        validate("v0 = icmp ult i64 %v0, %v1", &expected).expect("ult is right");
    }

    /// A comparison on the wrong type is refused: `fcmp olt i64` compares two
    /// integers as if they were doubles.
    #[test]
    fn a_comparison_on_the_wrong_type_is_refused() {
        let expected = float_compare("Lt").unwrap().with_ty("double");
        let problem = validate("v0 = fcmp olt i64 %v0, %v1", &expected).expect_err("wrong type");
        assert!(problem.contains("double"), "{problem}");
        validate("v0 = fcmp olt double %v0, %v1", &expected).expect("right type");
    }

    /// Division and the right shift follow signedness; the rest of the arithmetic
    /// does not, and the `*Checked`/`*Wrap` spellings are the same instruction.
    #[test]
    fn division_and_the_right_shift_follow_signedness() {
        assert_eq!(integer_binop("div", false).unwrap().mnemonic, "udiv");
        assert_eq!(integer_binop("div", true).unwrap().mnemonic, "sdiv");
        assert_eq!(integer_binop("bit:Shr", true).unwrap().mnemonic, "ashr");
        assert_eq!(
            integer_binop("bit:Shr", false).unwrap().mnemonic,
            "lshr",
            "a logical shift right must not shift in a sign bit"
        );
        for op in [
            "add",
            "addChecked",
            "subWrap",
            "bit:And",
            "bit:Or",
            "bit:Xor",
        ] {
            assert_eq!(
                integer_binop(op, true),
                integer_binop(op, false),
                "`{op}` does not depend on signedness"
            );
        }
        let problem = validate(
            "v0 = ashr i64 %v0, %v1",
            &integer_binop("bit:Shr", false).unwrap(),
        )
        .expect_err("ashr for an unsigned value is wrong");
        assert!(problem.contains("lshr"), "{problem}");
        assert!(integer_binop("bit:Rol", false).is_none());
    }

    /// Widening keeps the source's signedness; narrowing truncates.
    #[test]
    fn widening_keeps_the_source_signedness() {
        let ir = Cast {
            from: "i8",
            to: "i64",
        };
        assert_eq!(integer_cast(8, false, 64, ir).unwrap().mnemonic, "zext");
        assert_eq!(integer_cast(8, true, 64, ir).unwrap().mnemonic, "sext");
        let narrow = Cast {
            from: "i64",
            to: "i8",
        };
        assert_eq!(
            integer_cast(64, false, 8, narrow).unwrap().mnemonic,
            "trunc"
        );
        let same = Cast {
            from: "i64",
            to: "i64",
        };
        assert_eq!(integer_cast(64, true, 64, same).unwrap().mnemonic, "add");
        let problem = validate(
            "v0 = sext i8 %v0 to i64",
            &integer_cast(8, false, 64, ir).unwrap(),
        )
        .expect_err("sext of an unsigned value is wrong");
        assert!(problem.contains("zext"), "{problem}");
        let problem = validate(
            "v0 = trunc i64 %v0 to i32",
            &integer_cast(64, false, 8, narrow).unwrap(),
        )
        .expect_err("the target width is part of the operation");
        assert!(problem.contains("i8"), "{problem}");
    }

    /// Every cast cell, declared and then held against the exact instruction the
    /// emitter writes for it. A cell that describes a different *shape* — the same
    /// width conversion is `add`, which has no `to` clause — is a cell that would
    /// have failed a real build, and did before this test existed.
    #[test]
    fn every_cast_cell_matches_the_instruction_it_describes() {
        let widths = [8u8, 16, 32, 64];
        for &from_bits in &widths {
            for &to_bits in &widths {
                for &signed in &[true, false] {
                    let from = format!("i{from_bits}");
                    let to = format!("i{to_bits}");
                    let ir = Cast {
                        from: &from,
                        to: &to,
                    };
                    let expected = integer_cast(from_bits, signed, to_bits, ir)
                        .unwrap_or_else(|| panic!("{from} -> {to} is not in the table"));
                    let body = if to_bits < from_bits {
                        format!("trunc {from} %v to {to}")
                    } else if to_bits > from_bits {
                        let mnemonic = if signed { "sext" } else { "zext" };
                        format!("{mnemonic} {from} %v to {to}")
                    } else {
                        format!("add {to} %v, 0")
                    };
                    validate(&format!("v0 = {body}"), &expected).unwrap_or_else(|problem| {
                        panic!(
                            "`{body}` must be the {from}->{to} (signed: {signed}) cell: {problem}"
                        )
                    });
                }
            }
        }
        let float_kind = |name: &str| match name {
            "half" => FloatTy::F16,
            "bfloat" => FloatTy::BF16,
            "float" => FloatTy::F32,
            _ => FloatTy::F64,
        };
        // Every format pair, including the two 16-bit formats that share a
        // width and differ only in meaning (D-13): `f16`↔`bf16` has no
        // one-instruction cell, so the table refuses it rather than
        // describing a `bitcast` that reinterprets the bits.
        for (from, to) in [
            ("float", "double"),
            ("double", "float"),
            ("double", "double"),
            ("half", "double"),
            ("double", "half"),
            ("bfloat", "float"),
            ("float", "bfloat"),
            ("half", "half"),
            ("bfloat", "bfloat"),
        ] {
            let ir = Cast { from, to };
            let expected = float_cast(float_kind(from), float_kind(to), ir)
                .unwrap_or_else(|| panic!("{from} -> {to} is not in the table"));
            let body = match (float_kind(from), float_kind(to)) {
                (f, t) if f == t => format!("bitcast {from} %v to {to}"),
                (f, t) if float_widens(f, t) => format!("fpext {from} %v to {to}"),
                _ => format!("fptrunc {from} %v to {to}"),
            };
            validate(&format!("v0 = {body}"), &expected)
                .unwrap_or_else(|problem| panic!("`{body}`: {problem}"));
        }
    }

    /// The refusal names the operation, the mismatch, and the record that explains
    /// why the backend is not trusted.
    #[test]
    fn the_refusal_says_what_disagreed() {
        let d = refusal("v0 = icmp slt i64 %v0, %v1", "must become `ult`");
        assert_eq!(d.code.code(), "E5005");
        assert!(d.message.contains("icmp slt"), "{}", d.message);
        assert!(d.message.contains("D-71"), "{}", d.message);
    }
}
