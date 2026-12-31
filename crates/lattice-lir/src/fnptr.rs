//! The whole-program agreement obligation of an indirect call (D-93).
//!
//! A `FnPtr` value is one word, and the word carries no signature: the callee's
//! parameter list is not in it. So a call through a value is only well-typed if
//! the program says which functions a word can name and what they take. The
//! rule, checked once over the whole program:
//!
//! * a word can only be made by `FnAddr`, so the possible callees are exactly the
//!   functions whose address is taken;
//! * a word can flow anywhere, so agreement is **global**: every address-taken
//!   function has the signature of **every** indirect call site.
//!
//! Under this rule a call through a value is sound in every executor that
//! trusts the word, and the program is refused before any of them runs it. The
//! VM would trap on a mismatch at run time; native cannot, so it refuses first.
//! The payload verifier applies the same rule, because a payload is re-checked
//! from its bytes and the word's meaning is the program's own function table.

use crate::lir::{LirInstr, LirProgram, LirTy};
use lattice_ast::core::FloatTy;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use std::collections::BTreeSet;

/// One indirect call's signature: argument types and result types.
type Signature = (Vec<LirTy>, Vec<LirTy>);

fn refuse(message: String) -> Diagnostic {
    Diagnostic::new(ErrorCode::Erasure, Span::dummy(), message).with_subcode("FNPTR_SIGNATURE")
}

/// Short, stable type names for diagnostics (`i64`, `u8`, `f64`, `bool`, …).
pub fn describe(t: &LirTy) -> String {
    match t {
        LirTy::Bool => "bool".into(),
        LirTy::Int { bits, signed } => format!("{}{bits}", if *signed { "i" } else { "u" }),
        LirTy::Float { kind } => match kind {
            FloatTy::F16 => "f16".into(),
            FloatTy::BF16 => "bf16".into(),
            FloatTy::F32 => "f32".into(),
            FloatTy::F64 => "f64".into(),
        },
        other => format!("{other:?}"),
    }
}

/// Every address taken by `FnAddr`, and every distinct signature an indirect
/// call uses, in program order.
pub fn collect(program: &LirProgram) -> (BTreeSet<&str>, Vec<Signature>) {
    let mut targets: BTreeSet<&str> = BTreeSet::new();
    let mut sigs: Vec<Signature> = Vec::new();
    for f in &program.functions {
        for r in &f.regions {
            for ins in &r.instrs {
                match ins {
                    LirInstr::FnAddr { symbol, .. } => {
                        targets.insert(symbol.as_str());
                    }
                    LirInstr::CallValue { args, rets, .. } => {
                        let arg_tys: Vec<LirTy> = args.iter().map(|(_, t)| t.clone()).collect();
                        if !sigs.iter().any(|(a, r)| *a == arg_tys && r == rets) {
                            sigs.push((arg_tys, rets.clone()));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    (targets, sigs)
}

/// The global agreement rule. Returns `Ok` when the program has no indirect
/// call, or when every address-taken function is compiled and agrees with every
/// indirect call site.
pub fn check_agreement(program: &LirProgram) -> Result<(), Diagnostic> {
    let (targets, sigs) = collect(program);
    // No indirect call: a function whose address is taken is just a word, and
    // nothing can read it, so there is no signature to agree on.
    if sigs.is_empty() {
        return Ok(());
    }
    if targets.is_empty() {
        return Err(refuse(
            "a call through a `FnPtr` value has no function whose address is taken in this \
             program, so the callee of the call cannot be determined (D-93)"
                .into(),
        ));
    }
    for name in &targets {
        let Some(f) = program.functions.iter().find(|f| f.name == *name) else {
            return Err(refuse(format!(
                "the address of `{name}` is taken but no such function is compiled (D-93)"
            )));
        };
        let params: Vec<LirTy> = f.params.iter().map(|(_, t)| t.clone()).collect();
        for (args, rets) in &sigs {
            if *args != params || *rets != f.rets {
                return Err(refuse(format!(
                    "`{name}` is passed as a value, but a call through a value in this program \
                     has the signature ({}) -> ({}), which it does not have; the call would be \
                     undefined behaviour in a native executor (D-93)",
                    args.iter().map(describe).collect::<Vec<_>>().join(", "),
                    rets.iter().map(describe).collect::<Vec<_>>().join(", "),
                )));
            }
        }
    }
    Ok(())
}
