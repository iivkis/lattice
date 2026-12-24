//! `smt`/`bv` path: bounded model construction by bit-vector-style unrolling
//! (SPEC §6.3, §11.2).
//!
//! The integer core splits a bounded box until Farkas closes each cell; the
//! bit-vector layer adds `bit` facts for truncations, masks and shifts so the
//! unrolling matches the Core bit-level semantics. Neither path promises
//! arbitrary 64-bit tautologies: a failure is a rejection with the residual.

use crate::counterexample::Reject;
use crate::interval::{prove_bit, BitObligation};
use crate::omega::prove_bounded;
use crate::simplex::{Budget, BudgetExceeded};
use lattice_core::{Goal, ProofCert};

#[derive(Clone, Debug, PartialEq)]
pub struct BitVectorObligation {
    /// Width of the machine word the goal is checked at.
    pub width: u32,
    pub bits: Vec<BitObligation>,
}

/// Unroll a bounded goal into a proof: interval facts first, then exhaustive
/// branching over any remaining bounded integer variables.
pub fn unroll(
    goal: &Goal,
    ob: &BitVectorObligation,
    budget: &mut Budget,
) -> Result<ProofCert, Reject> {
    if !(1..=64).contains(&ob.width) {
        return Err(Reject::new(
            "E2002",
            "UNPROVABLE",
            format!("bit width {} is outside 1..=64", ob.width),
        ));
    }
    // 1. Pure interval proof (intervals, masks, shifts).
    if let Ok(cert) = prove_bit(goal, &ob.bits) {
        return Ok(cert);
    }
    // 2. Bounded enumeration over declared ranges.
    match prove_bounded(goal, budget) {
        Some(tree) => Ok(ProofCert::FarkasLia(tree)),
        None => {
            if budget.remaining() == 0 {
                Err(Reject::budget(goal, budget.used))
            } else {
                Err(Reject::new(
                    "E2002",
                    "UNPROVABLE",
                    "bit-vector goal is outside the generated fragment (intervals, masks, shifts, clz/ctz/popcnt, mid_half)",
                )
                .with_residual(goal.statement.clone()))
            }
        }
    }
}

/// Budget helper so callers can surface `E4002/SOLVER_BUDGET` uniformly.
pub fn budget_exceeded(goal: &Goal, e: BudgetExceeded, used: u64) -> Reject {
    let _ = e;
    Reject::budget(goal, used)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_core::{check_proof, LemmaTable, LinExpr, VarRange};

    #[test]
    fn unrolls_u8_addition() {
        // a, b in 0..=127 ⇒ a + b <= 254
        let goal = Goal::new("a + b <= 254")
            .with_range(
                "a",
                VarRange {
                    lo: Some(0),
                    hi: Some(127),
                    integer: true,
                },
            )
            .with_range(
                "b",
                VarRange {
                    lo: Some(0),
                    hi: Some(127),
                    integer: true,
                },
            )
            .with_conclusion(
                LinExpr::var("a")
                    .add(&LinExpr::var("b"))
                    .sub(&LinExpr::constant(254)),
            );
        let ob = BitVectorObligation {
            width: 8,
            bits: vec![],
        };
        let mut budget = Budget::new(20_000);
        let cert = unroll(&goal, &ob, &mut budget).expect("u8 addition");
        check_proof(&goal, &cert, &LemmaTable::default()).expect("re-check");
    }

    #[test]
    fn rejects_wrong_width() {
        let goal = Goal::new("w");
        let ob = BitVectorObligation {
            width: 0,
            bits: vec![],
        };
        let mut budget = Budget::new(100);
        assert!(unroll(&goal, &ob, &mut budget).is_err());
    }
}
