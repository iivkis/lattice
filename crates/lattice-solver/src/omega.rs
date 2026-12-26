//! `lia` for integer goals: branch-and-cut certificate construction (SPEC §6.3).
//!
//! Search is over *integer* models of `hyps ∧ ¬goal`. A node is closed either by
//! a Farkas leaf (rational infeasibility of the implication, which subsumes the
//! integer case) or by splitting on a fractional variable of the LP model. Every
//! split is an integer case split (`x ≤ k` vs `x ≥ k+1`), which is exactly what
//! the TCB's `LiaTree::Branch` accepts. A rational model with all-integer values
//! is a genuine counterexample and produces CEGSS.

use crate::counterexample::{Counterexample, Reject};
use crate::linarith::{contradiction_weights, farkas_weights, rational_model};
use crate::simplex::Budget;
use lattice_core::{
    CertError, Constraint, Farkas, Fraction, Goal, LiaTree, LinExpr, ProofCert, VarRange,
};
use std::collections::BTreeMap;

#[derive(Clone, Debug)]
pub enum LiaResult {
    Proved(ProofCert),
    Counterexample(Counterexample),
    Rejected(Reject),
}

const MAX_DEPTH: u32 = 24;

/// Decide `goal` over the integers, producing a checkable certificate or a model.
pub fn decide(goal: &Goal, budget: &mut Budget) -> LiaResult {
    // The TCB's context is `goal.hypotheses` followed by the declared range
    // facts; weights are built in that same order.  If constructing that
    // context overflows, reject rather than wrapping a hypothesis.
    let Some(context) = goal.checked_context_constraints() else {
        return LiaResult::Rejected(Reject::goal_reject(
            goal,
            "goal range hypothesis overflowed during solver setup",
        ));
    };
    // The box fragment is decided exactly and in linear time; checked arithmetic
    // over bounded types is almost always in it (D-68).
    match crate::boxsolve::decide_box(&context, &goal.conclusion.expr) {
        crate::boxsolve::BoxOutcome::Proved(weights) => {
            let cert = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(weights)));
            match lattice_core::check_proof(goal, &cert, &lattice_core::LemmaTable::default()) {
                Ok(()) => return LiaResult::Proved(cert),
                Err(CertError { message, .. }) => {
                    return LiaResult::Rejected(
                        Reject::new(
                            "E2002",
                            "CERT_INTERNAL",
                            format!("solver emitted an invalid certificate: {message}"),
                        )
                        .with_residual(goal.statement.clone()),
                    )
                }
            }
        }
        crate::boxsolve::BoxOutcome::Refuted(values) => {
            let assignments: BTreeMap<String, i128> = values;
            let mut ce = Counterexample::new(assignments.clone(), format!("¬({})", goal.statement));
            if !assignments.is_empty() {
                ce.violated = goal.conclusion.describe();
            }
            return LiaResult::Counterexample(ce);
        }
        crate::boxsolve::BoxOutcome::Undecided => {}
    }
    match search(goal, &context, 0, budget) {
        Ok(SearchResult::Proved(tree)) => {
            let cert = ProofCert::FarkasLia(tree);
            // Self-check: never emit a certificate the TCB would reject (§0.1(1)).
            match lattice_core::check_proof(goal, &cert, &lattice_core::LemmaTable::default()) {
                Ok(()) => LiaResult::Proved(cert),
                Err(CertError { message, .. }) => LiaResult::Rejected(
                    Reject::new(
                        "E2002",
                        "CERT_INTERNAL",
                        format!("solver emitted an invalid certificate: {message}"),
                    )
                    .with_residual(goal.statement.clone()),
                ),
            }
        }
        Ok(SearchResult::Counterexample(ce)) => LiaResult::Counterexample(ce),
        Err(reject) => LiaResult::Rejected(reject),
    }
}

enum SearchResult {
    Proved(LiaTree),
    Counterexample(Counterexample),
}

fn search(
    goal: &Goal,
    hyps: &[Constraint],
    depth: u32,
    budget: &mut Budget,
) -> Result<SearchResult, Reject> {
    if budget.remaining() == 0 {
        return Err(Reject::budget(goal, budget.used));
    }
    // 1. Direct Farkas implication `Σλ h = g - C` with `C >= 0`.
    if let Some(weights) = farkas_weights(hyps, &goal.conclusion.expr, budget) {
        return Ok(SearchResult::Proved(LiaTree::Leaf(Farkas::plain(weights))));
    }
    // 2. Contradictory hypotheses prove anything.
    if let Some(weights) = contradiction_weights(hyps, budget) {
        return Ok(SearchResult::Proved(LiaTree::Leaf(Farkas::plain(weights))));
    }
    // 3. Integer step: `hyps ∧ goal >= 1` contradictory, i.e. `g <= 0` for
    //    integers. The last weight is the goal's own multiplier.
    let mut with_neg = hyps.to_vec();
    let Some(neg) = goal
        .conclusion
        .expr
        .clone()
        .checked_neg()
        .and_then(|expr| expr.checked_add(&LinExpr::constant(1)))
    else {
        return Err(Reject::goal_reject(
            goal,
            "integer goal negation overflowed",
        ));
    };
    with_neg.push(Constraint::le(neg, "¬goal"));
    if let Some(mut weights) = contradiction_weights(&with_neg, budget) {
        let goal_weight = weights.pop().unwrap_or_else(Fraction::zero);
        if !goal_weight.is_zero() {
            return Ok(SearchResult::Proved(LiaTree::Leaf(Farkas {
                weights,
                goal_weight,
            })));
        }
    }
    let model =
        match rational_model(&with_neg, &goal.ranges, budget) {
            Ok(Some(m)) => m,
            Ok(None) => return Err(Reject::goal_reject(
                goal,
                "obligation is not implied and has no counterexample in the rational relaxation",
            )),
            Err(_) => return Err(Reject::budget(goal, budget.used)),
        };
    let integral = model.values.iter().all(|(_, v)| v.den == 1);
    if integral {
        let assignments: BTreeMap<String, i128> = model
            .values
            .iter()
            .map(|(k, v)| (k.clone(), v.num))
            .collect();
        let mut ce = Counterexample::new(assignments.clone(), format!("¬({})", goal.statement));
        if !assignments.is_empty() {
            ce.violated = goal.conclusion.describe();
        }
        return Ok(SearchResult::Counterexample(ce));
    }
    if depth >= MAX_DEPTH {
        return Err(Reject::new(
            "E4002",
            "SOLVER_BUDGET",
            format!("branch-and-cut depth limit {MAX_DEPTH} reached"),
        )
        .with_residual(goal.statement.clone()));
    }
    // 4. Split on the first fractional variable (deterministic order).
    let (var, value) = model
        .values
        .iter()
        .find(|(_, v)| v.den != 1)
        .map(|(k, v)| (k.clone(), *v))
        .expect("at least one fractional value");
    let pivot = value.floor();
    let Some(next_pivot) = pivot.checked_add(1) else {
        return Err(Reject::goal_reject(goal, "integer case split overflowed"));
    };
    let (Some(then_expr), Some(else_expr)) = (
        LinExpr::var(var.clone()).checked_sub(&LinExpr::constant(pivot)),
        LinExpr::var(var.clone())
            .checked_neg()
            .and_then(|expr| expr.checked_add(&LinExpr::constant(next_pivot))),
    ) else {
        return Err(Reject::goal_reject(goal, "integer case split overflowed"));
    };
    let mut then_hyps = hyps.to_vec();
    then_hyps.push(Constraint::le(then_expr, format!("case {var} <= {pivot}")));
    let mut else_hyps = hyps.to_vec();
    else_hyps.push(Constraint::le(
        else_expr,
        format!("case {var} >= {next_pivot}"),
    ));
    let then_tree = search(goal, &then_hyps, depth + 1, budget)?;
    let else_tree = search(goal, &else_hyps, depth + 1, budget)?;
    match (then_tree, else_tree) {
        (SearchResult::Proved(a), SearchResult::Proved(b)) => {
            Ok(SearchResult::Proved(LiaTree::Branch {
                var,
                pivot,
                then_tree: Box::new(a),
                else_tree: Box::new(b),
            }))
        }
        (SearchResult::Counterexample(ce), _) | (_, SearchResult::Counterexample(ce)) => {
            Ok(SearchResult::Counterexample(ce))
        }
    }
}

/// Bounded exhaustive branching: closes a goal whose variables have finite
/// ranges by splitting each range until Farkas applies. This is the `smt`
/// bit-vector path's integer core (§6.3, §11.2).
pub fn prove_bounded(goal: &Goal, budget: &mut Budget) -> Option<LiaTree> {
    let ranges: BTreeMap<String, VarRange> = goal
        .ranges
        .iter()
        .filter(|(_, r)| r.lo.is_some() && r.hi.is_some())
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    if ranges.is_empty() {
        return None;
    }
    let vars: Vec<String> = ranges.keys().cloned().collect();
    let hyps = goal.checked_context_constraints()?;
    match boxed(&vars, &ranges, 0, goal, &hyps, budget) {
        Some(tree) => {
            // Only yield a proof the TCB accepts.
            match lattice_core::check_proof(
                goal,
                &ProofCert::FarkasLia(tree.clone()),
                &lattice_core::LemmaTable::default(),
            ) {
                Ok(()) => Some(tree),
                Err(_) => None,
            }
        }
        None => None,
    }
}

fn boxed(
    vars: &[String],
    ranges: &BTreeMap<String, VarRange>,
    idx: usize,
    goal: &Goal,
    hyps: &[Constraint],
    budget: &mut Budget,
) -> Option<LiaTree> {
    if budget.remaining() == 0 {
        return None;
    }
    if let Some(weights) = farkas_weights(hyps, &goal.conclusion.expr, budget) {
        return Some(LiaTree::Leaf(Farkas::plain(weights)));
    }
    if let Some(weights) = contradiction_weights(hyps, budget) {
        return Some(LiaTree::Leaf(Farkas::plain(weights)));
    }
    let var = vars.get(idx)?.clone();
    let r = ranges.get(&var)?;
    let (lo, hi) = (r.lo?, r.hi?);
    if lo >= hi {
        return None;
    }
    let mid = hi
        .checked_sub(lo)
        .map(|width| width / 2)
        .and_then(|half| lo.checked_add(half))?;
    let next_mid = mid.checked_add(1)?;
    let (Some(then_expr), Some(else_expr)) = (
        LinExpr::var(var.clone()).checked_sub(&LinExpr::constant(mid)),
        LinExpr::var(var.clone())
            .checked_neg()
            .and_then(|expr| expr.checked_add(&LinExpr::constant(next_mid))),
    ) else {
        return None;
    };
    let mut then_hyps = hyps.to_vec();
    then_hyps.push(Constraint::le(then_expr, format!("case {var} <= {mid}")));
    let mut else_hyps = hyps.to_vec();
    else_hyps.push(Constraint::le(
        else_expr,
        format!("case {var} >= {next_mid}"),
    ));
    let then_tree = boxed(vars, ranges, idx + 1, goal, &then_hyps, budget)?;
    let else_tree = boxed(vars, ranges, idx + 1, goal, &else_hyps, budget)?;
    Some(LiaTree::Branch {
        var,
        pivot: mid,
        then_tree: Box::new(then_tree),
        else_tree: Box::new(else_tree),
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_core::{check_proof, LemmaTable};

    fn verify(goal: &Goal, cert: &ProofCert) {
        check_proof(goal, cert, &LemmaTable::default()).expect("certificate must re-check");
    }

    #[test]
    fn proves_trivial_weakening() {
        let goal = Goal::new("x <= 7")
            .assume(LinExpr::var("x").sub(&LinExpr::constant(5)), "x<=5")
            .with_range(
                "x",
                VarRange {
                    lo: Some(0),
                    hi: Some(10),
                    integer: true,
                },
            )
            .with_conclusion(LinExpr::var("x").sub(&LinExpr::constant(7)));
        let mut b = Budget::new(2000);
        match decide(&goal, &mut b) {
            LiaResult::Proved(cert) => verify(&goal, &cert),
            other => panic!("expected proof, got {other:?}"),
        }
    }

    #[test]
    fn finds_counterexample_for_index() {
        // 0 <= i <= 7 does not imply i <= 3
        let goal = Goal::new("i <= 3")
            .with_range(
                "i",
                VarRange {
                    lo: Some(0),
                    hi: Some(7),
                    integer: true,
                },
            )
            .with_conclusion(LinExpr::var("i").sub(&LinExpr::constant(3)));
        let mut b = Budget::new(2000);
        match decide(&goal, &mut b) {
            LiaResult::Counterexample(ce) => assert!(ce.assignments["i"] > 3),
            other => panic!("expected counterexample, got {other:?}"),
        }
    }

    #[test]
    fn integer_gap_needs_branching() {
        // 2x <= 1 over integers implies x <= 0 (not over rationals).
        let goal = Goal::new("x <= 0")
            .assume(
                LinExpr::var("x").scale(2).sub(&LinExpr::constant(1)),
                "2x<=1",
            )
            .with_conclusion(LinExpr::var("x"));
        let mut b = Budget::new(5000);
        match decide(&goal, &mut b) {
            LiaResult::Proved(cert) => verify(&goal, &cert),
            other => panic!("expected proof, got {other:?}"),
        }
    }

    #[test]
    fn bounded_enumeration() {
        // 0 <= i <= 7, i != 0..7 individually is not expressible; instead prove
        // i <= 7 from the range by splitting.
        let goal = Goal::new("i <= 7")
            .with_range(
                "i",
                VarRange {
                    lo: Some(0),
                    hi: Some(7),
                    integer: true,
                },
            )
            .with_conclusion(LinExpr::var("i").sub(&LinExpr::constant(7)));
        let mut b = Budget::new(5000);
        let tree = prove_bounded(&goal, &mut b).expect("bounded proof");
        verify(&goal, &ProofCert::FarkasLia(tree));
    }

    #[test]
    fn contradictory_hypotheses_close_any_goal() {
        let goal = Goal::new("anything")
            .assume(LinExpr::var("x").sub(&LinExpr::constant(5)), "x<=5")
            .assume(LinExpr::var("x").neg().add(&LinExpr::constant(6)), "x>=6")
            .with_conclusion(LinExpr::var("y"));
        let mut b = Budget::new(5000);
        match decide(&goal, &mut b) {
            LiaResult::Proved(cert) => verify(&goal, &cert),
            other => panic!("expected proof, got {other:?}"),
        }
    }
}
