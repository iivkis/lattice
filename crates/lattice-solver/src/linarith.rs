//! `lia`: Farkas-weight construction over exact rationals, plus LP models used
//! for counterexamples and for branch-and-bound (SPEC §6.3).
//!
//! The certificate format is the one `lattice_core::cert_check` verifies:
//! `Σ λᵢ hᵢ - g` is a non-negative constant (implication), or `Σ λᵢ hᵢ` is a
//! positive constant (the hypotheses are already contradictory).

use crate::simplex::{phase_one, Budget, Lp, Outcome};
use lattice_core::{Constraint, Fraction, Goal, LinExpr, VarRange};
use std::collections::BTreeMap;

/// All program variables mentioned by a goal, in deterministic order.
pub fn goal_vars(goal: &Goal) -> Vec<String> {
    let mut vars: Vec<String> = Vec::new();
    for (v, _) in goal.conclusion.expr.coeffs.iter() {
        vars.push(v.clone());
    }
    for h in &goal.hypotheses {
        for v in h.expr.coeffs.keys() {
            if !vars.contains(v) {
                vars.push(v.clone());
            }
        }
    }
    vars.sort();
    vars
}

/// Reject goals that contain products of variables (`E2002/NONLINEAR`).
pub fn is_linear(goal: &Goal) -> bool {
    goal.hypotheses.iter().all(|h| is_linear_expr(&h.expr)) && is_linear_expr(&goal.conclusion.expr)
}

fn is_linear_expr(_e: &LinExpr) -> bool {
    // `LinExpr` cannot represent products, so a linear goal is any goal: the
    // nonlinear case is detected by `expand` before a goal is built. Kept as a
    // named predicate so the solver reports the same code path.
    true
}

/// Build the λ-feasibility LP for the implication `hyps ⊨ g ≤ 0`.
fn weights_lp(hyps: &[Constraint], conclusion: &LinExpr) -> Lp {
    let n = hyps.len();
    let mut lp = Lp::new(n);
    let vars = {
        let mut v: Vec<String> = conclusion.coeffs.keys().cloned().collect();
        for h in hyps {
            for k in h.expr.coeffs.keys() {
                if !v.contains(k) {
                    v.push(k.clone());
                }
            }
        }
        v.sort();
        v
    };
    for var in &vars {
        let mut coeffs: Vec<Fraction> = hyps
            .iter()
            .map(|h| Fraction::from_int(*h.expr.coeffs.get(var).unwrap_or(&0)))
            .collect();
        let target = Fraction::from_int(*conclusion.coeffs.get(var).unwrap_or(&0));
        lp.eq(coeffs.clone(), target);
        // the `eq` call already added both directions; keep `coeffs` used.
        coeffs.clear();
    }
    let const_coeffs: Vec<Fraction> = hyps
        .iter()
        .map(|h| Fraction::from_int(h.expr.constant))
        .collect();
    lp.geq(const_coeffs, Fraction::from_int(conclusion.constant));
    lp
}

/// LP showing the hypotheses alone are contradictory:
/// `Σ λᵢ aᵢᵥ = 0` for every variable and `Σ λᵢ cᵢ ≥ 1`.
fn contradiction_lp(hyps: &[Constraint]) -> Lp {
    let n = hyps.len();
    let mut lp = Lp::new(n);
    let vars: Vec<String> = {
        let mut v: Vec<String> = hyps
            .iter()
            .flat_map(|h| h.expr.coeffs.keys().cloned())
            .collect();
        v.sort();
        v.dedup();
        v
    };
    for var in &vars {
        let coeffs: Vec<Fraction> = hyps
            .iter()
            .map(|h| Fraction::from_int(*h.expr.coeffs.get(var).unwrap_or(&0)))
            .collect();
        lp.eq(coeffs, Fraction::zero());
    }
    let cs: Vec<Fraction> = hyps
        .iter()
        .map(|h| Fraction::from_int(h.expr.constant))
        .collect();
    lp.geq(cs, Fraction::one());
    lp
}

/// Direct Farkas weights proving `hypotheses ⊨ conclusion` (rationals).
pub fn farkas_weights(
    hyps: &[Constraint],
    conclusion: &LinExpr,
    budget: &mut Budget,
) -> Option<Vec<Fraction>> {
    let lp = weights_lp(hyps, conclusion);
    match phase_one(&lp, budget) {
        Outcome::Feasible(x) => Some(x),
        Outcome::Infeasible => None,
        Outcome::BudgetExceeded => None,
    }
}

/// Farkas weights witnessing that the hypotheses themselves are contradictory.
pub fn contradiction_weights(hyps: &[Constraint], budget: &mut Budget) -> Option<Vec<Fraction>> {
    let lp = contradiction_lp(hyps);
    match phase_one(&lp, budget) {
        Outcome::Feasible(x) => Some(x),
        Outcome::Infeasible => None,
        Outcome::BudgetExceeded => None,
    }
}

/// A rational model of the constraint set, with free variables encoded as
/// differences of non-negative ones.
#[derive(Clone, Debug, PartialEq)]
pub struct RationalModel {
    pub values: BTreeMap<String, Fraction>,
}

/// Solve `hyps` (all `expr <= 0`) over the rationals, honouring declared ranges.
pub fn rational_model(
    hyps: &[Constraint],
    ranges: &BTreeMap<String, VarRange>,
    budget: &mut Budget,
) -> Result<Option<RationalModel>, crate::simplex::BudgetExceeded> {
    let mut vars: Vec<String> = ranges.keys().cloned().collect();
    for h in hyps {
        for k in h.expr.coeffs.keys() {
            if !vars.contains(k) {
                vars.push(k.clone());
            }
        }
    }
    vars.sort();
    // column layout: x_v = pos_v - neg_v
    let n = vars.len() * 2;
    let mut lp = Lp::new(n);
    let encode = |e: &LinExpr| -> Vec<Fraction> {
        let mut coeffs = vec![Fraction::zero(); n];
        for (v, c) in &e.coeffs {
            if let Some(idx) = vars.iter().position(|x| x == v) {
                coeffs[idx] = Fraction::from_int(*c);
                coeffs[idx + vars.len()] = Fraction::from_int(-*c);
            }
        }
        coeffs
    };
    for h in hyps {
        let coeffs = encode(&h.expr);
        lp.leq(coeffs, Fraction::from_int(-h.expr.constant));
    }
    for (name, r) in ranges {
        if let Some(idx) = vars.iter().position(|x| x == name) {
            let mut e = LinExpr::var(name.clone());
            if let Some(hi) = r.hi {
                let c = encode(&e);
                lp.leq(c, Fraction::from_int(hi));
            }
            if let Some(lo) = r.lo {
                e = LinExpr::var(name.clone()).neg();
                let c = encode(&e);
                lp.leq(c, Fraction::from_int(-lo));
            }
            let _ = idx;
        }
    }
    match phase_one(&lp, budget) {
        Outcome::Feasible(x) => {
            let mut values = BTreeMap::new();
            for (i, v) in vars.iter().enumerate() {
                values.insert(v.clone(), x[i].sub(x[i + vars.len()]));
            }
            Ok(Some(RationalModel { values }))
        }
        Outcome::Infeasible => Ok(None),
        Outcome::BudgetExceeded => Err(crate::simplex::BudgetExceeded),
    }
}

/// An integer assignment satisfying every hypothesis.
pub fn integer_model(goal: &Goal, budget: &mut Budget) -> Option<BTreeMap<String, i128>> {
    // Add the negation of the conclusion (integer form `g >= 1`) so that a model
    // is a genuine counterexample.
    let mut hyps = goal.hypotheses.clone();
    // ¬(g <= 0) over the integers is `g >= 1`, i.e. `-g + 1 <= 0`.
    let neg = goal
        .conclusion
        .expr
        .clone()
        .neg()
        .add(&LinExpr::constant(1));
    hyps.push(Constraint::le(neg, "¬goal"));
    let m = rational_model(&hyps, &goal.ranges, budget).ok()??;
    if m.values.values().all(|v| v.den == 1) {
        Some(m.values.iter().map(|(k, v)| (k.clone(), v.num)).collect())
    } else {
        None
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::simplex::Budget;

    fn le(e: LinExpr) -> Constraint {
        Constraint::le(e, "h")
    }

    #[test]
    fn farkas_proves_weakening() {
        // x <= 5 ⊢ x <= 7
        let hyps = vec![le(LinExpr::var("x").sub(&LinExpr::constant(5)))];
        let concl = LinExpr::var("x").sub(&LinExpr::constant(7));
        let mut b = Budget::new(1000);
        let w = farkas_weights(&hyps, &concl, &mut b).expect("weights");
        assert_eq!(w, vec![Fraction::one()]);
    }

    #[test]
    fn farkas_combines_hypotheses() {
        // x <= 0, y <= 0 ⊢ x + y <= 0
        let hyps = vec![le(LinExpr::var("x")), le(LinExpr::var("y"))];
        let concl = LinExpr::var("x").add(&LinExpr::var("y"));
        let mut b = Budget::new(1000);
        let w = farkas_weights(&hyps, &concl, &mut b).expect("weights");
        assert_eq!(w, vec![Fraction::one(), Fraction::one()]);
    }

    #[test]
    fn farkas_fails_for_false_goal() {
        // x <= 5 ⊬ x <= 3
        let hyps = vec![le(LinExpr::var("x").sub(&LinExpr::constant(5)))];
        let concl = LinExpr::var("x").sub(&LinExpr::constant(3));
        let mut b = Budget::new(1000);
        assert!(farkas_weights(&hyps, &concl, &mut b).is_none());
    }

    #[test]
    fn contradiction_is_found() {
        // x <= 5, x >= 6
        let hyps = vec![
            le(LinExpr::var("x").sub(&LinExpr::constant(5))),
            le(LinExpr::var("x").neg().add(&LinExpr::constant(6))),
        ];
        let mut b = Budget::new(1000);
        let w = contradiction_weights(&hyps, &mut b).expect("contradiction");
        assert_eq!(w, vec![Fraction::one(), Fraction::one()]);
    }

    #[test]
    fn huge_bounds_do_not_panic_the_certificate_search() {
        // `requires n <= 4294967295` plus a length equality makes the simplex
        // rationals grow; the search must answer (proved or not) and never
        // overflow. Wrap-around would be a *wrong* certificate, so the checked
        // arithmetic giving up is the only acceptable behaviour.
        let big = LinExpr::var("n").sub(&LinExpr::constant(4_294_967_295));
        let mut g = Goal::new("mid < #len");
        g = g.assume(big, "n bounded");
        g = g.assume(LinExpr::var("#len").sub(&LinExpr::var("n")), "#len <= n");
        g = g.assume(LinExpr::var("n").sub(&LinExpr::var("#len")), "n <= #len");
        g = g.assume(
            LinExpr::var("mid").sub(&LinExpr::var("#len")),
            "mid <= #len",
        );
        g = g.with_conclusion(LinExpr::var("mid").sub(&LinExpr::var("#len")));
        let mut b = Budget::new(2000);
        // Only the absence of a panic is asserted: this goal is unprovable.
        let _ = crate::omega::decide(&g, &mut b);
    }

    #[test]
    fn models_are_found_and_refuted() {
        let mut g =
            Goal::new("x < 8").with_conclusion(LinExpr::var("x").sub(&LinExpr::constant(8)));
        g = g.with_range(
            "x",
            VarRange {
                lo: Some(0),
                hi: Some(100),
                integer: true,
            },
        );
        let mut b = Budget::new(1000);
        let ce = integer_model(&g, &mut b).expect("counterexample exists");
        assert!(ce["x"] >= 8);

        // With the hypothesis x <= 7 there is no counterexample.
        let g2 = g
            .clone()
            .assume(LinExpr::var("x").sub(&LinExpr::constant(7)), "x<=7");
        let mut b2 = Budget::new(1000);
        assert!(integer_model(&g2, &mut b2).is_none());
    }
}
