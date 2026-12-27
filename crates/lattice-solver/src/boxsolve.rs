//! The box fragment: exact decision for contexts whose facts are per-variable
//! bounds (D-68, D-72).
//!
//! Checked arithmetic over container lengths produces exactly this shape: a few
//! values defined from each other, a `u64` range for each, and a goal asking
//! whether a linear form stays inside the type. Deciding that with the
//! exact-rational simplex is both slow and lossy: the tableau's intermediate
//! numerators are products of `u64`-scale constants, which overflow `i128`, and
//! an overflow is reported as "no budget left" rather than as an answer.
//!
//! Over a box the question has a closed form. The maximum of `Σ aᵢxᵢ + c` is
//! `Σ aᵢbᵢ + c` where `bᵢ` is the bound the sign of `aᵢ` selects, so:
//!
//! - **proved** when that maximum is `≤ 0`; the maximising assignment is a
//!   Farkas combination with one weight per variable, which the TCB replays like
//!   any other certificate;
//! - **refuted** when it is `> 0`; the maximiser is then a genuine integer
//!   counterexample, because every constraint is a per-variable bound.
//!
//! Both answers cost `O(size of the context)` and use only addition,
//! multiplication by a coefficient, and comparison — no product of two
//! `u64`-scale constants, so no overflow and no waiting. A context that is not a
//! box (a relation between two variables, a variable with no bound) is left to
//! the general solver, which is where relational reasoning belongs.

use crate::context::Reduction;
use lattice_core::{Constraint, Fraction, LinExpr};
use std::collections::BTreeMap;

/// One variable's bound, with the reduced constraint that carries it.
#[derive(Clone, Copy, Debug)]
struct Bound {
    value: i128,
    /// The `k` of `k*x + c <= 0`, so `a` units of `x` are `a/k` units of the row.
    divisor: i128,
    /// Index into `Reduction::constraints`.
    constraint: usize,
    /// The integer bound is the constraint's exact rational bound, so `a/k`
    /// units of the row give exactly `a` units of `x`. A rounded bound (an
    /// integer gap) needs branching over the integers and is left to the search.
    exact: bool,
}

/// What the box analysis concluded.
pub enum BoxOutcome {
    /// A certificate: weights over the *original* context, ready for the TCB.
    Proved(Vec<Fraction>),
    /// A model that satisfies every hypothesis and violates the conclusion.
    Refuted(BTreeMap<String, i128>),
    /// Not a box, or the arithmetic left `i128`.
    Undecided,
}

/// Decide `Σ aᵢxᵢ + c <= 0` over a context of per-variable bounds.
pub fn decide_box(hyps: &[Constraint], conclusion: &LinExpr) -> BoxOutcome {
    let Some(reduction) = Reduction::of(hyps, Some(conclusion)) else {
        return BoxOutcome::Undecided;
    };
    let Some(goal) = reduction.conclusion.clone() else {
        return BoxOutcome::Undecided;
    };
    let Some(system) = collect_box(&reduction.constraints) else {
        return BoxOutcome::Undecided;
    };

    // Maximise the goal over the box, keeping the constraint that carried each
    // chosen bound so the proof can name it.
    let mut maximum = goal.constant;
    let mut chosen: BTreeMap<String, Bound> = BTreeMap::new();
    for (variable, coefficient) in &goal.coeffs {
        let bound = if *coefficient > 0 {
            system.hi(variable)
        } else {
            system.lo(variable)
        };
        // An unbounded variable makes the maximum infinite: not a box decision.
        let Some(bound) = bound else {
            return BoxOutcome::Undecided;
        };
        let Some(term) = coefficient.checked_mul(bound.value) else {
            return BoxOutcome::Undecided;
        };
        let Some(total) = maximum.checked_add(term) else {
            return BoxOutcome::Undecided;
        };
        maximum = total;
        chosen.insert(variable.clone(), bound);
    }

    if maximum > 0 {
        // Every constraint is a per-variable bound, so any assignment inside the
        // box is feasible. Report a *small* violation rather than the maximiser:
        // a diagnostic that says `i = 0, n = 1` is worth more than one that says
        // `i = 4294967294`, and both are honest counterexamples.
        let mut model = small_violation(&goal, &system).unwrap_or_else(|| {
            let mut model: BTreeMap<String, Fraction> = BTreeMap::new();
            for (variable, bound) in &chosen {
                model.insert(variable.clone(), Fraction::from_int(bound.value));
            }
            for (variable, value) in system.entries() {
                model
                    .entry(variable.clone())
                    .or_insert(Fraction::from_int(value));
            }
            model
        });
        // The model is stated over the reduced variables; the eliminated ones
        // get their value from the definition that removed them.
        reduction.lift_model(&mut model);
        let mut integers: BTreeMap<String, i128> = BTreeMap::new();
        for (variable, value) in model {
            if value.den != 1 {
                return BoxOutcome::Undecided;
            }
            integers.insert(variable, value.num);
        }
        return BoxOutcome::Refuted(integers);
    }

    // One weight per variable: `a` units of `x` cost `a/k` units of
    // `k*x + c <= 0`, and the remaining constant is `-maximum >= 0`.
    let mut reduced = vec![Fraction::zero(); reduction.constraints.len()];
    for (variable, coefficient) in &goal.coeffs {
        let Some(bound) = chosen.get(variable) else {
            return BoxOutcome::Undecided;
        };
        if bound.divisor <= 0 || !bound.exact {
            return BoxOutcome::Undecided;
        }
        let magnitude = coefficient.unsigned_abs();
        if magnitude > i128::MAX as u128 {
            return BoxOutcome::Undecided;
        }
        let Some(weight) = Fraction::try_new(magnitude as i128, bound.divisor) else {
            return BoxOutcome::Undecided;
        };
        let Some(next) = reduced[bound.constraint].checked_add(weight) else {
            return BoxOutcome::Undecided;
        };
        reduced[bound.constraint] = next;
    }
    match reduction.weights_from(&reduced) {
        Some(weights) => BoxOutcome::Proved(weights),
        None => BoxOutcome::Undecided,
    }
}

/// The smallest point of the box that violates `goal`, starting from the lower
/// corner and raising one variable just far enough — the counterexample a reader
/// can check by hand.
fn small_violation(goal: &LinExpr, system: &BoxSystem) -> Option<BTreeMap<String, Fraction>> {
    let mut model: BTreeMap<String, Fraction> = BTreeMap::new();
    for (variable, bound) in &system.lower {
        model.insert(variable.clone(), Fraction::from_int(bound.value));
    }
    for (variable, bound) in &system.upper {
        model.entry(variable.clone()).or_insert_with(|| {
            // No lower bound: stay as close to zero as the box allows.
            Fraction::from_int(if bound.value < 0 { bound.value } else { 0 })
        });
    }
    for variable in goal.coeffs.keys() {
        model.entry(variable.clone()).or_insert_with(Fraction::zero);
    }
    let value = evaluate(goal, &model)?;
    if value.num > 0 {
        return Some(model);
    }
    // `need` more units of the goal, spent on whichever variable moves least.
    let need = Fraction::from_int(1).checked_sub(value)?;
    if need.num <= 0 {
        return Some(model);
    }
    let mut best: Option<(String, i128)> = None;
    for (variable, coefficient) in &goal.coeffs {
        let current = model.get(variable)?.num;
        let step = if *coefficient > 0 {
            let room = system.hi(variable).map_or(0, |bound| bound.value - current);
            let delta = need.num.div_euclid(need.den.checked_mul(*coefficient)?);
            let delta = if need.num.rem_euclid(need.den.checked_mul(*coefficient)?) == 0 {
                delta
            } else {
                delta.checked_add(1)?
            };
            if room <= 0 {
                continue;
            }
            delta.min(room)
        } else {
            let magnitude = coefficient.checked_neg()?;
            let room = system.lo(variable).map_or(0, |bound| current - bound.value);
            let delta = need.num.div_euclid(need.den.checked_mul(magnitude)?);
            let delta = if need.num.rem_euclid(need.den.checked_mul(magnitude)?) == 0 {
                delta
            } else {
                delta.checked_add(1)?
            };
            if room <= 0 {
                continue;
            }
            delta.min(room)
        };
        if step <= 0 {
            continue;
        }
        if best.as_ref().is_none_or(|(_, smallest)| step < *smallest) {
            best = Some((variable.clone(), step));
        }
    }
    let (variable, step) = best?;
    let coefficient = *goal.coeffs.get(&variable)?;
    let current = model.get(&variable)?.num;
    let target = if coefficient > 0 {
        current.checked_add(step)?
    } else {
        current.checked_sub(step)?
    };
    model.insert(variable, Fraction::from_int(target));
    let value = evaluate(goal, &model)?;
    (value.num > 0).then_some(model)
}

/// The goal's value at a rational point.
fn evaluate(goal: &LinExpr, model: &BTreeMap<String, Fraction>) -> Option<Fraction> {
    let mut total = Fraction::from_int(goal.constant);
    for (variable, coefficient) in &goal.coeffs {
        let value = *model.get(variable)?;
        total = total.checked_add(value.checked_mul(Fraction::from_int(*coefficient))?)?;
    }
    Some(total)
}

/// Per-variable bounds collected from a context that turned out to be a box.
#[derive(Default)]
struct BoxSystem {
    upper: BTreeMap<String, Bound>,
    lower: BTreeMap<String, Bound>,
}

impl BoxSystem {
    fn hi(&self, variable: &str) -> Option<Bound> {
        self.upper.get(variable).copied()
    }
    fn lo(&self, variable: &str) -> Option<Bound> {
        self.lower.get(variable).copied()
    }
    /// Any point of every box: the lower bound when there is one, else the upper.
    fn entries(&self) -> Vec<(&String, i128)> {
        let mut out = Vec::new();
        for (variable, bound) in &self.lower {
            out.push((variable, bound.value));
        }
        for (variable, bound) in &self.upper {
            if !self.lower.contains_key(variable) {
                out.push((variable, bound.value));
            }
        }
        out
    }
}

/// The per-variable bounds of a context, or `None` when some constraint relates
/// two variables.
fn collect_box(constraints: &[Constraint]) -> Option<BoxSystem> {
    let mut system = BoxSystem::default();
    for (index, constraint) in constraints.iter().enumerate() {
        let expr = &constraint.expr;
        let (variable, coefficient) = match expr.coeffs.len() {
            0 => continue,
            1 => {
                let (variable, coefficient) = expr.coeffs.iter().next()?;
                (variable.clone(), *coefficient)
            }
            _ => return None,
        };
        if coefficient > 0 {
            // k*x + c <= 0  =>  x <= floor(-c/k)
            let negated = expr.constant.checked_neg()?;
            let value = negated.div_euclid(coefficient);
            let candidate = Bound {
                value,
                divisor: coefficient,
                constraint: index,
                exact: negated.rem_euclid(coefficient) == 0,
            };
            let entry = system.upper.entry(variable).or_insert(candidate);
            if candidate.value < entry.value {
                *entry = candidate;
            }
        } else {
            // -k*x + c <= 0 with k = -coefficient  =>  x >= ceil(c/k)
            let k = coefficient.checked_neg()?;
            // ceil(c/k) = -floor(-c/k)
            let negated = expr.constant.checked_neg()?;
            let value = negated.div_euclid(k).checked_neg()?;
            let candidate = Bound {
                value,
                divisor: k,
                constraint: index,
                exact: negated.rem_euclid(k) == 0,
            };
            let entry = system.lower.entry(variable).or_insert(candidate);
            if candidate.value > entry.value {
                *entry = candidate;
            }
        }
    }
    Some(system)
}

#[cfg(test)]
mod tests {
    use super::*;

    const MAX: i128 = u64::MAX as i128;

    fn le(expr: LinExpr, origin: &str) -> Constraint {
        Constraint::le(expr, origin)
    }

    /// `a1 = a0 + 1` with `u64` ranges, and a goal about `a1`.
    fn chain(terms: usize) -> (Vec<Constraint>, LinExpr) {
        let mut hyps = Vec::new();
        hyps.push(le(LinExpr::var("a0").neg(), "range a0 >= 0"));
        hyps.push(le(
            LinExpr::var("a0").sub(&LinExpr::constant(MAX)),
            "range a0 <= max",
        ));
        for i in 1..terms {
            let name = format!("a{i}");
            let previous = format!("a{}", i - 1);
            let definition = LinExpr::var(&name)
                .sub(&LinExpr::var(&previous))
                .sub(&LinExpr::constant(1));
            hyps.push(le(definition.clone(), "definition"));
            hyps.push(le(definition.neg(), "definition reverse"));
            hyps.push(le(LinExpr::var(&name).neg(), "range >= 0"));
            hyps.push(le(
                LinExpr::var(&name).sub(&LinExpr::constant(MAX)),
                "range <= max",
            ));
        }
        let conclusion = LinExpr::var(format!("a{}", terms - 1)).sub(&LinExpr::constant(MAX - 1));
        (hyps, conclusion)
    }

    #[test]
    fn the_chain_goal_is_refuted_with_an_integer_point() {
        let (hyps, conclusion) = chain(6);
        match decide_box(&hyps, &conclusion) {
            BoxOutcome::Refuted(model) => {
                // `a5 = max` is exactly the point where `a5 + 1` overflows, and the
                // substituted chain bounds push `a0` down by five to reach it.
                assert_eq!(model.get("a5"), Some(&MAX), "the maximiser overflows");
            }
            _ => panic!("`a5 + 1` is not bounded by `max - 1`"),
        }
    }

    #[test]
    fn a_tight_bound_turns_the_same_chain_into_a_proof() {
        let (mut hyps, conclusion) = chain(6);
        // `a0 <= max - 6` makes `a5 + 1 = a0 + 6 <= max`.
        hyps.push(le(
            LinExpr::var("a0").sub(&LinExpr::constant(MAX - 6)),
            "requires a0 <= max - 6",
        ));
        match decide_box(&hyps, &conclusion) {
            BoxOutcome::Proved(weights) => {
                assert_eq!(weights.len(), hyps.len());
                assert!(weights.iter().any(|w| !w.is_zero()));
            }
            _ => panic!("a bound that implies the goal must be proved, not searched"),
        }
    }

    #[test]
    fn a_relation_between_two_variables_is_not_a_box() {
        let hyps = vec![
            le(LinExpr::var("x").sub(&LinExpr::var("y")), "x <= y"),
            le(LinExpr::var("y").sub(&LinExpr::constant(4)), "y <= 4"),
        ];
        // Nothing to decide here: the fragment declines instead of guessing.
        assert!(matches!(
            decide_box(&hyps, &LinExpr::var("x").sub(&LinExpr::constant(9))),
            BoxOutcome::Undecided
        ));
    }

    #[test]
    fn an_integer_gap_is_left_to_the_search() {
        // `2x <= 1` bounds `x` by `0` over the integers, but not over the
        // rationals; a box certificate built from the rounded bound would be
        // invalid, so the fragment must decline.
        let hyps = vec![le(
            LinExpr::var("x").scale(2).sub(&LinExpr::constant(1)),
            "2x <= 1",
        )];
        assert!(matches!(
            decide_box(&hyps, &LinExpr::var("x")),
            BoxOutcome::Undecided
        ));
    }

    #[test]
    fn an_unbounded_variable_is_not_decided() {
        let hyps = vec![le(LinExpr::var("y").neg(), "y >= 0")];
        assert!(matches!(
            decide_box(&hyps, &LinExpr::var("x").neg()),
            BoxOutcome::Undecided
        ));
    }
}
