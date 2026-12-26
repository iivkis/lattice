//! `lia`: Farkas-weight construction over exact rationals, plus LP models used
//! for counterexamples and for branch-and-bound (SPEC §6.3).
//!
//! The certificate format is the one `lattice_core::cert_check` verifies:
//! `Σ λᵢ hᵢ - g` is a non-negative constant (implication), or `Σ λᵢ hᵢ` is a
//! positive constant (the hypotheses are already contradictory).

use crate::context::Reduction;
use crate::simplex::{phase_one, Budget, Lp, Outcome};
use lattice_core::{Constraint, Fraction, Goal, LinExpr, VarRange};
use std::collections::{BTreeMap, BTreeSet};

/// All program variables mentioned by a goal, in deterministic order.
pub fn goal_vars(goal: &Goal) -> Vec<String> {
    let mut vars: Vec<String> = Vec::new();
    for v in goal.conclusion.expr.coeffs.keys() {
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

/// Keep only hypotheses connected to the goal's variables.  A hypothesis in a
/// different connected component cannot contribute a nonzero Farkas weight to
/// an implication about the goal.  Constant contradictions are retained: they
/// can close any goal.  This is only a search optimisation; the returned
/// weights are expanded with zeroes for every omitted hypothesis.
fn relevant_hypothesis_indices(hyps: &[Constraint], conclusion: &LinExpr) -> Vec<usize> {
    let mut variables: BTreeSet<String> = conclusion.coeffs.keys().cloned().collect();
    let mut selected = vec![false; hyps.len()];
    loop {
        let mut changed = false;
        for (index, hypothesis) in hyps.iter().enumerate() {
            if selected[index] {
                continue;
            }
            let touches_goal = hypothesis
                .expr
                .coeffs
                .keys()
                .any(|name| variables.contains(name));
            let constant_contradiction =
                hypothesis.expr.coeffs.is_empty() && hypothesis.expr.constant > 0;
            if touches_goal || constant_contradiction {
                selected[index] = true;
                changed = true;
                variables.extend(hypothesis.expr.coeffs.keys().cloned());
            }
        }
        if !changed {
            break;
        }
    }
    selected
        .into_iter()
        .enumerate()
        .filter_map(|(index, keep)| keep.then_some(index))
        .collect()
}

fn solve_square(mut matrix: Vec<Vec<Fraction>>, mut rhs: Vec<Fraction>) -> Option<Vec<Fraction>> {
    // The number of equations may exceed the number of unknown weights.  A
    // consistent overdetermined system still has a unique certificate; an
    // underdetermined one is left to the LP fallback.
    let rows = matrix.len();
    let columns = matrix.first().map_or(0, Vec::len);
    if rows == 0
        || columns == 0
        || rhs.len() != rows
        || matrix.iter().any(|row| row.len() != columns)
        || columns > rows
    {
        return None;
    }
    for col in 0..columns {
        let pivot = (col..rows).find(|&row| !matrix[row][col].is_zero())?;
        matrix.swap(col, pivot);
        rhs.swap(col, pivot);
        let pivot_value = matrix[col][col];
        for value in matrix[col].iter_mut().skip(col) {
            *value = (*value).checked_div(pivot_value)?;
        }
        rhs[col] = rhs[col].checked_div(pivot_value)?;
        let pivot_row = matrix[col].clone();
        for row in 0..rows {
            if row == col {
                continue;
            }
            let factor = matrix[row][col];
            if factor.is_zero() {
                continue;
            }
            for (value, pivot) in matrix[row]
                .iter_mut()
                .skip(col)
                .zip(pivot_row.iter().skip(col))
            {
                let product = factor.checked_mul(*pivot)?;
                *value = (*value).checked_sub(product)?;
            }
            let product = factor.checked_mul(rhs[col])?;
            rhs[row] = rhs[row].checked_sub(product)?;
        }
    }
    // Any remaining equation must be a tautology after elimination.
    for row in columns..rows {
        if matrix[row].iter().any(|value| !value.is_zero()) || !rhs[row].is_zero() {
            return None;
        }
    }
    Some(rhs[..columns].to_vec())
}

fn try_small_subset(
    hyps: &[Constraint],
    conclusion: &LinExpr,
    subset: &[usize],
) -> Option<Vec<Fraction>> {
    let mut variables: BTreeSet<String> = conclusion.coeffs.keys().cloned().collect();
    for &index in subset {
        variables.extend(hyps[index].expr.coeffs.keys().cloned());
    }
    if subset.len() > variables.len() || variables.len() > 4 {
        return None;
    }
    let variables: Vec<String> = variables.into_iter().collect();
    let mut matrix = Vec::with_capacity(variables.len());
    let mut rhs = Vec::with_capacity(variables.len());
    for variable in &variables {
        let row = subset
            .iter()
            .map(|&index| Fraction::from_int(*hyps[index].expr.coeffs.get(variable).unwrap_or(&0)))
            .collect();
        matrix.push(row);
        rhs.push(Fraction::from_int(
            *conclusion.coeffs.get(variable).unwrap_or(&0),
        ));
    }
    let weights = solve_square(matrix, rhs)?;
    if weights
        .iter()
        .any(|weight| !weight.is_valid() || weight.is_negative())
    {
        return None;
    }
    let mut constant = Fraction::zero();
    for (&index, weight) in subset.iter().zip(&weights) {
        constant = constant
            .checked_add(Fraction::from_int(hyps[index].expr.constant).checked_mul(*weight)?)?;
    }
    if constant
        .checked_sub(Fraction::from_int(conclusion.constant))?
        .num
        < 0
    {
        return None;
    }
    let mut full = vec![Fraction::zero(); hyps.len()];
    for (&index, weight) in subset.iter().zip(weights) {
        full[index] = weight;
    }
    Some(full)
}

fn small_subset_search(
    hyps: &[Constraint],
    conclusion: &LinExpr,
    candidates: &[usize],
    start: usize,
    size: usize,
    chosen: &mut Vec<usize>,
) -> Option<Vec<Fraction>> {
    if chosen.len() == size {
        return try_small_subset(hyps, conclusion, chosen);
    }
    for position in start..candidates.len() {
        chosen.push(candidates[position]);
        if let Some(weights) =
            small_subset_search(hyps, conclusion, candidates, position + 1, size, chosen)
        {
            return Some(weights);
        }
        chosen.pop();
    }
    None
}

/// A bounded exact search for small Farkas proofs.  In particular, it avoids
/// sending a simple three-hypothesis implication through a large simplex
/// tableau merely because the source context contains unrelated facts.
fn small_farkas_weights(hyps: &[Constraint], conclusion: &LinExpr) -> Option<Vec<Fraction>> {
    if hyps.len() > 80 || conclusion.coeffs.len() > 4 {
        return None;
    }
    let mut variables: BTreeSet<String> = conclusion.coeffs.keys().cloned().collect();
    let mut selected = vec![false; hyps.len()];
    // Two expansion rounds are enough for the common form
    // `goal variable -> local equality -> bound on an auxiliary variable`.
    // Do not recursively pull in the whole program context.
    for _ in 0..2 {
        let frontier = variables.clone();
        let mut newly_selected = Vec::new();
        for (index, hypothesis) in hyps.iter().enumerate() {
            if selected[index] {
                continue;
            }
            let touches = hypothesis
                .expr
                .coeffs
                .keys()
                .any(|name| frontier.contains(name));
            let contradiction = hypothesis.expr.coeffs.is_empty() && hypothesis.expr.constant > 0;
            if touches || contradiction {
                selected[index] = true;
                newly_selected.push(index);
            }
        }
        for index in newly_selected {
            variables.extend(hyps[index].expr.coeffs.keys().cloned());
        }
    }
    let candidates: Vec<usize> = selected
        .into_iter()
        .enumerate()
        .filter_map(|(index, keep)| keep.then_some(index))
        // Declared ranges are appended by `Goal::checked_context_constraints`.
        // Try the source-level facts first; the general LP fallback still has
        // every range hypothesis available if a range is needed for the proof.
        .filter(|index| !hyps[*index].origin.starts_with("range "))
        .collect();
    // Try pairs before the general small-subset closure.  A proof often needs
    // one direct fact and one independent type bound (for example
    // `q <= hi-lo-1` and `hi <= u64::MAX`), while the closure also contains
    // many irrelevant range duplicates.  This pass has its own 80-entry bound.
    let goal_variables: BTreeSet<String> = conclusion.coeffs.keys().cloned().collect();
    let pair_candidates: Vec<usize> = (0..hyps.len())
        .filter(|&index| {
            let hypothesis = &hyps[index];
            hypothesis.expr.coeffs.len() <= 1
                || hypothesis
                    .expr
                    .coeffs
                    .keys()
                    .any(|name| goal_variables.contains(name))
                || (hypothesis.expr.coeffs.is_empty() && hypothesis.expr.constant > 0)
        })
        .collect();
    if pair_candidates.len() <= 48 {
        if let Some(weights) =
            small_subset_search(hyps, conclusion, &pair_candidates, 0, 2, &mut Vec::new())
        {
            return Some(weights);
        }
    }
    // The pair pass above is deliberately independent of the general
    // closure's smaller context limit.  Keep that limit for the exponential
    // small-subset search below, rather than weakening it to admit every
    // large context.
    if hyps.len() > 40 {
        return None;
    }
    if candidates.len() > 16 {
        return None;
    }
    for size in 1..=candidates.len().min(4) {
        if let Some(weights) =
            small_subset_search(hyps, conclusion, &candidates, 0, size, &mut Vec::new())
        {
            return Some(weights);
        }
    }
    None
}

/// Direct Farkas weights proving `hypotheses ⊨ conclusion` (rationals).
///
/// The obligation is decided over its own neighbourhood: definitional
/// equalities are substituted away and unrelated facts are pruned first
/// (`context::Reduction`), so the cost follows the goal, not the prefix of the
/// function. Whatever the reduced system proves is mapped back and re-checked by
/// the TCB against the original context.
pub fn farkas_weights(
    hyps: &[Constraint],
    conclusion: &LinExpr,
    budget: &mut Budget,
) -> Option<Vec<Fraction>> {
    match farkas_weights_reduced(hyps, conclusion, budget) {
        ReducedOutcome::Proved(weights) => return Some(weights),
        // The reduced system is equivalent to the context, so `no weights` is a
        // verdict, not a gap: searching the unreduced context cannot change it.
        ReducedOutcome::Refuted => return None,
        ReducedOutcome::NotApplicable => {}
    }
    if let Some(weights) = small_farkas_weights(hyps, conclusion) {
        return Some(weights);
    }
    // The complete search is bounded by the local context (D-72). A context this
    // large is not searched exhaustively: the obligation is reported undecided,
    // which an operational site turns into a checked trap and a contractual site
    // into a rejection naming the site.
    if hyps.len() > MAX_SEARCH_CONTEXT {
        return None;
    }
    farkas_weights_lp(hyps, conclusion, budget)
}

/// Largest context the exhaustive `Farkas` search is allowed to walk. Past this
/// the obligation is reported undecided rather than answered by a search whose
/// cost follows the program prefix (D-68, D-72).
const MAX_SEARCH_CONTEXT: usize = 40;

/// What the reduced attempt concluded.
enum ReducedOutcome {
    Proved(Vec<Fraction>),
    /// The implication does not hold over the reduced (= equivalent) system.
    Refuted,
    /// The reduction did not apply or did not finish.
    NotApplicable,
}

/// Prove the goal over the reduced context and map the certificate back.
fn farkas_weights_reduced(
    hyps: &[Constraint],
    conclusion: &LinExpr,
    budget: &mut Budget,
) -> ReducedOutcome {
    let Some(reduction) = Reduction::of(hyps, Some(conclusion)) else {
        return ReducedOutcome::NotApplicable;
    };
    // Nothing was eliminated or pruned: the ordinary path has the same problem.
    if reduction.constraints.len() >= hyps.len() {
        return ReducedOutcome::NotApplicable;
    }
    let Some(reduced_conclusion) = reduction.conclusion.clone() else {
        return ReducedOutcome::NotApplicable;
    };
    let weights = match small_farkas_weights(&reduction.constraints, &reduced_conclusion) {
        Some(weights) => weights,
        None => match farkas_weights_status(&reduction.constraints, &reduced_conclusion, budget) {
            WeightsOutcome::Weights(weights) => weights,
            // Only an explicit infeasibility is a verdict; an exhausted budget or
            // an exact rational that left `i128` leaves the question open.
            WeightsOutcome::Infeasible => return ReducedOutcome::Refuted,
            WeightsOutcome::Unknown => return ReducedOutcome::NotApplicable,
        },
    };
    match reduction.weights_from(&weights) {
        Some(weights) => ReducedOutcome::Proved(weights),
        None => ReducedOutcome::NotApplicable,
    }
}

/// What the weight LP concluded. `Unknown` (an exhausted budget or an exact
/// rational that left `i128`) is not a verdict: callers may only treat
/// `Infeasible` as "the implication does not hold".
#[derive(Clone, Debug)]
pub enum WeightsOutcome {
    Weights(Vec<Fraction>),
    Infeasible,
    Unknown,
}

fn farkas_weights_lp(
    hyps: &[Constraint],
    conclusion: &LinExpr,
    budget: &mut Budget,
) -> Option<Vec<Fraction>> {
    match farkas_weights_status(hyps, conclusion, budget) {
        WeightsOutcome::Weights(weights) => Some(weights),
        WeightsOutcome::Infeasible | WeightsOutcome::Unknown => None,
    }
}

fn farkas_weights_status(
    hyps: &[Constraint],
    conclusion: &LinExpr,
    budget: &mut Budget,
) -> WeightsOutcome {
    let relevant = relevant_hypothesis_indices(hyps, conclusion);
    if relevant.len() != hyps.len() {
        let subset: Vec<Constraint> = relevant.iter().map(|&index| hyps[index].clone()).collect();
        let outcome = farkas_weights_status(&subset, conclusion, budget);
        let weights = match outcome {
            WeightsOutcome::Weights(weights) => weights,
            other => return other,
        };
        let mut weights_out = vec![Fraction::zero(); hyps.len()];
        for (&index, weight) in relevant.iter().zip(weights) {
            weights_out[index] = weight;
        }
        return WeightsOutcome::Weights(weights_out);
    }
    // Avoid sending trivial, sometimes very large, implications through the
    // simplex tableau. A single hypothesis with a small integer weight is
    // enough when `weight*h - g` is a non-negative constant; the ordinary
    // certificate checker replays exactly this same combination.
    for (index, hypothesis) in hyps.iter().enumerate() {
        for weight in 1i128..=4 {
            let Some(scaled) = hypothesis.expr.clone().checked_scale(weight) else {
                continue;
            };
            let Some(difference) = scaled.checked_sub(conclusion) else {
                continue;
            };
            if difference.coeffs.is_empty() && difference.constant >= 0 {
                let mut weights = vec![Fraction::zero(); hyps.len()];
                weights[index] = Fraction::from_int(weight);
                return WeightsOutcome::Weights(weights);
            }
        }
    }
    let lp = weights_lp(hyps, conclusion);
    match phase_one(&lp, budget) {
        Outcome::Feasible(x) => WeightsOutcome::Weights(x),
        Outcome::Infeasible => WeightsOutcome::Infeasible,
        Outcome::BudgetExceeded => WeightsOutcome::Unknown,
    }
}

/// Farkas weights witnessing that the hypotheses themselves are contradictory.
pub fn contradiction_weights(hyps: &[Constraint], budget: &mut Budget) -> Option<Vec<Fraction>> {
    // A contradiction is a property of the context alone, so the reduction
    // keeps every fact (no cone pruning) and only removes definitions and
    // duplicates before the tableau is built.
    if let Some(reduction) = Reduction::of(hyps, None) {
        if reduction.constraints.len() < hyps.len() {
            let lp = contradiction_lp(&reduction.constraints);
            match phase_one(&lp, budget) {
                Outcome::Feasible(x) => {
                    if let Some(weights) = reduction.contradiction_from(&x) {
                        return Some(weights);
                    }
                }
                // The reduced system is equivalent, so "no contradiction" is a
                // verdict: repeating the work on the unreduced context would
                // rebuild a larger tableau for the same answer.
                Outcome::Infeasible => return None,
                Outcome::BudgetExceeded => {}
            }
        }
    }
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
///
/// The system is reduced to the goal's neighbourhood first (definitions
/// substituted away, duplicates dropped), so the tableau is sized by the local
/// problem rather than by everything the function has asserted so far. The
/// reduction is an equivalence, so feasibility answers are unchanged, and the
/// model is completed back to the eliminated variables before it is returned.
pub fn rational_model(
    hyps: &[Constraint],
    ranges: &BTreeMap<String, VarRange>,
    budget: &mut Budget,
) -> Result<Option<RationalModel>, crate::simplex::BudgetExceeded> {
    let mut all = hyps.to_vec();
    for (name, r) in ranges {
        if let Some(hi) = r.hi {
            all.push(Constraint::le(
                LinExpr::var(name.clone()).sub(&LinExpr::constant(hi)),
                format!("range {name} <= {hi}"),
            ));
        }
        if let Some(lo) = r.lo {
            all.push(Constraint::le(
                LinExpr::var(name.clone()).neg().add(&LinExpr::constant(lo)),
                format!("range {name} >= {lo}"),
            ));
        }
    }
    let mut survivors: Vec<String> = ranges.keys().cloned().collect();
    for constraint in &all {
        for name in constraint.expr.coeffs.keys() {
            if !survivors.contains(name) {
                survivors.push(name.clone());
            }
        }
    }
    survivors.sort();
    let n = survivors.len() * 2;
    let mut lp = Lp::new(n);
    let encode = |e: &LinExpr| -> Option<Vec<Fraction>> {
        let mut coeffs = vec![Fraction::zero(); n];
        for (v, c) in &e.coeffs {
            if let Some(idx) = survivors.iter().position(|x| x == v) {
                coeffs[idx] = Fraction::from_int(*c);
                coeffs[idx + survivors.len()] = Fraction::from_int(*c).checked_neg()?;
            }
        }
        Some(coeffs)
    };
    for constraint in &all {
        let Some(coeffs) = encode(&constraint.expr) else {
            return Err(crate::simplex::BudgetExceeded);
        };
        let Some(rhs) = Fraction::from_int(constraint.expr.constant).checked_neg() else {
            return Err(crate::simplex::BudgetExceeded);
        };
        lp.leq(coeffs, rhs);
    }
    match phase_one(&lp, budget) {
        Outcome::Feasible(x) => {
            let mut values = BTreeMap::new();
            for (i, v) in survivors.iter().enumerate() {
                let Some(value) = x[i].checked_sub(x[i + survivors.len()]) else {
                    return Err(crate::simplex::BudgetExceeded);
                };
                values.insert(v.clone(), value);
            }
            shrink_towards_zero(&mut values, &all);
            Ok(Some(RationalModel { values }))
        }
        Outcome::Infeasible => Ok(None),
        Outcome::BudgetExceeded => Err(crate::simplex::BudgetExceeded),
    }
}

/// Move a satisfying point towards the origin while it keeps satisfying every
/// constraint. Certificates are unaffected — only the counterexample a reader
/// sees — and `i = 0, n = 1` is a far better explanation than the arbitrary
/// vertex the tableau happens to return.
fn shrink_towards_zero(values: &mut BTreeMap<String, Fraction>, constraints: &[Constraint]) {
    if !satisfies(constraints, values) {
        return;
    }
    let names: Vec<String> = values.keys().cloned().collect();
    for name in names {
        let Some(start) = values.get(&name).copied() else {
            continue;
        };
        if start.is_zero() {
            continue;
        }
        let mut best = start;
        let mut candidate = start;
        for _ in 0..24 {
            let Some(next) = candidate.checked_div(Fraction::from_int(2)) else {
                break;
            };
            if next.is_zero() || next.is_negative() != start.is_negative() {
                break;
            }
            values.insert(name.clone(), next);
            if satisfies(constraints, values) {
                best = next;
                candidate = next;
            } else {
                break;
            }
        }
        values.insert(name, best);
    }
}

/// Does the point satisfy every constraint (`expr <= 0`)?
fn satisfies(constraints: &[Constraint], values: &BTreeMap<String, Fraction>) -> bool {
    for constraint in constraints {
        let mut total = Fraction::from_int(constraint.expr.constant);
        for (name, coefficient) in &constraint.expr.coeffs {
            let Some(value) = values.get(name).copied() else {
                return false;
            };
            match value
                .checked_mul(Fraction::from_int(*coefficient))
                .and_then(|term| total.checked_add(term))
            {
                Some(next) => total = next,
                None => return false,
            }
        }
        if total.num > 0 {
            return false;
        }
    }
    true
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
        .checked_neg()
        .and_then(|expr| expr.checked_add(&LinExpr::constant(1)))?;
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
    fn overdetermined_farkas_combination_is_exact() {
        // x + q <= 0 and y - q <= 0 imply x + y <= 0.  There are
        // three variables but only two certificate weights, so this pins the
        // consistent overdetermined solve used by the pair pass.
        let hyps = vec![
            le(LinExpr::var("x").add(&LinExpr::var("q"))),
            le(LinExpr::var("y").sub(&LinExpr::var("q"))),
        ];
        let conclusion = LinExpr::var("x").add(&LinExpr::var("y"));
        let weights = try_small_subset(&hyps, &conclusion, &[0, 1]).expect("Farkas weights");
        assert_eq!(weights, vec![Fraction::one(), Fraction::one()]);
    }

    #[test]
    fn range_facts_do_not_crowd_out_a_source_farkas_certificate() {
        let max = i128::from(u64::MAX);
        let first = "#field(#v0, 0)";
        let second = "#field(#v0, 1)";
        let mut hyps = Vec::new();
        for name in ["a", "b", first, second] {
            hyps.push(Constraint::le(
                LinExpr::var(name).neg(),
                format!("range {name} >= 0"),
            ));
            hyps.push(Constraint::le(
                LinExpr::var(name).sub(&LinExpr::constant(max)),
                format!("range {name} <= {max}"),
            ));
        }
        for (field, source, value) in [(first, "a", 1), (second, "b", 2)] {
            hyps.push(Constraint::le(
                LinExpr::var(field).sub(&LinExpr::var(source)),
                "field <= source",
            ));
            hyps.push(Constraint::le(
                LinExpr::var(source).sub(&LinExpr::var(field)),
                "source <= field",
            ));
            hyps.push(Constraint::le(
                LinExpr::var(field).sub(&LinExpr::constant(value)),
                "field <= value",
            ));
            hyps.push(Constraint::le(
                LinExpr::constant(value).sub(&LinExpr::var(field)),
                "value <= field",
            ));
        }
        let conclusion = LinExpr::var("a")
            .checked_scale(2)
            .unwrap()
            .checked_add(&LinExpr::var("b"))
            .unwrap()
            .checked_sub(&LinExpr::constant(max))
            .unwrap();
        let mut budget = Budget::new(1);
        let weights = farkas_weights(&hyps, &conclusion, &mut budget)
            .expect("the source certificate should not need the simplex fallback");
        assert_eq!(weights.len(), hyps.len());
        assert_eq!(budget.used, 0);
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
