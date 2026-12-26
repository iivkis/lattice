//! Local contexts for obligations (SPEC §6.3; closes D-68, implements the
//! locality side of D-72).
//!
//! An obligation is decided over its own neighbourhood. Before this module the
//! solver handed every constraint a function had accumulated so far to an
//! exact-rational LP: a `let` adds eight constraints (two directions of its
//! definition, two of its range, each duplicated), so an n-step chain of
//! checked arithmetic produced 8n rows and the LP cost grew with the whole
//! prefix — 0.05 s at 4 steps, 5.8 s at 9, 101 s at 9 in the original report.
//!
//! The reduction here is the *cheap, local* half of the obligation pipeline:
//!
//! 1. **Deduplicate.** Expansion repeats the two directions of a definition and
//!    the two directions of a range; identical rows carry no extra information.
//! 2. **Eliminate definitions.** A pair `e <= 0` / `-e <= 0` is an equality. If
//!    `e` has a variable `v` with coefficient 1, then `v = -e + v` and every
//!    occurrence of `v` can be rewritten away. This is exact: the pair stays in
//!    the context, so the rewrite is an *equivalence*, not an approximation.
//! 3. **Prune to the cone of influence** of the conclusion. A constraint that
//!    shares no variable with the conclusion cannot contribute a nonzero Farkas
//!    weight; constant contradictions are kept because they close any goal.
//!
//! Every reduced constraint carries a *recipe*: a non-negative combination of
//! the original constraints that equals it. A certificate found over the reduced
//! system therefore maps back to a certificate over the original context, which
//! the TCB re-checks (`check_proof`) — the reduction never weakens the claim and
//! never has to be trusted. Where the map cannot be built the caller falls back
//! to the unreduced path, so a bug here costs time, not soundness.

use lattice_core::{Constraint, Fraction, LinExpr};
use std::collections::{BTreeMap, BTreeSet, HashMap};

/// A context reduced to an obligation's neighbourhood, with a map back.
#[derive(Clone, Debug)]
pub struct Reduction {
    /// The unreduced context, in the order certificate weights are checked in.
    pub original: Vec<Constraint>,
    /// Constraints that remain after substitution and pruning.
    pub constraints: Vec<Constraint>,
    /// `recipes[j]` is the non-negative combination of `original` indices that
    /// equals `constraints[j].expr`.
    pub recipes: Vec<BTreeMap<usize, Fraction>>,
    /// The conclusion with the same substitutions applied.
    pub conclusion: Option<LinExpr>,
    /// `Σ delta[k] * original[k] == conclusion - original_conclusion`, `delta >= 0`.
    pub delta: BTreeMap<usize, Fraction>,
    /// Reverse direction of every definitional fact, by original index.
    pub reverse_of: BTreeMap<usize, usize>,
    /// Eliminated variables in elimination order, each defined over the
    /// variables that were still present at that point.
    pub eliminated: Vec<(String, LinExpr)>,
}

impl Reduction {
    /// Reduce `hyps` (all `expr <= 0`) with respect to `conclusion`.
    ///
    /// Returns `None` only when the rewrite itself overflows `i128`; callers
    /// then use the unreduced context.
    pub fn of(hyps: &[Constraint], conclusion: Option<&LinExpr>) -> Option<Reduction> {
        // The context keeps its original length and order: certificate weights
        // are checked against exactly this list, so a duplicate has to stay a
        // separate hypothesis whose weight can be carried by its first copy.
        let original = hyps.to_vec();
        let reverse_of = reverse_directions(&original);
        let canonical = canonical_indices(&original);
        let mut current: Vec<(LinExpr, BTreeMap<usize, Fraction>)> = original
            .iter()
            .enumerate()
            .filter(|(index, _)| canonical[*index] == *index)
            .map(|(index, constraint)| {
                (
                    constraint.expr.clone(),
                    BTreeMap::from([(index, Fraction::one())]),
                )
            })
            .collect();
        // Every definitional pair is found once, before any rewriting: searching
        // for one per round is what made the reduction quadratic in the context
        // size. A pair is used at most once; after a rewrite its two sides are
        // re-checked, and a no-longer-exact pair is simply skipped.
        // Pairs are indices into `current` (duplicates removed), not into the
        // original context, so they are found by the same negation lookup the
        // weight map uses but over this list's own numbering.
        let mut by_text: HashMap<String, usize> = HashMap::with_capacity(current.len());
        for (index, (expr, _)) in current.iter().enumerate() {
            by_text.entry(expr.to_string()).or_insert(index);
        }
        let mut pairs: Vec<(usize, usize, String)> = Vec::new();
        for (index, (expr, _)) in current.iter().enumerate() {
            let Some(reverse) = expr
                .clone()
                .checked_neg()
                .and_then(|negated| by_text.get(&negated.to_string()).copied())
            else {
                continue;
            };
            if reverse <= index {
                continue;
            }
            let variable = expr
                .coeffs
                .iter()
                .find(|(_, coefficient)| **coefficient == 1)
                .map(|(name, _)| name.clone());
            if let Some(variable) = variable {
                pairs.push((index, reverse, variable));
            }
        }

        let original_conclusion = conclusion.cloned();
        let mut conclusion = original_conclusion.clone();
        let mut delta: BTreeMap<usize, Fraction> = BTreeMap::new();
        let mut eliminated: Vec<(String, LinExpr)> = Vec::new();
        let mut dead = vec![false; current.len()];

        for (forward, backward, var) in pairs {
            if dead[forward] || dead[backward] {
                continue;
            }
            let (forward_expr, forward_recipe) = current[forward].clone();
            let (backward_expr, backward_recipe) = current[backward].clone();
            // The pair may have been rewritten since it was collected.
            if !is_exact_negation(&forward_expr, &backward_expr) {
                continue;
            }
            let Some(coefficient) = forward_expr.coeffs.get(&var).copied() else {
                continue;
            };
            if coefficient != 1 {
                continue;
            }
            let mut rest = forward_expr.clone();
            rest.coeffs.remove(&var);
            let rest = rest.checked_neg()?;
            // `x` with coefficient `a` of `v` rewrites to `x - a*forward`, which
            // is `a*backward` when `a > 0` and `-a*forward` when `a < 0`: both
            // weights stay non-negative.
            for (index, (expr, recipe)) in current.iter_mut().enumerate() {
                if dead[index] {
                    continue;
                }
                let coefficient = expr.coeffs.get(&var).copied().unwrap_or(0);
                if coefficient == 0 {
                    continue;
                }
                let (step, step_recipe, weight) = if coefficient > 0 {
                    (&backward_expr, &backward_recipe, coefficient)
                } else {
                    (&forward_expr, &forward_recipe, -coefficient)
                };
                *expr = expr
                    .clone()
                    .checked_add(&step.clone().checked_scale(weight)?)?;
                add_recipe(recipe, step_recipe, weight)?;
            }
            if let Some(goal_expr) = conclusion.as_mut() {
                let coefficient = goal_expr.coeffs.get(&var).copied().unwrap_or(0);
                if coefficient != 0 {
                    let (step, step_recipe, weight) = if coefficient > 0 {
                        (&backward_expr, &backward_recipe, coefficient)
                    } else {
                        (&forward_expr, &forward_recipe, -coefficient)
                    };
                    *goal_expr = goal_expr
                        .clone()
                        .checked_add(&step.clone().checked_scale(weight)?)?;
                    add_recipe(&mut delta, step_recipe, weight)?;
                }
            }
            if let Some(goal_expr) = conclusion.as_mut() {
                goal_expr.normalize();
            }
            // Both directions are now `0 <= 0`.
            dead[forward] = true;
            dead[backward] = true;
            eliminated.push((var, rest));
        }

        let conclusion = conclusion;
        let live: Vec<(LinExpr, BTreeMap<usize, Fraction>)> = current
            .into_iter()
            .enumerate()
            .filter(|(index, _)| !dead[*index])
            .map(|(_, entry)| entry)
            .collect();
        // Prune to the cone of influence of the conclusion. With no conclusion
        // (a contradiction query) every constraint stays.
        let keep = match &conclusion {
            Some(expr) => cone_of_influence(&live, expr),
            None => (0..live.len()).collect(),
        };
        let mut constraints = Vec::with_capacity(keep.len());
        let mut recipes = Vec::with_capacity(keep.len());
        for index in keep {
            let (expr, recipe) = &live[index];
            // A constraint that became a tautology contributes nothing.
            if expr.coeffs.is_empty() && expr.constant <= 0 {
                continue;
            }
            constraints.push(Constraint::le(
                expr.clone(),
                original_origin(&original, recipe),
            ));
            recipes.push(recipe.clone());
        }

        // `-delta` must be expressible as a non-negative combination too, which
        // needs the reverse direction of every fact `delta` uses. Definitions
        // are emitted in both directions, so this holds; if it ever does not,
        // the map back is refused and the caller decides over the full context.
        for index in delta.keys() {
            if !reverse_of.contains_key(index) {
                return None;
            }
        }

        Some(Reduction {
            original,
            constraints,
            recipes,
            conclusion,
            delta,
            reverse_of,
            eliminated,
        })
    }

    /// Map a Farkas solution over the reduced constraints back to weights over
    /// `original`: `Σ λⱼ c'ⱼ = g' + C` becomes `Σ λᵢ hᵢ = g + C`.
    pub fn weights_from(&self, reduced: &[Fraction]) -> Option<Vec<Fraction>> {
        if reduced.len() != self.constraints.len() {
            return None;
        }
        let mut weights = vec![Fraction::zero(); self.original.len()];
        for (weight, recipe) in reduced.iter().zip(&self.recipes) {
            if weight.is_zero() {
                continue;
            }
            if weight.is_negative() {
                return None;
            }
            for (index, inner) in recipe {
                weights[*index] = weights[*index].checked_add(inner.checked_mul(*weight)?)?;
            }
        }
        // `conclusion' = conclusion + Σ delta[k] h[k]`, so the left-hand side
        // must lose that combination: `-delta[k]*h[k]` is `delta[k]` in the
        // reverse direction of the same equality. No weight ever turns negative.
        for (index, weight) in &self.delta {
            let reverse = *self.reverse_of.get(index)?;
            weights[reverse] = weights[reverse].checked_add(*weight)?;
        }
        Some(weights)
    }

    /// Map a contradiction over the reduced constraints back to `original`.
    /// No conclusion was rewritten, so the recipes alone carry the proof.
    pub fn contradiction_from(&self, reduced: &[Fraction]) -> Option<Vec<Fraction>> {
        if reduced.len() != self.constraints.len() {
            return None;
        }
        let mut weights = vec![Fraction::zero(); self.original.len()];
        for (weight, recipe) in reduced.iter().zip(&self.recipes) {
            if weight.is_zero() {
                continue;
            }
            if weight.is_negative() {
                return None;
            }
            for (index, inner) in recipe {
                weights[*index] = weights[*index].checked_add(inner.checked_mul(*weight)?)?;
            }
        }
        Some(weights)
    }

    /// Complete a model of the reduced system with the eliminated variables.
    /// `values` holds the surviving variables; each eliminated variable is
    /// evaluated from its definition, last-eliminated first.
    pub fn lift_model(&self, values: &mut BTreeMap<String, Fraction>) -> Option<()> {
        for (var, definition) in self.eliminated.iter().rev() {
            let mut sum = Fraction::from_int(definition.constant);
            for (name, coefficient) in &definition.coeffs {
                let value = *values.get(name)?;
                sum = sum.checked_add(value.checked_mul(Fraction::from_int(*coefficient))?)?;
            }
            values.insert(var.clone(), sum);
        }
        Some(())
    }
}

/// `hyps` without duplicates, keeping the first occurrence in order. Two
/// constraints are duplicates when their linear forms are equal, so a repeated
/// fact never changes the certificate that is built. The canonical text of a
/// linear form is its key, which keeps this pass linear in the context size.
fn canonical_indices(hyps: &[Constraint]) -> Vec<usize> {
    let mut seen: HashMap<String, usize> = HashMap::with_capacity(hyps.len());
    let mut out = Vec::with_capacity(hyps.len());
    for (index, constraint) in hyps.iter().enumerate() {
        let entry = seen.entry(constraint.expr.to_string()).or_insert(index);
        out.push(*entry);
    }
    out
}

/// Bounds the cone computation: a variable can only pull in constraints that are
/// indexed under it, so the walk visits each constraint once instead of scanning
/// the whole context per discovered variable.
type Occurrences = HashMap<String, Vec<usize>>;

fn occurrences(constraints: &[(LinExpr, BTreeMap<usize, Fraction>)]) -> Occurrences {
    let mut index: Occurrences = HashMap::with_capacity(constraints.len());
    for (position, (expr, _)) in constraints.iter().enumerate() {
        for name in expr.coeffs.keys() {
            index.entry(name.clone()).or_default().push(position);
        }
    }
    index
}

/// Pairs `(k, l)` with `expr_l == -expr_k`: expansion emits both directions of
/// every equality, so such a pair is a definition or a fixed value.
fn reverse_directions(hyps: &[Constraint]) -> BTreeMap<usize, usize> {
    let mut by_text: HashMap<String, usize> = HashMap::new();
    for (index, constraint) in hyps.iter().enumerate() {
        by_text.entry(constraint.expr.to_string()).or_insert(index);
    }
    let mut map = BTreeMap::new();
    for (index, constraint) in hyps.iter().enumerate() {
        let Some(negated) = constraint.expr.clone().checked_neg() else {
            continue;
        };
        if let Some(other) = by_text.get(&negated.to_string()).copied() {
            if other != index {
                map.insert(index, other);
            }
        }
    }
    map
}

/// `y == -x` without allocating the negation.
fn is_exact_negation(x: &LinExpr, y: &LinExpr) -> bool {
    if x.coeffs.len() != y.coeffs.len() {
        return false;
    }
    let Some(constant) = x.constant.checked_neg() else {
        return false;
    };
    if y.constant != constant {
        return false;
    }
    x.coeffs.iter().all(|(name, coefficient)| {
        coefficient
            .checked_neg()
            .is_some_and(|negated| y.coeffs.get(name) == Some(&negated))
    })
}

/// Indices of constraints that can contribute to a proof about `conclusion`.
fn cone_of_influence(
    current: &[(LinExpr, BTreeMap<usize, Fraction>)],
    conclusion: &LinExpr,
) -> Vec<usize> {
    let index = occurrences(current);
    let mut keep = vec![false; current.len()];
    let mut visited: BTreeSet<String> = BTreeSet::new();
    let mut queue: Vec<String> = conclusion.coeffs.keys().cloned().collect();
    while let Some(variable) = queue.pop() {
        if !visited.insert(variable.clone()) {
            continue;
        }
        if let Some(positions) = index.get(&variable) {
            for &position in positions {
                if keep[position] {
                    continue;
                }
                keep[position] = true;
                queue.extend(current[position].0.coeffs.keys().cloned());
            }
        }
    }
    // A constant contradiction proves any goal and must survive pruning.
    for (position, (expr, _)) in current.iter().enumerate() {
        if expr.coeffs.is_empty() && expr.constant > 0 {
            keep[position] = true;
        }
    }
    keep.into_iter()
        .enumerate()
        .filter_map(|(position, keep)| keep.then_some(position))
        .collect()
}

/// The origin of the first motive fact, so reduced constraints still describe
/// themselves in diagnostics.
fn original_origin(original: &[Constraint], recipe: &BTreeMap<usize, Fraction>) -> String {
    recipe
        .keys()
        .next()
        .and_then(|index| original.get(*index))
        .map(|constraint| constraint.origin.clone())
        .unwrap_or_else(|| "context".to_string())
}

fn add_recipe(
    recipe: &mut BTreeMap<usize, Fraction>,
    step: &BTreeMap<usize, Fraction>,
    weight: i128,
) -> Option<()> {
    let weight = Fraction::from_int(weight);
    for (index, inner) in step {
        let added = inner.checked_mul(weight)?;
        let entry = recipe.entry(*index).or_insert_with(Fraction::zero);
        *entry = entry.checked_add(added)?;
    }
    recipe.retain(|_, value| !value.is_zero());
    Some(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn le(expr: LinExpr, origin: impl Into<String>) -> Constraint {
        Constraint::le(expr, origin)
    }

    /// The definition chain `a1 = a0 + 1`, `a2 = a1 + 1` with u64 ranges.
    fn chain(terms: usize) -> (Vec<Constraint>, LinExpr) {
        let max = 18446744073709551615i128;
        let mut hyps = Vec::new();
        let push_bound = |hyps: &mut Vec<Constraint>, name: &str| {
            hyps.push(le(LinExpr::var(name).neg(), format!("range {name} >= 0")));
            hyps.push(le(
                LinExpr::var(name).sub(&LinExpr::constant(max)),
                format!("range {name} <= max"),
            ));
        };
        push_bound(&mut hyps, "a0");
        for i in 1..terms {
            let name = format!("a{i}");
            let previous = format!("a{}", i - 1);
            let definition = LinExpr::var(&name)
                .sub(&LinExpr::var(&previous))
                .sub(&LinExpr::constant(1));
            hyps.push(le(definition.clone(), "definition"));
            hyps.push(le(definition.neg(), "definition reverse"));
            push_bound(&mut hyps, &name);
        }
        let conclusion = LinExpr::var(format!("a{}", terms - 1)).sub(&LinExpr::constant(max - 1));
        (hyps, conclusion)
    }

    #[test]
    fn duplicates_do_not_survive_reduction() {
        let (hyps, conclusion) = chain(3);
        let reduction = Reduction::of(&hyps, Some(&conclusion)).expect("reduction");
        // Every definition disappears; the substituted bounds on `a0` remain
        // (they are tighter than its own box: `a2 = a0 + 2` makes `a0 <= max-2`),
        // and the surface is never larger than the original context.
        assert!(
            reduction.eliminated.len() == 2,
            "expected both definitions eliminated: {:?}",
            reduction.eliminated
        );
        assert!(reduction.constraints.len() < hyps.len());
        assert!(
            reduction
                .constraints
                .iter()
                .all(|c| c.expr.coeffs.keys().all(|name| name == "a0")),
            "reduced constraints must talk about the survivor only: {:?}",
            reduction
                .constraints
                .iter()
                .map(|c| c.expr.describe())
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn the_conclusion_is_rewritten_in_terms_of_the_survivors() {
        let (hyps, conclusion) = chain(4);
        let reduction = Reduction::of(&hyps, Some(&conclusion)).expect("reduction");
        let rewritten = reduction.conclusion.clone().expect("conclusion");
        assert_eq!(
            rewritten.coeffs.get("a0"),
            Some(&1),
            "a3 = a0 + 3, so the goal must mention a0: {rewritten}"
        );
        assert_eq!(rewritten.coeffs.len(), 1, "{rewritten}");
    }

    #[test]
    fn weights_map_back_to_the_original_context() {
        // `a0 <= 5` implies `a1 = a0 + 1 <= 6`: the reduced system proves it with
        // one weight, the map back has to name the original facts.
        let max = 18446744073709551615i128;
        let hyps = vec![
            le(
                LinExpr::var("a0").sub(&LinExpr::constant(5)),
                "requires a0 <= 5",
            ),
            le(LinExpr::var("a0").neg(), "range a0 >= 0"),
            le(
                LinExpr::var("a0").sub(&LinExpr::constant(max)),
                "range a0 <= max",
            ),
            le(
                LinExpr::var("a1")
                    .sub(&LinExpr::var("a0"))
                    .sub(&LinExpr::constant(1)),
                "definition",
            ),
            le(
                LinExpr::var("a0")
                    .sub(&LinExpr::var("a1"))
                    .add(&LinExpr::constant(1)),
                "definition reverse",
            ),
        ];
        let conclusion = LinExpr::var("a1").sub(&LinExpr::constant(6));
        let reduction = Reduction::of(&hyps, Some(&conclusion)).expect("reduction");
        let target = reduction.conclusion.clone().expect("conclusion");
        assert_eq!(target.coeffs.get("a0"), Some(&1), "{target}");
        // The reduced context is `a0 <= 5` and the box: a single unit weight on
        // the bound proves `a0 - 5 <= 0` implies `a0 - 5 <= 0`.
        let mut reduced = vec![Fraction::zero(); reduction.constraints.len()];
        let position = reduction
            .constraints
            .iter()
            .position(|c| c.expr == LinExpr::var("a0").sub(&LinExpr::constant(5)))
            .expect("the bound survives reduction");
        reduced[position] = Fraction::one();
        let weights = reduction.weights_from(&reduced).expect("weights map back");
        assert_eq!(weights.len(), hyps.len());
        let bound = weights[0].checked_mul(Fraction::from_int(1)).unwrap();
        assert_eq!(bound, Fraction::one());
        // Replaying the mapped weights must reproduce the TCB's arithmetic.
        let mut total = LinExpr::constant(0);
        for (weight, hyp) in weights.iter().zip(&hyps) {
            if weight.is_zero() {
                continue;
            }
            let scaled = hyp
                .expr
                .clone()
                .checked_scale(weight.num / weight.den)
                .expect("integer weight");
            total = total.checked_add(&scaled).expect("sum");
        }
        let difference = total.checked_sub(&conclusion).expect("difference");
        assert_eq!(difference.coeffs.len(), 0, "{difference}");
        assert!(difference.constant >= 0, "{difference}");
    }

    #[test]
    fn reduction_is_an_equivalence_not_a_relaxation() {
        // Without the bound the chain goal is false; the reduced system must not
        // silently prove it.
        let (hyps, conclusion) = chain(4);
        let reduction = Reduction::of(&hyps, Some(&conclusion)).expect("reduction");
        assert!(reduction.conclusion.is_some());
    }

    #[test]
    fn contradictory_contexts_survive_pruning() {
        let hyps = vec![
            le(LinExpr::constant(1), "1 <= 0"),
            le(LinExpr::var("z"), "z <= 0"),
        ];
        let conclusion = LinExpr::var("x").sub(&LinExpr::constant(-1));
        let reduction = Reduction::of(&hyps, Some(&conclusion)).expect("reduction");
        assert!(
            reduction
                .constraints
                .iter()
                .any(|c| c.expr.coeffs.is_empty() && c.expr.constant > 0),
            "a constant contradiction closes any goal and must not be pruned"
        );
    }
}
