//! Exact rational simplex (Phase I only) — used *solely* to construct
//! certificates. Nothing here is trusted: the TCB re-checks every weight
//! (`lattice_core::cert_check`), so an error in this module can only cost a
//! missed proof, never a wrong acceptance.
//!
//! Determinism: Bland's rule (lowest-index entering variable and lowest-index
//! leaving variable on ties), so identical inputs give identical certificates.
//! `Budget` counts pivot steps, never wall-clock time (SPEC §6.3).

use lattice_core::{Fraction, LinExpr};

/// Deterministic solver budget (`[solver] budget_steps`, §6.3).
#[derive(Clone, Debug)]
pub struct Budget {
    pub limit: u64,
    pub used: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BudgetExceeded;

impl Budget {
    pub fn new(limit: u64) -> Budget {
        Budget { limit, used: 0 }
    }
    pub fn default_budget() -> Budget {
        Budget::new(20_000)
    }
    pub fn step(&mut self) -> Result<(), BudgetExceeded> {
        if self.used >= self.limit {
            Err(BudgetExceeded)
        } else {
            self.used += 1;
            Ok(())
        }
    }
    pub fn remaining(&self) -> u64 {
        self.limit.saturating_sub(self.used)
    }
}

/// `Σ aⱼ xⱼ ≤ b` over non-negative variables `x ≥ 0`.
#[derive(Clone, Debug, Default)]
pub struct Lp {
    pub nvars: usize,
    pub rows: Vec<(Vec<Fraction>, Fraction)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Outcome {
    Feasible(Vec<Fraction>),
    Infeasible,
    BudgetExceeded,
}

impl Lp {
    pub fn new(nvars: usize) -> Lp {
        Lp {
            nvars,
            rows: Vec::new(),
        }
    }
    fn mark_overflow(&mut self) {
        // An invalid denominator is a fail-closed sentinel. phase_one checks
        // every row before doing arithmetic and returns BudgetExceeded.
        self.leq(
            vec![Fraction::zero(); self.nvars],
            Fraction { num: 0, den: 0 },
        );
    }
    pub fn leq(&mut self, coeffs: Vec<Fraction>, rhs: Fraction) {
        debug_assert_eq!(coeffs.len(), self.nvars);
        self.rows.push((coeffs, rhs));
    }
    pub fn eq(&mut self, coeffs: Vec<Fraction>, rhs: Fraction) {
        self.leq(coeffs.clone(), rhs);
        let negated = coeffs
            .iter()
            .map(|c| (*c).checked_neg())
            .collect::<Option<Vec<_>>>();
        let Some(negated) = negated else {
            self.mark_overflow();
            return;
        };
        let Some(negated_rhs) = rhs.checked_neg() else {
            self.mark_overflow();
            return;
        };
        self.leq(negated, negated_rhs);
    }
    pub fn geq(&mut self, coeffs: Vec<Fraction>, rhs: Fraction) {
        let negated = coeffs
            .iter()
            .map(|c| (*c).checked_neg())
            .collect::<Option<Vec<_>>>();
        let Some(negated) = negated else {
            self.mark_overflow();
            return;
        };
        let Some(negated_rhs) = rhs.checked_neg() else {
            self.mark_overflow();
            return;
        };
        self.leq(negated, negated_rhs);
    }
}

/// Phase I simplex: return a feasible point of `lp`, or prove infeasibility.
///
/// Rows are turned into equalities with a slack variable (`≤` gives `+s`,
/// and a negated row gives `-s`), then each row gets an artificial basic
/// variable so the initial basis is the identity. Phase I minimises the sum of
/// artificials; optimum zero means feasible.
pub fn phase_one(lp: &Lp, budget: &mut Budget) -> Outcome {
    if lp.rows.iter().any(|(coeffs, rhs)| {
        !rhs.is_valid() || coeffs.iter().any(|coefficient| !coefficient.is_valid())
    }) {
        return Outcome::BudgetExceeded;
    }
    let m = lp.rows.len();
    let n = lp.nvars;
    if m == 0 {
        return Outcome::Feasible(vec![Fraction::zero(); n]);
    }
    // (coefficients, slack sign, rhs) with rhs >= 0 so the artificials start
    // non-negative.
    let mut rows: Vec<(Vec<Fraction>, i128, Fraction)> = Vec::with_capacity(m);
    for (coeffs, rhs) in &lp.rows {
        if rhs.is_negative() {
            let Some(negated) = coeffs
                .iter()
                .map(|coefficient| coefficient.checked_neg())
                .collect::<Option<Vec<_>>>()
            else {
                return Outcome::BudgetExceeded;
            };
            let Some(negated_rhs) = rhs.checked_neg() else {
                return Outcome::BudgetExceeded;
            };
            rows.push((negated, -1, negated_rhs));
        } else {
            rows.push((coeffs.clone(), 1, *rhs));
        }
    }
    let total = n + 2 * m;
    let mut tab: Vec<Vec<Fraction>> = Vec::with_capacity(m);
    for (i, (coeffs, slack_sign, rhs)) in rows.iter().enumerate() {
        let mut row = vec![Fraction::zero(); total + 1];
        row[..n].copy_from_slice(coeffs);
        row[n + i] = Fraction::from_int(*slack_sign);
        row[n + m + i] = Fraction::one();
        row[total] = *rhs;
        tab.push(row);
    }
    let mut basis: Vec<usize> = (0..m).map(|i| n + m + i).collect();

    loop {
        if budget.step().is_err() {
            return Outcome::BudgetExceeded;
        }
        // Reduced costs: `z_j = c_j - Σ_{i: artificial basic} a_ij`, where the
        // artificial columns carry cost 1.
        let mut z: Vec<Fraction> = (0..total)
            .map(|j| {
                if j >= n + m {
                    Fraction::one()
                } else {
                    Fraction::zero()
                }
            })
            .collect();
        let mut objective = Fraction::zero();
        let mut overflowed = false;
        for (i, row) in tab.iter().enumerate() {
            if basis[i] >= n + m {
                for j in 0..total {
                    match z[j].checked_sub(row[j]) {
                        Some(v) => z[j] = v,
                        None => overflowed = true,
                    }
                }
                match objective.checked_add(row[total]) {
                    Some(v) => objective = v,
                    None => overflowed = true,
                }
            }
        }
        if overflowed {
            // Exact arithmetic left `i128`; no certificate today.
            return Outcome::BudgetExceeded;
        }
        let entering = (0..total).find(|j| z[*j].is_negative());
        match entering {
            Some(entering) => {
                let mut best: Option<(usize, Fraction)> = None;
                for (i, row_i) in tab.iter().enumerate().take(m) {
                    let a = row_i[entering];
                    if a.num > 0 {
                        let ratio = match row_i[total].checked_div(a) {
                            Some(r) => r,
                            // `a` is positive, so a failed checked division
                            // means the exact ratio left the i128 domain.
                            None => return Outcome::BudgetExceeded,
                        };
                        let smaller = match &best {
                            None => true,
                            Some((_, current)) => {
                                let Some(difference) = ratio.checked_sub(*current) else {
                                    return Outcome::BudgetExceeded;
                                };
                                difference.is_negative()
                            }
                        };
                        if smaller {
                            best = Some((i, ratio));
                        }
                    }
                }
                match best {
                    Some((i, _)) => {
                        if !pivot(&mut tab, &mut basis, i, entering) {
                            return Outcome::BudgetExceeded;
                        }
                    }
                    None => {
                        // The Phase I objective is bounded below by zero, so an
                        // unbounded ray means the current point is optimal.
                        if objective.num > 0 {
                            return Outcome::Infeasible;
                        }
                        return feasible_point(&tab, &basis, n, &mut *budget);
                    }
                }
            }
            None => {
                if objective.num > 0 {
                    return Outcome::Infeasible;
                }
                return feasible_point(&tab, &basis, n, &mut *budget);
            }
        }
    }
}

/// Read `x` out of a finished tableau, driving any remaining artificials (all
/// zero-valued at this point) out of the basis first.
fn feasible_point(
    tab: &[Vec<Fraction>],
    basis: &[usize],
    n: usize,
    budget: &mut Budget,
) -> Outcome {
    let mut tab = tab.to_vec();
    let mut basis = basis.to_vec();
    let m = tab.len();
    let total = tab[0].len() - 1;
    for i in 0..m {
        if basis[i] >= n + m {
            if let Some(j) = (0..total)
                .find(|j| *j < n + m && !tab[i][*j].is_zero() && basis.iter().all(|b| b != j))
            {
                if !pivot(&mut tab, &mut basis, i, j) {
                    return Outcome::BudgetExceeded;
                }
            }
        }
    }
    let mut solution = vec![Fraction::zero(); n];
    for (i, b) in basis.iter().enumerate() {
        if *b < n {
            solution[*b] = tab[i][total];
        }
    }
    let _ = budget;
    Outcome::Feasible(solution)
}

/// Gauss-Jordan pivot. Returns `false` when exact rational arithmetic leaves
/// `i128` mid-pivot, in which case the tableau is unusable (and the caller
/// reports "no certificate" rather than a wrapped one).
fn pivot(tab: &mut [Vec<Fraction>], basis: &mut [usize], row: usize, col: usize) -> bool {
    let p = tab[row][col];
    if p.is_zero() {
        return true;
    }
    for x in tab[row].iter_mut() {
        match x.checked_div(p) {
            Some(v) => *x = v,
            None => {
                if !p.is_zero() {
                    // `div` only fails on a zero divisor, which cannot happen
                    // here; treat it as "give up" rather than divide by zero.
                    return false;
                }
            }
        }
    }
    // Keep the pivot and the other rows disjoint so their elements can be
    // iterated together without cloning the pivot row.
    let (before, rest) = tab.split_at_mut(row);
    let (pivot_row, after) = rest.split_first_mut().unwrap();
    for target in before.iter_mut().chain(after.iter_mut()) {
        let f = target[col];
        if f.is_zero() {
            continue;
        }
        for (value, pivot_value) in target[..pivot_row.len()].iter_mut().zip(pivot_row.iter()) {
            let Some(sub) = f.checked_mul(*pivot_value) else {
                return false;
            };
            let Some(v) = value.checked_sub(sub) else {
                return false;
            };
            *value = v;
        }
    }
    basis[row] = col;
    true
}

/// Encode a free integer variable as the difference of two non-negative ones.
pub fn free_vars(e: &LinExpr, vars: &mut Vec<String>) {
    for v in e.coeffs.keys() {
        if !vars.contains(v) {
            vars.push(v.clone());
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_core::Fraction;

    fn f(n: i128) -> Fraction {
        Fraction::from_int(n)
    }

    #[test]
    fn feasible_point() {
        // x <= 4, y <= 3, x + y >= 5  → feasible
        let mut lp = Lp::new(2);
        lp.leq(vec![f(1), f(0)], f(4));
        lp.leq(vec![f(0), f(1)], f(3));
        lp.geq(vec![f(1), f(1)], f(5));
        let mut b = Budget::new(1000);
        match phase_one(&lp, &mut b) {
            Outcome::Feasible(x) => {
                assert!(x[0] <= f(4) && x[1] <= f(3) && x[0].add(x[1]).num >= 5);
            }
            other => panic!("expected feasible, got {other:?}"),
        }
    }

    #[test]
    fn infeasible_system() {
        // x <= 1, x >= 2
        let mut lp = Lp::new(1);
        lp.leq(vec![f(1)], f(1));
        lp.geq(vec![f(1)], f(2));
        let mut b = Budget::new(1000);
        assert_eq!(phase_one(&lp, &mut b), Outcome::Infeasible);
    }

    #[test]
    fn budget_is_deterministic() {
        let mut lp = Lp::new(2);
        lp.leq(vec![f(1), f(1)], f(1));
        let mut b = Budget::new(0);
        assert_eq!(phase_one(&lp, &mut b), Outcome::BudgetExceeded);
        assert_eq!(b.used, 0);
    }

    #[test]
    fn fractional_optimum_is_exact() {
        // 3x <= 1  → x = 1/3
        let mut lp = Lp::new(1);
        lp.leq(vec![f(3)], f(1));
        let mut b = Budget::new(1000);
        match phase_one(&lp, &mut b) {
            Outcome::Feasible(x) => assert_eq!(x[0], Fraction::new(1, 3)),
            other => panic!("expected feasible, got {other:?}"),
        }
    }

    #[test]
    fn overflowing_rows_fail_closed() {
        let mut lp = Lp::new(1);
        lp.geq(vec![f(i128::MIN)], f(1));
        let mut b = Budget::new(1000);
        assert_eq!(phase_one(&lp, &mut b), Outcome::BudgetExceeded);
    }
}
