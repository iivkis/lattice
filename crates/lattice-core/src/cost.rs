//! Cost algebra: `(time, work, mem)` in the PRAM sense (SPEC §4.7), `Iter_*`
//! facts, fold/recursion progress, and the `CostMonotone` certificate.
//!
//! Declared bounds and propagated bounds are multivariate polynomials with
//! non-negative integer variables. `declared >= inferred` is discharged by
//! expanding `declared - inferred` and checking that every coefficient is
//! non-negative — a sufficient condition that is checkable in linear time and
//! is exactly what the `CostMonotone` certificate records.

use lattice_ast::core::Decay;
use std::collections::BTreeMap;
use std::fmt;

/// `x^2 * y` etc.: variable → exponent.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug, Default)]
pub struct Monomial(pub BTreeMap<String, u32>);

impl Monomial {
    pub fn one() -> Monomial {
        Monomial(BTreeMap::new())
    }
    pub fn var(name: impl Into<String>) -> Monomial {
        let mut m = BTreeMap::new();
        m.insert(name.into(), 1);
        Monomial(m)
    }
    pub fn mul(&self, o: &Monomial) -> Monomial {
        let mut m = self.0.clone();
        for (k, v) in &o.0 {
            *m.entry(k.clone()).or_insert(0) += *v;
        }
        Monomial(m)
    }
    pub fn checked_mul(&self, o: &Monomial) -> Option<Monomial> {
        let mut m = self.0.clone();
        for (k, v) in &o.0 {
            let old = m.get(k).copied().unwrap_or(0);
            m.insert(k.clone(), old.checked_add(*v)?);
        }
        Some(Monomial(m))
    }
    pub fn describe(&self) -> String {
        if self.0.is_empty() {
            return "1".into();
        }
        self.0
            .iter()
            .map(|(k, v)| {
                if *v == 1 {
                    k.clone()
                } else {
                    format!("{k}^{v}")
                }
            })
            .collect::<Vec<_>>()
            .join("*")
    }
}

#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Poly {
    pub terms: BTreeMap<Monomial, i128>,
}

impl Poly {
    pub fn zero() -> Poly {
        Poly::default()
    }
    pub fn constant(c: i128) -> Poly {
        let mut terms = BTreeMap::new();
        if c != 0 {
            terms.insert(Monomial::one(), c);
        }
        Poly { terms }
    }
    pub fn var(name: impl Into<String>) -> Poly {
        let mut terms = BTreeMap::new();
        terms.insert(Monomial::var(name), 1);
        Poly { terms }
    }
    #[allow(clippy::should_implement_trait)] // takes &Poly; not the std operator signature
    pub fn add(mut self, o: &Poly) -> Poly {
        for (m, c) in &o.terms {
            *self.terms.entry(m.clone()).or_insert(0) += *c;
        }
        self.normalize();
        self
    }
    #[allow(clippy::should_implement_trait)]
    pub fn sub(mut self, o: &Poly) -> Poly {
        for (m, c) in &o.terms {
            *self.terms.entry(m.clone()).or_insert(0) -= *c;
        }
        self.normalize();
        self
    }
    #[allow(clippy::should_implement_trait)]
    pub fn mul(mut self, o: &Poly) -> Poly {
        let mut out: BTreeMap<Monomial, i128> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &o.terms {
                *out.entry(m1.mul(m2)).or_insert(0) += c1 * c2;
            }
        }
        self.terms = out;
        self.normalize();
        self
    }
    pub fn scale(mut self, k: i128) -> Poly {
        for c in self.terms.values_mut() {
            *c *= k;
        }
        self.normalize();
        self
    }
    pub fn checked_add(mut self, o: &Poly) -> Option<Poly> {
        for (m, c) in &o.terms {
            let old = self.terms.get(m).copied().unwrap_or(0);
            self.terms.insert(m.clone(), old.checked_add(*c)?);
        }
        self.normalize();
        Some(self)
    }
    pub fn checked_mul(self, o: &Poly) -> Option<Poly> {
        let mut out: BTreeMap<Monomial, i128> = BTreeMap::new();
        for (m1, c1) in &self.terms {
            for (m2, c2) in &o.terms {
                let m = m1.checked_mul(m2)?;
                let old = out.get(&m).copied().unwrap_or(0);
                let coefficient = c1.checked_mul(*c2)?;
                out.insert(m, old.checked_add(coefficient)?);
            }
        }
        let mut out = Poly { terms: out };
        out.normalize();
        Some(out)
    }
    pub fn checked_scale(mut self, k: i128) -> Option<Poly> {
        for c in self.terms.values_mut() {
            *c = c.checked_mul(k)?;
        }
        self.normalize();
        Some(self)
    }
    pub fn normalize(&mut self) {
        self.terms.retain(|_, c| *c != 0);
    }
    pub fn is_zero(&self) -> bool {
        self.terms.is_empty()
    }
    pub fn is_constant(&self) -> bool {
        self.terms.keys().all(|m| m.0.is_empty())
    }
    pub fn as_constant(&self) -> Option<i128> {
        if self.terms.is_empty() {
            Some(0)
        } else if self.is_constant() {
            self.terms.values().next().copied()
        } else {
            None
        }
    }
    pub fn vars(&self) -> Vec<String> {
        let mut v: Vec<String> = self
            .terms
            .keys()
            .flat_map(|m| m.0.keys().cloned())
            .collect();
        v.sort();
        v.dedup();
        v
    }
    pub fn substitute(&self, var: &str, with: &Poly) -> Poly {
        let mut out = Poly::zero();
        for (m, c) in &self.terms {
            let mut term = Poly::constant(*c);
            for (v, e) in &m.0 {
                for _ in 0..*e {
                    if v == var {
                        term = term.mul(with);
                    } else {
                        term = term.mul(&Poly::var(v.clone()));
                    }
                }
            }
            out = out.add(&term);
        }
        out
    }
}

impl fmt::Display for Poly {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.terms.is_empty() {
            return write!(f, "0");
        }
        let mut first = true;
        for (m, c) in &self.terms {
            if !first {
                write!(f, " + ")?;
            }
            write!(f, "{}*{}", c, m.describe())?;
            first = false;
        }
        Ok(())
    }
}

/// A cost triple. `mem` is a peak-bytes bound.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct Cost {
    pub time: Poly,
    pub work: Poly,
    pub mem: Poly,
}

impl Cost {
    pub fn zero() -> Cost {
        Cost::default()
    }
    pub fn const_triple(t: i128, w: i128, m: i128) -> Cost {
        Cost {
            time: Poly::constant(t),
            work: Poly::constant(w),
            mem: Poly::constant(m),
        }
    }
    pub fn scalar(n: i128) -> Cost {
        Cost::const_triple(n, n, 0)
    }
    /// Sequential composition: time/work add, peak memory is
    /// `max(peak₁, live₁ + peak₂)`; without live tracking we bound it by
    /// `peak₁ + peak₂`, which is sound (conservative).
    pub fn seq(&self, other: &Cost) -> Cost {
        Cost {
            time: self.time.clone().add(&other.time),
            work: self.work.clone().add(&other.work),
            mem: self.mem.clone().add(&other.mem),
        }
    }
    pub fn branch_max(&self, other: &Cost) -> Cost {
        // `max` is not a polynomial; a sound upper bound is the sum.
        self.seq(other)
    }
    pub fn scale(&self, k: i128) -> Cost {
        Cost {
            time: self.time.clone().scale(k),
            work: self.work.clone().scale(k),
            mem: self.mem.clone().scale(k),
        }
    }
    pub fn map_vars(&self, f: &dyn Fn(&Poly) -> Poly) -> Cost {
        Cost {
            time: f(&self.time),
            work: f(&self.work),
            mem: f(&self.mem),
        }
    }
    pub fn describe(&self) -> String {
        format!(
            "time <= {}, work <= {}, mem <= {}",
            self.time, self.work, self.mem
        )
    }
}

/// `Iter_LINEAR(μ₀) = μ₀`, `Iter_HALF(μ₀) = bitlen(μ₀)` (§4.6.6).
pub fn iter_count(decay: Decay, measure: i128) -> i128 {
    if measure <= 0 {
        return 0;
    }
    match decay {
        Decay::Linear => measure,
        Decay::Half => {
            let mut n = measure;
            let mut bits = 0;
            while n > 0 {
                n >>= 1;
                bits += 1;
            }
            bits
        }
    }
}

/// `body_runs = Iter + 1` (§4.6.6).
pub fn body_runs(decay: Decay, measure: i128) -> i128 {
    iter_count(decay, measure).saturating_add(1)
}

/// A registered `Iter` fact used when costing folds whose measure is symbolic.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IterFact {
    pub measure: Poly,
    pub decay: Decay,
    /// Symbolic iteration bound, e.g. `bitlen(n)` represented as its own atom.
    pub iterations: Poly,
}

/// `CostMonotone` certificate: the expanded difference `declared - inferred`
/// whose coefficients are all non-negative.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CostCert {
    pub dimension: String,
    pub difference: Vec<(Monomial, i128)>,
    /// Variables known non-negative (all cost variables are).
    pub nonneg_vars: Vec<String>,
}

impl CostCert {
    pub fn build(dimension: &str, declared: &Poly, inferred: &Poly) -> CostCert {
        let diff = declared.clone().sub(inferred);
        CostCert {
            dimension: dimension.to_string(),
            difference: diff.terms.into_iter().collect(),
            nonneg_vars: declared.vars(),
        }
    }

    /// Check that the recorded difference is non-negative: every coefficient is
    /// non-negative and every variable occurring with a negative coefficient is
    /// nevertheless known non-negative (which cannot rescue a negative
    /// coefficient, so the rule is simply "all coefficients ≥ 0").
    pub fn check(&self) -> Result<(), String> {
        for (m, c) in &self.difference {
            if *c < 0 {
                return Err(format!(
                    "cost bound does not follow: coefficient {} of {} is negative",
                    c,
                    m.describe()
                ));
            }
            for v in m.0.keys() {
                if !self.nonneg_vars.contains(v) {
                    return Err(format!(
                        "monomial {} mentions variable `{v}` with unproven non-negativity",
                        m.describe()
                    ));
                }
            }
        }
        Ok(())
    }

    pub fn describe(&self) -> String {
        if self.difference.is_empty() {
            return "0".into();
        }
        self.difference
            .iter()
            .map(|(m, c)| format!("{}*{}", c, m.describe()))
            .collect::<Vec<_>>()
            .join(" + ")
    }
}

/// Fold progress: the measure must be strictly decreased by every `next`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Progress {
    pub before: Poly,
    pub after: Poly,
    pub measure_nonneg: bool,
}

impl Progress {
    pub fn decreases(&self) -> bool {
        let diff = self.before.clone().sub(&self.after);
        diff.terms.values().all(|c| *c >= 0) && !diff.is_zero()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn polynomial_arithmetic() {
        let a = Poly::var("n").add(&Poly::constant(1));
        let b = Poly::constant(512).mul(&a);
        let expected = Poly::constant(512)
            .mul(&Poly::var("n"))
            .add(&Poly::constant(512));
        assert_eq!(b, expected);
    }

    #[test]
    fn cost_certificate() {
        let declared = Poly::constant(512).mul(&Poly::var("n").add(&Poly::constant(1)));
        let inferred = Poly::constant(8).mul(&Poly::var("n"));
        let cert = CostCert::build("time", &declared, &inferred);
        assert!(cert.check().is_ok());

        let bad = CostCert::build("time", &inferred, &declared);
        assert!(bad.check().is_err());
    }

    #[test]
    fn iter_facts() {
        assert_eq!(iter_count(Decay::Linear, 5), 5);
        assert_eq!(iter_count(Decay::Half, 8), 4);
        assert_eq!(iter_count(Decay::Half, 0), 0);
        assert_eq!(body_runs(Decay::Half, 8), 5);
    }

    #[test]
    fn progress_requires_decrease() {
        let p = Progress {
            before: Poly::var("hi").sub(&Poly::var("lo")),
            after: Poly::var("hi")
                .sub(&Poly::var("lo"))
                .sub(&Poly::constant(1)),
            measure_nonneg: true,
        };
        assert!(p.decreases());
    }
}
