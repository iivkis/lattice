//! Exact rational and linear-integer-arithterm representation used by every
//! certificate in the TCB (SPEC §6.1, §6.3).
//!
//! A `Constraint` is a normalised hypothesis `expr <= 0`; goals are `expr <= 0`
//! as well. Everything is exact: `Fraction` never rounds, and `LinExpr` keeps
//! integer coefficients.

use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Fraction {
    pub num: i128,
    pub den: i128,
}

fn gcd(mut a: i128, mut b: i128) -> i128 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

impl Default for Fraction {
    fn default() -> Self {
        Fraction::zero()
    }
}

impl Fraction {
    pub fn new(num: i128, den: i128) -> Fraction {
        assert!(den != 0, "zero denominator in Fraction");
        let sign = if den < 0 { -1 } else { 1 };
        let g = gcd(num, den);
        Fraction {
            num: sign * num / g,
            den: den.abs() / g,
        }
    }
    pub const fn zero() -> Fraction {
        Fraction { num: 0, den: 1 }
    }
    pub const fn one() -> Fraction {
        Fraction { num: 1, den: 1 }
    }
    pub fn from_int(i: i128) -> Fraction {
        Fraction { num: i, den: 1 }
    }
    pub fn is_zero(self) -> bool {
        self.num == 0
    }
    pub fn is_negative(self) -> bool {
        self.num < 0
    }
    pub fn is_nonneg(self) -> bool {
        self.num >= 0
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn add(self, o: Fraction) -> Fraction {
        Fraction::new(self.num * o.den + o.num * self.den, self.den * o.den)
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn sub(self, o: Fraction) -> Fraction {
        self.add(o.neg())
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn mul(self, o: Fraction) -> Fraction {
        Fraction::new(self.num * o.num, self.den * o.den)
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn div(self, o: Fraction) -> Option<Fraction> {
        if o.num == 0 {
            None
        } else {
            Some(Fraction::new(self.num * o.den, self.den * o.num))
        }
    }
    /// Overflow-checked arithmetic.
    ///
    /// The simplex works with exact rationals whose numerators can blow up
    /// while pivoting (a `requires n <= 4294967295` plus a length equality is
    /// enough). Wrapping is not an option — a wrapped weight would be a wrong
    /// certificate — so the *search* uses these and reports "no certificate"
    /// when the arithmetic leaves `i128`. That can only lose a proof, never
    /// manufacture one.
    pub fn checked_add(self, o: Fraction) -> Option<Fraction> {
        let num = self
            .num
            .checked_mul(o.den)?
            .checked_add(o.num.checked_mul(self.den)?)?;
        let den = self.den.checked_mul(o.den)?;
        Some(Fraction::new(num, den))
    }
    pub fn checked_sub(self, o: Fraction) -> Option<Fraction> {
        self.checked_add(o.neg())
    }
    pub fn checked_mul(self, o: Fraction) -> Option<Fraction> {
        Some(Fraction::new(
            self.num.checked_mul(o.num)?,
            self.den.checked_mul(o.den)?,
        ))
    }
    pub fn checked_div(self, o: Fraction) -> Option<Fraction> {
        if o.num == 0 {
            None
        } else {
            Some(Fraction::new(
                self.num.checked_mul(o.den)?,
                self.den.checked_mul(o.num)?,
            ))
        }
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn neg(self) -> Fraction {
        Fraction {
            num: -self.num,
            den: self.den,
        }
    }
    pub fn floor(self) -> i128 {
        self.num.div_euclid(self.den)
    }
    pub fn ceil(self) -> i128 {
        -((-self.num).div_euclid(self.den))
    }
}

impl PartialOrd for Fraction {
    fn partial_cmp(&self, other: &Fraction) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Fraction {
    fn cmp(&self, other: &Fraction) -> std::cmp::Ordering {
        // Denominators are always positive, so cross-multiplication is exact.
        (self.num * other.den).cmp(&(other.num * self.den))
    }
}

impl fmt::Display for Fraction {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// A linear expression over integer variables with an integer constant.
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct LinExpr {
    pub coeffs: BTreeMap<String, i128>,
    pub constant: i128,
}

impl LinExpr {
    pub fn constant(c: i128) -> LinExpr {
        LinExpr {
            coeffs: BTreeMap::new(),
            constant: c,
        }
    }
    pub fn var(name: impl Into<String>) -> LinExpr {
        let mut m = BTreeMap::new();
        m.insert(name.into(), 1);
        LinExpr {
            coeffs: m,
            constant: 0,
        }
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn add(mut self, o: &LinExpr) -> LinExpr {
        for (k, v) in &o.coeffs {
            *self.coeffs.entry(k.clone()).or_insert(0) += *v;
        }
        self.constant += o.constant;
        self.normalize();
        self
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn sub(mut self, o: &LinExpr) -> LinExpr {
        for (k, v) in &o.coeffs {
            *self.coeffs.entry(k.clone()).or_insert(0) -= *v;
        }
        self.constant -= o.constant;
        self.normalize();
        self
    }
    pub fn scale(mut self, k: i128) -> LinExpr {
        for v in self.coeffs.values_mut() {
            *v *= k;
        }
        self.constant *= k;
        self
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn neg(self) -> LinExpr {
        self.scale(-1)
    }
    pub fn normalize(&mut self) {
        self.coeffs.retain(|_, v| *v != 0);
    }
    pub fn is_constant(&self) -> bool {
        self.coeffs.is_empty()
    }
    pub fn vars(&self) -> impl Iterator<Item = &String> {
        self.coeffs.keys()
    }
    pub fn as_constant(&self) -> Option<i128> {
        if self.coeffs.is_empty() {
            Some(self.constant)
        } else {
            None
        }
    }

    pub fn describe(&self) -> String {
        format!("{} <= 0", self)
    }

    pub fn substitute(&self, var: &str, with: &LinExpr) -> LinExpr {
        let coeff = self.coeffs.get(var).copied().unwrap_or(0);
        let mut base = self.clone();
        base.coeffs.remove(var);
        if coeff == 0 {
            return base;
        }
        base.add(&with.clone().scale(coeff))
    }

    pub fn scale_fraction(&self, f: Fraction) -> Option<RLinExpr> {
        Some(RLinExpr {
            coeffs: self
                .coeffs
                .iter()
                .map(|(k, v)| (k.clone(), Fraction::from_int(*v).mul(f)))
                .collect(),
            constant: Fraction::from_int(self.constant).mul(f),
        })
    }
}

impl fmt::Display for LinExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut first = true;
        for (k, v) in &self.coeffs {
            if !first {
                write!(f, " + ")?;
            }
            write!(f, "{}*{}", v, k)?;
            first = false;
        }
        if self.constant != 0 || first {
            if !first {
                if self.constant >= 0 {
                    write!(f, " + ")?;
                } else {
                    write!(f, " - ")?;
                }
                write!(f, "{}", self.constant.abs())?;
            } else {
                write!(f, "{}", self.constant)?;
            }
        }
        Ok(())
    }
}

/// A rational-valued linear expression (result of scaling for Farkas weights).
#[derive(Clone, PartialEq, Eq, Debug, Default)]
pub struct RLinExpr {
    pub coeffs: BTreeMap<String, Fraction>,
    pub constant: Fraction,
}

impl RLinExpr {
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn add(mut self, o: &RLinExpr) -> RLinExpr {
        for (k, v) in &o.coeffs {
            let e = self.coeffs.entry(k.clone()).or_default();
            *e = e.add(*v);
        }
        self.constant = self.constant.add(o.constant);
        self.coeffs.retain(|_, v| !v.is_zero());
        self
    }
    pub fn scale(mut self, f: Fraction) -> RLinExpr {
        for v in self.coeffs.values_mut() {
            *v = v.mul(f);
        }
        self.constant = self.constant.mul(f);
        self
    }
    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty() && self.constant.is_zero()
    }
    pub fn is_nonneg(&self) -> bool {
        self.is_zero()
    }
}

/// `expr <= 0`
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Constraint {
    pub expr: LinExpr,
    /// Human-readable origin (hypothesis name, source line).
    pub origin: String,
}

impl Constraint {
    pub fn le(expr: LinExpr, origin: impl Into<String>) -> Constraint {
        Constraint {
            expr,
            origin: origin.into(),
        }
    }
    pub fn describe(&self) -> String {
        format!("{} <= 0", self.expr)
    }
}

/// Declared range facts used by interval reasoning and by Fin/Nat variables.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct VarRange {
    pub lo: Option<i128>,
    pub hi: Option<i128>,
    /// Integer-valued (all LATTICE ghost variables are integers).
    pub integer: bool,
}

impl Default for VarRange {
    fn default() -> Self {
        VarRange {
            lo: None,
            hi: None,
            integer: true,
        }
    }
}

/// A non-arithmetic law that can be used by a reduction's side-condition
/// certificate. These are declarations of the law, not boolean assertions:
/// `AxiomApp` checks the goal and the lemma's instantiated law for exact
/// equality before accepting the application.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MonoidProp {
    Associative { op: String },
    Identity { op: String, identity: String },
    Commutative { op: String },
}

impl MonoidProp {
    pub fn associative(op: impl Into<String>) -> MonoidProp {
        MonoidProp::Associative { op: op.into() }
    }

    pub fn identity(op: impl Into<String>, identity: impl Into<String>) -> MonoidProp {
        MonoidProp::Identity {
            op: op.into(),
            identity: identity.into(),
        }
    }

    pub fn commutative(op: impl Into<String>) -> MonoidProp {
        MonoidProp::Commutative { op: op.into() }
    }
}

/// A proof obligation: `hypotheses ⊨ conclusion`.
#[derive(Clone, Debug)]
pub struct Goal {
    pub hypotheses: Vec<Constraint>,
    pub conclusion: Constraint,
    pub ranges: BTreeMap<String, VarRange>,
    /// Human-readable goal for diagnostics.
    pub statement: String,
    /// A reduction monoid law, when this is a side-condition goal rather than
    /// a linear-arithmetic goal.
    pub monoid: Option<MonoidProp>,
}

impl Goal {
    pub fn new(statement: impl Into<String>) -> Goal {
        Goal {
            hypotheses: vec![],
            conclusion: Constraint::le(LinExpr::constant(0), "goal"),
            ranges: BTreeMap::new(),
            statement: statement.into(),
            monoid: None,
        }
    }
    pub fn with_monoid(mut self, law: MonoidProp) -> Goal {
        self.monoid = Some(law);
        self
    }
    pub fn with_conclusion(mut self, c: LinExpr) -> Goal {
        self.conclusion = Constraint::le(c, "goal");
        self
    }
    pub fn assume(mut self, c: LinExpr, origin: impl Into<String>) -> Goal {
        self.hypotheses.push(Constraint::le(c, origin));
        self
    }
    pub fn with_range(mut self, var: impl Into<String>, r: VarRange) -> Goal {
        self.ranges.insert(var.into(), r);
        self
    }
    /// The full assumption context: explicit hypotheses followed by the
    /// declared range facts in sorted variable order. Certificates index into
    /// this list, so the order is normative (§6.2).
    pub fn context_constraints(&self) -> Vec<Constraint> {
        let mut v = self.hypotheses.clone();
        for (name, r) in &self.ranges {
            if let Some(hi) = r.hi {
                v.push(Constraint::le(
                    LinExpr::var(name.clone()).sub(&LinExpr::constant(hi)),
                    format!("range {name} <= {hi}"),
                ));
            }
            if let Some(lo) = r.lo {
                v.push(Constraint::le(
                    LinExpr::var(name.clone()).neg().add(&LinExpr::constant(lo)),
                    format!("range {name} >= {lo}"),
                ));
            }
        }
        v
    }

    /// Every hypothesis and the conclusion materialised as constraint list.
    pub fn all_constraints(&self) -> Vec<Constraint> {
        let mut v = self.hypotheses.clone();
        v.push(self.conclusion.clone());
        v
    }
}

/// Exact interval for a single expression, produced by interval propagation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Interval {
    pub lo: Option<i128>,
    pub hi: Option<i128>,
}

impl Interval {
    pub fn top() -> Interval {
        Interval { lo: None, hi: None }
    }
    pub fn exact(v: i128) -> Interval {
        Interval {
            lo: Some(v),
            hi: Some(v),
        }
    }
    pub fn contains(&self, other: &Interval) -> bool {
        let lo_ok = match (self.lo, other.lo) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(a), Some(b)) => a <= b,
        };
        let hi_ok = match (self.hi, other.hi) {
            (None, _) => true,
            (Some(_), None) => false,
            (Some(a), Some(b)) => b <= a,
        };
        lo_ok && hi_ok
    }
    #[allow(clippy::should_implement_trait)] // inherent API, method syntax
    pub fn add(self, o: Interval) -> Interval {
        Interval {
            lo: match (self.lo, o.lo) {
                (Some(a), Some(b)) => Some(a.saturating_add(b)),
                _ => None,
            },
            hi: match (self.hi, o.hi) {
                (Some(a), Some(b)) => Some(a.saturating_add(b)),
                _ => None,
            },
        }
    }
    pub fn mul_const(self, k: i128) -> Interval {
        let (mut a, mut b) = (
            self.lo.map(|v| v.saturating_mul(k)),
            self.hi.map(|v| v.saturating_mul(k)),
        );
        if k < 0 {
            std::mem::swap(&mut a, &mut b);
        }
        Interval { lo: a, hi: b }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn fractions_are_exact() {
        let a = Fraction::new(1, 3);
        let b = Fraction::new(2, 6);
        assert_eq!(a, b);
        let c = a.add(b).mul(Fraction::new(3, 2));
        assert_eq!(c, Fraction::one());
        assert_eq!(Fraction::new(7, 2).floor(), 3);
        assert_eq!(Fraction::new(-7, 2).floor(), -4);
        assert_eq!(Fraction::new(-7, 2).ceil(), -3);
    }

    #[test]
    fn linear_arithmetic() {
        let a = LinExpr::var("x").add(&LinExpr::constant(2));
        let b = LinExpr::var("x").sub(&LinExpr::constant(3));
        let d = a.sub(&b);
        assert_eq!(d.constant, 5);
        assert!(d.coeffs.is_empty());
    }
}
