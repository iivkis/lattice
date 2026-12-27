//! Exact rational and linear-integer-arithterm representation used by every
//! certificate in the TCB (SPEC §6.1, §6.3).
//!
//! A `Constraint` is a normalised hypothesis `expr <= 0`; goals are `expr <= 0`
//! as well. Everything is exact: `Fraction` never rounds, and `LinExpr` keeps
//! integer coefficients.

use crate::cost::Poly;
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

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    a.max(1)
}

/// Divide a signed integer by a positive unsigned gcd without ever
/// negating `i128::MIN` in `i128` arithmetic.
fn div_signed_magnitude(value: i128, divisor: u128) -> Option<i128> {
    if divisor == 0 {
        return None;
    }
    let negative = value < 0;
    let quotient = value.unsigned_abs() / divisor;
    let min_magnitude = (i128::MAX as u128) + 1;
    if (!negative && quotient > i128::MAX as u128) || (negative && quotient > min_magnitude) {
        return None;
    }
    if negative {
        if quotient == min_magnitude {
            Some(i128::MIN)
        } else {
            Some(-(quotient as i128))
        }
    } else {
        Some(quotient as i128)
    }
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
    /// Construct a canonical fraction without overflowing on signs or gcd.
    /// `None` means that the exact value cannot be represented in `i128`.
    pub fn try_new(num: i128, den: i128) -> Option<Fraction> {
        if den == 0 {
            return None;
        }
        let (num, den) = if den < 0 {
            (num.checked_neg()?, den.checked_neg()?)
        } else {
            (num, den)
        };
        let divisor = gcd_u128(num.unsigned_abs(), den.unsigned_abs());
        Some(Fraction {
            num: div_signed_magnitude(num, divisor)?,
            den: div_signed_magnitude(den, divisor)?,
        })
    }
    /// Certificate representations must have a positive, nonzero denominator.
    pub fn is_valid(self) -> bool {
        self.den > 0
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
        if !self.is_valid() || !o.is_valid() {
            return None;
        }
        let num = self
            .num
            .checked_mul(o.den)?
            .checked_add(o.num.checked_mul(self.den)?)?;
        let den = self.den.checked_mul(o.den)?;
        Fraction::try_new(num, den)
    }
    pub fn checked_sub(self, o: Fraction) -> Option<Fraction> {
        self.checked_add(o.checked_neg()?)
    }
    pub fn checked_mul(self, o: Fraction) -> Option<Fraction> {
        if !self.is_valid() || !o.is_valid() {
            return None;
        }
        Fraction::try_new(self.num.checked_mul(o.num)?, self.den.checked_mul(o.den)?)
    }
    pub fn checked_div(self, o: Fraction) -> Option<Fraction> {
        if !self.is_valid() || !o.is_valid() || o.num == 0 {
            return None;
        }
        Fraction::try_new(self.num.checked_mul(o.den)?, self.den.checked_mul(o.num)?)
    }
    pub fn checked_neg(self) -> Option<Fraction> {
        if !self.is_valid() {
            return None;
        }
        Fraction::try_new(self.num.checked_neg()?, self.den)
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

/// Hashing follows the map's own order, so it is deterministic; equality stays
/// the derived, exact one, so a hash collision costs a comparison and never an
/// answer.
impl std::hash::Hash for LinExpr {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.constant.hash(state);
        self.coeffs.len().hash(state);
        for (name, coefficient) in &self.coeffs {
            name.hash(state);
            coefficient.hash(state);
        }
    }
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
    /// Checked arithmetic for source-derived ghost expressions.  A wrapped
    /// coefficient must never become a hypothesis or a contradiction: callers
    /// that need fail-closed normalization use these constructors instead.
    pub fn checked_add(mut self, o: &LinExpr) -> Option<LinExpr> {
        for (k, v) in &o.coeffs {
            let old = self.coeffs.get(k).copied().unwrap_or(0);
            self.coeffs.insert(k.clone(), old.checked_add(*v)?);
        }
        self.constant = self.constant.checked_add(o.constant)?;
        self.normalize();
        Some(self)
    }
    pub fn checked_sub(mut self, o: &LinExpr) -> Option<LinExpr> {
        for (k, v) in &o.coeffs {
            let old = self.coeffs.get(k).copied().unwrap_or(0);
            self.coeffs.insert(k.clone(), old.checked_sub(*v)?);
        }
        self.constant = self.constant.checked_sub(o.constant)?;
        self.normalize();
        Some(self)
    }
    pub fn checked_scale(mut self, k: i128) -> Option<LinExpr> {
        for v in self.coeffs.values_mut() {
            *v = v.checked_mul(k)?;
        }
        self.constant = self.constant.checked_mul(k)?;
        self.normalize();
        Some(self)
    }
    pub fn checked_neg(self) -> Option<LinExpr> {
        self.checked_scale(-1)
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

    /// Checked substitution for proof certificates. Overflow is reported
    /// instead of wrapping a coefficient into a different arithmetic fact.
    pub fn checked_substitute(&self, var: &str, with: &LinExpr) -> Option<LinExpr> {
        let coeff = self.coeffs.get(var).copied().unwrap_or(0);
        let mut base = self.clone();
        base.coeffs.remove(var);
        if coeff == 0 {
            return Some(base);
        }
        base.checked_add(&with.clone().checked_scale(coeff)?)
    }

    pub fn scale_fraction(&self, f: Fraction) -> Option<RLinExpr> {
        let mut coeffs = BTreeMap::new();
        for (k, v) in &self.coeffs {
            coeffs.insert(k.clone(), Fraction::from_int(*v).checked_mul(f)?);
        }
        Some(RLinExpr {
            coeffs,
            constant: Fraction::from_int(self.constant).checked_mul(f)?,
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
    /// Checked addition for certificate replay.  Invalid denominators and
    /// overflow are errors rather than wrapped rational expressions.
    pub fn checked_add(mut self, o: &RLinExpr) -> Option<RLinExpr> {
        if !self.is_valid() || !o.is_valid() {
            return None;
        }
        for (k, v) in &o.coeffs {
            let old = self.coeffs.get(k).copied().unwrap_or_else(Fraction::zero);
            let next = old.checked_add(*v)?;
            self.coeffs.insert(k.clone(), next);
        }
        self.constant = self.constant.checked_add(o.constant)?;
        self.coeffs.retain(|_, v| !v.is_zero());
        Some(self)
    }
    pub fn checked_scale(mut self, f: Fraction) -> Option<RLinExpr> {
        if !self.is_valid() || !f.is_valid() {
            return None;
        }
        for v in self.coeffs.values_mut() {
            *v = v.checked_mul(f)?;
        }
        self.constant = self.constant.checked_mul(f)?;
        self.coeffs.retain(|_, v| !v.is_zero());
        Some(self)
    }
    pub fn checked_neg(self) -> Option<RLinExpr> {
        self.checked_scale(Fraction::from_int(-1))
    }
    pub fn is_valid(&self) -> bool {
        self.constant.is_valid() && self.coeffs.values().all(|v| v.is_valid())
    }
    pub fn is_zero(&self) -> bool {
        self.coeffs.is_empty() && self.constant.is_zero()
    }
    pub fn is_nonneg(&self) -> bool {
        self.coeffs.is_empty() && self.constant.is_nonneg()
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

/// A product lower-bound goal.  The linear hypotheses and ranges are shared
/// with `Goal`; the conclusion is `target - product <= 0`, where `product` is
/// the exact expansion of `factors`.  The certificate proves non-negative
/// lower bounds for every factor and checks the product bound separately.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProductGoal {
    pub product: Poly,
    pub factors: Vec<LinExpr>,
    pub target: i128,
}

impl ProductGoal {
    pub fn new(factors: Vec<LinExpr>, target: i128) -> Option<ProductGoal> {
        if factors.is_empty() {
            return None;
        }
        let mut product = Poly::constant(1);
        for factor in &factors {
            let mut p = Poly::constant(factor.constant);
            for (name, coefficient) in &factor.coeffs {
                let term = Poly::var(name.clone()).checked_scale(*coefficient)?;
                p = p.checked_add(&term)?;
            }
            product = product.checked_mul(&p)?;
        }
        Some(ProductGoal {
            product,
            factors,
            target,
        })
    }
}

/// A fact that a goal carries as usable context but did not observe: it is
/// *derived*, and it carries the derivation so the TCB re-checks it instead of
/// trusting it.
///
/// This is what lets an obligation stop at a summary instead of dragging the
/// chain of facts that produced it: `let x = e` contributes a fact about `x` and
/// its derivation, and a later obligation sees one fact where it would have seen
/// the whole prefix.
///
/// A summary cannot smuggle in an assumption. Its `premises` sit at exactly the
/// trust level of `Goal::hypotheses` — facts the expansion declares for this
/// program — and the derivation binds the two, so a wrong summary is a rejected
/// certificate rather than a wrong proof.
#[derive(Clone, Debug, PartialEq)]
pub struct Summary {
    /// The fact this summary makes available, `expr <= 0`.
    pub fact: LinExpr,
    /// The declared facts the derivation uses, in certificate weight order. A
    /// step that telescopes a chain names one definition here and the fact it is
    /// composed with in `support`.
    pub premises: Vec<LinExpr>,
    /// Summaries of this same goal whose facts the derivation uses, by index.
    ///
    /// This is what keeps a derived fact cheap at any depth: the step from a
    /// parent's fact to this one does not carry the parent's own derivation, only
    /// its index, and `cert_check` walks the indices in order. An index must be
    /// smaller than the citing summary's own, so the order is a dependency order
    /// and no summary can depend on itself or on a later one.
    pub support: Vec<usize>,
    /// `premises ∪ support ⊨ fact`, re-derived by `cert_check`.
    pub derivation: crate::cert_check::ProofCert,
}

/// The function's table of derived facts, shared by every obligation instead of
/// copied into each one.
///
/// The table only grows and an entry never changes, so a goal holds the table
/// itself plus the length of the prefix it may cite (`Goal::summary_len`).
/// Publishing an immutable snapshot per power of two is not enough: the table
/// gains a couple of entries per statement, so almost every obligation is stated
/// past the last snapshot and copied the whole prefix — the quadratic term D-72
/// was still paying at 4096 instructions. Sharing the table makes stating a goal
/// a reference count; the prefix length is what keeps an obligation from citing a
/// fact recorded after it.
#[derive(Debug, Default)]
pub struct SummaryPool {
    entries: std::cell::RefCell<Vec<std::rc::Rc<Summary>>>,
}

impl SummaryPool {
    pub fn new() -> SummaryPool {
        SummaryPool::default()
    }

    pub fn push(&self, summary: std::rc::Rc<Summary>) {
        self.entries.borrow_mut().push(summary);
    }

    pub fn len(&self) -> usize {
        self.entries.borrow().len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.borrow().is_empty()
    }

    /// Entry `index`, when it lies inside the visible prefix.
    ///
    /// `None` outside it on purpose: an obligation must not cite a fact recorded
    /// after it was stated, and the prefix is the only thing that says so.
    pub fn entry(&self, index: usize, visible: usize) -> Option<std::rc::Rc<Summary>> {
        if index >= visible {
            return None;
        }
        self.entries.borrow().get(index).cloned()
    }

    fn snapshot(&self) -> Vec<std::rc::Rc<Summary>> {
        self.entries.borrow().clone()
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
    /// A certified product lower bound, when this is not a linear goal.  The
    /// ordinary linear conclusion is deliberately not used in this case.
    pub product: Option<ProductGoal>,
    /// Derived facts this obligation may use, each with its own derivation, in a
    /// dependency order: a summary's `support` indexes name entries before it.
    ///
    /// The pool is **shared** with the rest of the obligation's function, and
    /// `summary_len` says how much of it this obligation may cite: the entries
    /// recorded before the obligation was stated. Building a goal therefore costs
    /// one reference count, not a copy of the chain — the difference between an
    /// obligation whose price follows its own neighbourhood and one whose price
    /// follows the function (D-72).
    ///
    /// A pool may be longer than `summary_len`: entries past it belong to later
    /// program points and are not visible to this obligation — `summary()`
    /// never reads past the prefix, and the TCB checks every citation against
    /// exactly that prefix.
    pub summaries: std::rc::Rc<SummaryPool>,
    /// How many entries of `summaries` this obligation may cite.
    pub summary_len: usize,
    /// The summaries whose facts enter this obligation's context. Everything else
    /// in `summaries` is there to be cited by them.
    pub summary_roots: Vec<usize>,
}

impl Goal {
    pub fn new(statement: impl Into<String>) -> Goal {
        Goal {
            hypotheses: vec![],
            conclusion: Constraint::le(LinExpr::constant(0), "goal"),
            ranges: BTreeMap::new(),
            statement: statement.into(),
            monoid: None,
            product: None,
            summaries: std::rc::Rc::new(SummaryPool::new()),
            summary_len: 0,
            summary_roots: Vec::new(),
        }
    }
    pub fn with_product(mut self, product: ProductGoal) -> Goal {
        self.product = Some(product);
        self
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
    /// Attach a derived fact together with the derivation that establishes it.
    /// Appending copies the pool if it is shared; the producer path uses
    /// [`Goal::with_summary_pool`] instead, which never copies.
    pub fn with_summary(mut self, summary: impl Into<std::rc::Rc<Summary>>) -> Goal {
        // The pool belongs to the function and is shared with the obligations
        // stated around this one, so a goal that adds a fact of its own takes a
        // copy of the table rather than appending to it behind their backs.
        if std::rc::Rc::strong_count(&self.summaries) > 1 {
            self.summaries = std::rc::Rc::new(SummaryPool {
                entries: std::cell::RefCell::new(self.summaries.snapshot()),
            });
        }
        self.summaries.push(summary.into());
        self.summary_len = self.summaries.len();
        self
    }
    /// Share a function's summary table, citing its first `len` entries.
    ///
    /// This is how the lowering attaches summaries to an obligation it is stating
    /// in the middle of a function: the pool belongs to the function, the prefix
    /// is what this obligation may look at, and stating the goal copies a pointer.
    pub fn with_summary_pool(mut self, pool: std::rc::Rc<SummaryPool>, len: usize) -> Goal {
        self.summaries = pool;
        self.summary_len = len.min(self.summaries.len());
        self
    }
    /// Entry `index`, when this obligation may cite it.
    pub fn summary(&self, index: usize) -> Option<std::rc::Rc<Summary>> {
        self.summaries.entry(index, self.summary_len)
    }
    /// How many entries of the table this obligation may cite.
    pub fn visible_summaries(&self) -> usize {
        self.summary_len
    }
    /// Mark summaries whose facts the goal may use directly.
    pub fn with_summary_roots(mut self, roots: Vec<usize>) -> Goal {
        self.summary_roots = roots;
        self
    }
    pub fn summary_roots(&self) -> &[usize] {
        &self.summary_roots
    }
    /// A canonical description of what this obligation claims, for hashing into a
    /// certificate reference.
    ///
    /// It covers the hypotheses, the ranges, the conclusion and the facts of the
    /// summaries the obligation actually uses — and deliberately not the rest of
    /// the summary table. Those entries are shared bookkeeping of the function, so
    /// including them would make the identifier of a proof grow with the length of
    /// the prefix it happened to be built in.
    pub fn cert_seed(&self) -> String {
        let roots: Vec<LinExpr> = self
            .summary_roots
            .iter()
            .filter_map(|root| self.summary(*root))
            .map(|summary| summary.fact.clone())
            .collect();
        format!(
            "{}|{:?}|{:?}|{:?}|{:?}",
            self.statement, self.hypotheses, self.ranges, self.conclusion.expr, roots
        )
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
        for root in &self.summary_roots {
            if let Some(summary) = self.summary(*root) {
                v.push(Constraint::le(summary.fact.clone(), "summary"));
            }
        }
        v
    }
    /// Checked version of the full assumption context.  Certificate checking
    /// uses this so an overflowing range expression is rejected rather than
    /// silently replaced by a wrapped hypothesis.
    pub fn checked_context_constraints(&self) -> Option<Vec<Constraint>> {
        let mut v = self.hypotheses.clone();
        for (name, r) in &self.ranges {
            if let Some(hi) = r.hi {
                v.push(Constraint::le(
                    LinExpr::var(name.clone()).checked_sub(&LinExpr::constant(hi))?,
                    format!("range {name} <= {hi}"),
                ));
            }
            if let Some(lo) = r.lo {
                v.push(Constraint::le(
                    LinExpr::var(name.clone())
                        .checked_neg()?
                        .checked_add(&LinExpr::constant(lo))?,
                    format!("range {name} >= {lo}"),
                ));
            }
        }
        for root in &self.summary_roots {
            let summary = self.summary(*root)?;
            v.push(Constraint::le(summary.fact.clone(), "summary"));
        }
        Some(v)
    }

    /// Every hypothesis and the conclusion materialised as constraint list.
    pub fn all_constraints(&self) -> Vec<Constraint> {
        let mut v = self.hypotheses.clone();
        if self.product.is_none() {
            v.push(self.conclusion.clone());
        }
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

    #[test]
    fn certificate_arithmetic_rejects_overflow() {
        assert_eq!(
            Fraction::try_new(i128::MIN, 1),
            Some(Fraction::from_int(i128::MIN))
        );
        assert_eq!(Fraction::try_new(i128::MIN, -1), None);
        assert_eq!(Fraction::from_int(i128::MIN).checked_neg(), None);
        assert!(LinExpr::var("x")
            .checked_scale(i128::MAX)
            .and_then(|e| e.checked_add(&LinExpr::var("x")))
            .is_none());
        assert!(LinExpr::var("x")
            .add(&LinExpr::var("x"))
            .checked_substitute("x", &LinExpr::constant(i128::MAX))
            .is_none());

        let goal = Goal::new("extreme range").with_range(
            "x",
            VarRange {
                lo: None,
                hi: Some(i128::MIN),
                integer: true,
            },
        );
        assert!(goal.checked_context_constraints().is_none());
    }
}
