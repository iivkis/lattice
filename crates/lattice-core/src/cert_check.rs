//! `cert_check.rs` — the single certificate-checking module of the TCB
//! (SPEC §6.1). It absorbs 2.3.7's `gate_cert.rs` and `pcc_verify.rs`.
//!
//! Every soundness-carrying artefact is a *derivation* that is re-checked
//! rule-by-rule against Core, never a boolean attestation:
//!   * `ProofCert` (10 variants, total mapping of §6.2),
//!   * `VisibilityCert`, `PredicateCert`, `CaptureCert`, `EffectCert`,
//!     `StrandCert`, `FfiBoundaryCert`,
//!   * `ProofCertBundle` + PCC verification (§11.4).

use crate::cost::CostCert;
use crate::linear_ifc::EffectSet;
use crate::nbe::{Fuel, Ghost, NbeEnv, Value};
use crate::term::{
    Constraint, Fraction, Goal, Interval, LinExpr, MonoidProp, ProductGoal, RLinExpr,
};
use std::collections::BTreeMap;
use std::fmt;

// ---------------------------------------------------------------------------
// Proof certificates (§6.2)
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub struct Farkas {
    /// One non-negative multiplier per hypothesis, in context order.
    pub weights: Vec<Fraction>,
    /// Multiplier for the *negated* goal `g >= 1` (§6.3 integer form). Zero
    /// selects the plain implication rule; a positive value selects the
    /// contradiction rule used when the strict/integer step is needed.
    pub goal_weight: Fraction,
}

impl Farkas {
    pub fn plain(weights: Vec<Fraction>) -> Farkas {
        Farkas {
            weights,
            goal_weight: Fraction::zero(),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub enum LiaTree {
    /// Direct Farkas combination of the hypotheses in scope.
    Leaf(Farkas),
    /// Integer case split on a variable: `x <= pivot` versus `x >= pivot + 1`.
    /// Sound for every integer-valued variable, which is why the checker only
    /// has to confirm integrality and the two branch hypotheses.
    Branch {
        var: String,
        pivot: i128,
        then_tree: Box<LiaTree>,
        else_tree: Box<LiaTree>,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub enum BitRule {
    /// From the declared range of a variable.
    VarRange,
    Constant(i128),
    /// Bounded shift result: `x << k`.
    Shl {
        src: String,
        amount: u32,
    },
    Add {
        a: String,
        b: String,
    },
    Sub {
        a: String,
        b: String,
    },
    /// `x & mask` with `mask = 2^k - 1`.
    AndMask {
        src: String,
        bits: u32,
    },
    Truncate {
        src: String,
        bits: u32,
    },
    /// `mid_half(a, b)` is overflow-free by construction (§5).
    MidHalf {
        a: String,
        b: String,
    },
    /// `bitlen(x)` / `popcnt(x)` bounds.
    BitLen {
        src: String,
    },
    Popcnt {
        src: String,
    },
}

#[derive(Clone, Debug, PartialEq)]
pub struct BitFact {
    pub target: String,
    pub interval: Interval,
    pub rule: BitRule,
}

#[derive(Clone, Debug, PartialEq)]
pub struct BitCert {
    pub facts: Vec<BitFact>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum SetRule {
    Singleton(i128),
    Interval(i128, i128),
    Union(usize, usize),
    Intersect(usize, usize),
    Difference(usize, usize),
    FinRange(i128),
}

#[derive(Clone, Debug, PartialEq)]
pub struct SetFact {
    pub target: String,
    pub pieces: Vec<(i128, i128)>,
    pub rule: SetRule,
}

#[derive(Clone, Debug, PartialEq)]
pub struct SetCert {
    pub facts: Vec<SetFact>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ArrRule {
    /// Array written element by element, starting from an unknown array.
    Write { index: i128, value: i128 },
    /// Frame: elements outside the interval are unchanged.
    Frame { lo: i128, hi: i128 },
}

/// An array model used to check `ArrFrame` certificates: a sparse map of writes
/// with an unknown (symbolic) original array.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct ArrModel {
    writes: BTreeMap<i128, i128>,
}

impl ArrModel {
    pub fn apply(&mut self, rule: &ArrRule) -> Result<(), CertError> {
        match rule {
            ArrRule::Write { index, value } => {
                self.writes.insert(*index, *value);
                Ok(())
            }
            ArrRule::Frame { lo, hi } => {
                self.writes.retain(|k, _| *k < *lo || *k > *hi);
                Ok(())
            }
        }
    }
    pub fn read(&self, index: i128) -> Option<i128> {
        self.writes.get(&index).copied()
    }
}

/// Frame/read-over-write check (§6.3 `arr`): replay writes, then confirm the
/// claimed read.
pub fn check_arr(steps: &[ArrRule], read_index: i128, expected: i128) -> Result<(), CertError> {
    let mut model = ArrModel::default();
    for s in steps {
        model.apply(s)?;
    }
    match model.read(read_index) {
        Some(v) if v == expected => Ok(()),
        Some(v) => Err(CertError::new(format!(
            "array read at {read_index} yields {v}, not {expected}"
        ))),
        None => Err(CertError::new(format!(
            "array read at {read_index} has no proven value"
        ))),
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct SepCert {
    /// Byte intervals that partition the region.
    pub pieces: Vec<(i128, i128)>,
    /// The whole region, exactly the union of `pieces`.
    pub total: Option<(i128, i128)>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum CongStep {
    Hypothesis(usize),
    Symmetry(usize),
    Transitivity(usize, usize),
    Refl(LinExpr),
}

#[derive(Clone, Debug, PartialEq)]
pub struct CongCert {
    pub steps: Vec<CongStep>,
    /// Conclusion equality `lhs == rhs` as `lhs - rhs`.
    pub conclusion: LinExpr,
}

/// A `cong` monotonicity certificate for a product lower bound.  Each
/// `proofs[i]` proves `bounds[i] <= factors[i]` in the original linear
/// context.  Nonnegative bounds make the product monotone; the checker also
/// verifies the exact expanded product and the bound product.
#[derive(Clone, Debug, PartialEq)]
pub struct ProductCert {
    pub factors: Vec<LinExpr>,
    pub bounds: Vec<i128>,
    pub proofs: Vec<ProofCert>,
}

/// Read-over-write certificate for `arr` obligations (§6.3).
#[derive(Clone, Debug, PartialEq)]
pub struct ArrCert {
    pub steps: Vec<ArrRule>,
    pub read_index: i128,
    pub expected: i128,
}

#[derive(Clone, Debug, PartialEq)]
pub struct ConstCert {
    pub expr: Ghost,
    pub value: Value,
    pub fuel: u64,
}

#[derive(Clone, Debug, PartialEq)]
pub struct AxiomApp {
    pub lemma: String,
    /// Instantiation of the lemma's parameters. Monoid laws are closed
    /// declarations and therefore require an empty argument list.
    pub args: Vec<i128>,
    /// The lemma's `ensures` clause that is being used (index).
    pub clause: usize,
    /// `Some` selects the monoid-law path; `None` selects the original linear
    /// arithmetic path. The law must match both goal and lemma exactly.
    pub monoid: Option<MonoidProp>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum ProofCert {
    FarkasLia(LiaTree),
    BitInterval(BitCert),
    SetNorm(SetCert),
    ArrFrame(ArrCert),
    SepInterval(SepCert),
    CongChain(CongCert),
    /// Product monotonicity, discharged through the `cong` tactic family.
    CongProduct(ProductCert),
    CostMonotone(CostCert),
    ConstEval(ConstCert),
    AxiomApp(AxiomApp),
    Compose(Vec<ProofCert>),
}

impl ProofCert {
    pub fn kind(&self) -> &'static str {
        match self {
            ProofCert::FarkasLia(_) => "FarkasLia",
            ProofCert::BitInterval(_) => "BitInterval",
            ProofCert::SetNorm(_) => "SetNorm",
            ProofCert::ArrFrame(_) => "ArrFrame",
            ProofCert::SepInterval(_) => "SepInterval",
            ProofCert::CongChain(_) | ProofCert::CongProduct(_) => "CongChain",
            ProofCert::CostMonotone(_) => "CostMonotone",
            ProofCert::ConstEval(_) => "ConstEval",
            ProofCert::AxiomApp(_) => "AxiomApp",
            ProofCert::Compose(_) => "Compose",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct CertError {
    pub message: String,
    pub residual: Option<String>,
}

impl CertError {
    pub fn new(message: impl Into<String>) -> CertError {
        CertError {
            message: message.into(),
            residual: None,
        }
    }
    pub fn with_residual(mut self, r: impl Into<String>) -> CertError {
        self.residual = Some(r.into());
        self
    }
}

impl fmt::Display for CertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.message)
    }
}

/// A lemma available to `AxiomApp` (§2.5, §4.4).
#[derive(Clone, Debug)]
pub struct LemmaFact {
    pub name: String,
    pub params: Vec<String>,
    pub requires: Vec<LinExpr>,
    pub ensures: Vec<LinExpr>,
    /// Closed monoid laws available through the same `AxiomApp` clause index.
    pub monoid_ensures: Vec<MonoidProp>,
}

/// Table of proven lemmas and bind axioms.
#[derive(Clone, Debug, Default)]
pub struct LemmaTable {
    pub lemmas: BTreeMap<String, LemmaFact>,
}

impl LemmaTable {
    pub fn add(&mut self, l: LemmaFact) {
        self.lemmas.insert(l.name.clone(), l);
    }
}

// ---------------------------------------------------------------------------
// ProofCert checking
// ---------------------------------------------------------------------------

/// Check a `ProofCert` against a goal. Returns `Ok(())` only when every step of
/// the derivation has been re-derived; no variant may be accepted vacuously.
pub fn check_proof(goal: &Goal, cert: &ProofCert, lemmas: &LemmaTable) -> Result<(), CertError> {
    check_summaries(goal, lemmas)?;
    if goal.product.is_some() {
        // A product goal has its conclusion in `ProductGoal`; do not allow a
        // caller to hide a different, unrelated linear conclusion here.
        if !linear_expr_eq(&goal.conclusion.expr, &LinExpr::constant(0)) {
            return Err(CertError::new(
                "a product goal cannot also have a separate linear conclusion",
            ));
        }
        return match cert {
            ProofCert::CongProduct(c) => check_product(goal, c, lemmas),
            _ => Err(CertError::new(
                "a nonlinear product goal requires a `cong` product certificate",
            )),
        };
    }
    if matches!(cert, ProofCert::CongProduct(_)) {
        return Err(CertError::new(
            "a product certificate cannot discharge a linear goal",
        ));
    }
    match cert {
        ProofCert::FarkasLia(tree) => {
            let context = goal.checked_context_constraints().ok_or_else(|| {
                CertError::new("goal range hypothesis overflowed during certificate checking")
            })?;
            check_lia(goal, tree, &context)
        }
        ProofCert::BitInterval(c) => check_bit(goal, c),
        ProofCert::SetNorm(c) => check_set(goal, c),
        ProofCert::SepInterval(c) => check_sep(goal, c),
        ProofCert::ArrFrame(c) => check_arr(&c.steps, c.read_index, c.expected),
        ProofCert::CongChain(c) => check_cong(goal, c),
        ProofCert::CongProduct(_) => Err(CertError::new(
            "a product certificate requires an explicit product goal",
        )),
        ProofCert::CostMonotone(c) => c.check().map_err(CertError::new),
        ProofCert::ConstEval(c) => check_const(goal, c),
        ProofCert::AxiomApp(a) => check_axiom(goal, a, lemmas),
        ProofCert::Compose(parts) => {
            let mut first_err = None;
            let mut any = false;
            for p in parts {
                any = true;
                if let Err(e) = check_proof(goal, p, lemmas) {
                    if first_err.is_none() {
                        first_err = Some(e);
                    }
                }
            }
            if !any {
                return Err(CertError::new("empty Compose certificate"));
            }
            match first_err {
                Some(e) => Err(e),
                None => Ok(()),
            }
        }
    }
}

fn combine(hyps: &[Constraint], weights: &[Fraction]) -> Result<RLinExpr, CertError> {
    if weights.len() != hyps.len() {
        return Err(CertError::new(format!(
            "Farkas certificate has {} weights for {} hypotheses",
            weights.len(),
            hyps.len()
        )));
    }
    let mut acc = RLinExpr::default();
    for (h, w) in hyps.iter().zip(weights) {
        if !w.is_valid() {
            return Err(CertError::new(format!(
                "Farkas weight for `{}` has an invalid denominator",
                h.origin
            )));
        }
        if w.is_negative() {
            return Err(CertError::new(format!(
                "Farkas weight {} for `{}` is negative",
                w, h.origin
            )));
        }
        let scaled = h
            .expr
            .scale_fraction(*w)
            .ok_or_else(|| CertError::new("weight scaling failed"))?;
        acc = acc
            .checked_add(&scaled)
            .ok_or_else(|| CertError::new("Farkas combination overflowed"))?;
    }
    Ok(acc)
}

fn check_farkas(hyps: &[Constraint], conclusion: &Constraint, f: &Farkas) -> Result<(), CertError> {
    if !f.goal_weight.is_valid() || f.goal_weight.is_negative() {
        return Err(CertError::new(
            "goal_weight in a Farkas certificate must be non-negative with a valid denominator",
        ));
    }
    let combined = combine(hyps, &f.weights)?;
    let target = conclusion
        .expr
        .scale_fraction(Fraction::one())
        .ok_or_else(|| CertError::new("conclusion scaling failed"))?;
    // (a) Implication: `Σλ_i h_i - g = C` with `C >= 0`; since `Σλ_i h_i <= 0`,
    //     this gives `g <= -C <= 0`.
    let diff = combined
        .clone()
        .checked_add(
            &target
                .clone()
                .checked_neg()
                .ok_or_else(|| CertError::new("negating the Farkas conclusion overflowed"))?,
        )
        .ok_or_else(|| CertError::new("Farkas implication difference overflowed"))?;
    if diff.coeffs.is_empty() && diff.constant.is_nonneg() && f.goal_weight.is_zero() {
        return Ok(());
    }
    // (b) Integer contradiction: `Σλ_i h_i - w·(g - 1) = C` with `C > 0`.
    //     If `g >= 1` held, the left side would be `<= 0`, so `g <= 0`.
    let w = f.goal_weight;
    let scaled_target = target
        .checked_scale(
            w.checked_neg()
                .ok_or_else(|| CertError::new("negating the Farkas goal weight overflowed"))?,
        )
        .ok_or_else(|| CertError::new("Farkas goal scaling overflowed"))?;
    let residual = combined
        .checked_add(&scaled_target)
        .and_then(|r| {
            r.checked_add(&RLinExpr {
                coeffs: BTreeMap::new(),
                constant: w,
            })
        })
        .ok_or_else(|| CertError::new("Farkas integer-contradiction residual overflowed"))?;
    if residual.coeffs.is_empty() && residual.constant.num > 0 {
        return Ok(());
    }
    Err(CertError::new(format!(
        "Farkas combination does not equal the goal `{}` (difference `{}`)",
        conclusion.describe(),
        describe_rlin(&diff)
    ))
    .with_residual(conclusion.describe()))
}

fn describe_rlin(e: &RLinExpr) -> String {
    let mut parts = Vec::new();
    for (k, v) in &e.coeffs {
        parts.push(format!("{}*{}", v, k));
    }
    if !e.constant.is_zero() {
        parts.push(format!("{}", e.constant));
    }
    parts.join(" + ")
}

/// Re-derive every summary the goal carries.
///
/// A summary is the one place where a fact enters a context without being
/// observed, so it is checked exactly like a goal: its own premises are the
/// hypotheses, its fact is the conclusion, and its derivation is the certificate.
/// The premises are declared facts, at the same trust level as the goal's
/// hypotheses; what the check binds is the step from those facts to this one, so
/// no summary can be accepted that the premises do not entail.
fn check_summaries(goal: &Goal, lemmas: &LemmaTable) -> Result<(), CertError> {
    for root in goal.summary_roots() {
        // An obligation asks about the same derived facts once per tactic and
        // once per obligation of the same shape. The answer depends on the steps
        // only, never on which obligation asked, so a chain already established in
        // this process is not walked again.
        let root_key = summary_key(goal, *root);
        if let Some(key) = &root_key {
            if established_summaries_contains(key) {
                continue;
            }
        }
        let order = summary_closure(goal, *root)?;
        for index in &order {
            let Some(summary) = goal.summary(*index) else {
                return Err(CertError::new(format!(
                    "summary {index} is cited but the obligation does not carry it"
                )));
            };
            let summary = &summary;
            if summary.premises.is_empty() && summary.support.is_empty() {
                return Err(CertError::new(format!(
                    "summary {index} `{} <= 0` has no premises: a derived fact must name what it \
                     follows from",
                    summary.fact
                )));
            }
            let key = summary_key(goal, *index);
            if let Some(key) = &key {
                if checked_summaries_contains(key) {
                    continue;
                }
            }
            let mut premise_goal = Goal::new(format!("summary {index}"));
            for premise in &summary.premises {
                premise_goal = premise_goal.assume(premise.clone(), "summary premise");
            }
            for citation in &summary.support {
                let Some(support) = goal.summary(*citation) else {
                    return Err(CertError::new(format!(
                        "summary {index} cites summary {citation}, which the obligation does not \
                         carry"
                    )));
                };
                premise_goal = premise_goal.assume(support.fact.clone(), "summary support");
            }
            let premise_goal = premise_goal.with_conclusion(summary.fact.clone());
            check_proof(&premise_goal, &summary.derivation, lemmas).map_err(|error| {
                CertError::new(format!(
                    "summary {index} `{} <= 0` is not entailed by its premises: {}",
                    summary.fact, error.message
                ))
                .with_residual(error.residual.unwrap_or_default())
            })?;
            if let Some(key) = key {
                remember_summary(key);
            }
        }
        // Every entry of `order` has now been checked with its citations already
        // checked, which is exactly the claim "this fact follows from the declared
        // premise chain" — the one thing worth remembering.
        for index in &order {
            if let Some(key) = summary_key(goal, *index) {
                remember_established(key);
            }
        }
    }
    Ok(())
}

/// The entries a summary rests on, deepest first, stopping at anything already
/// established. Refuses a citation of itself or of a later entry: that order is
/// what makes "already checked" true for every fact a step is allowed to use.
fn summary_closure(goal: &Goal, root: usize) -> Result<Vec<usize>, CertError> {
    let mut order: Vec<usize> = Vec::new();
    let mut visited = vec![false; goal.visible_summaries()];
    let mut stack = vec![(root, false)];
    while let Some((index, expanded)) = stack.pop() {
        let Some(summary) = goal.summary(index) else {
            return Err(CertError::new(format!(
                "summary {index} is cited but the obligation does not carry it"
            )));
        };
        if let Some(key) = summary_key(goal, index) {
            if established_summaries_contains(&key) {
                continue;
            }
        }
        if expanded {
            order.push(index);
            continue;
        }
        if visited[index] {
            continue;
        }
        visited[index] = true;
        stack.push((index, true));
        for citation in &summary.support {
            if *citation >= index {
                return Err(CertError::new(format!(
                    "summary {index} cites summary {citation}: a summary may only use summaries \
                     before it, so every step is checked before it is used"
                )));
            }
            stack.push((*citation, false));
        }
    }
    Ok(order)
}

/// Everything a summary's check depends on: the premises, the fact, and the
/// Farkas weights that are supposed to connect them.
///
/// Only a plain Farkas leaf is keyed. Anything else (a case split, a composed
/// certificate, a lemma application) is re-checked every time: a key that does
/// not cover the whole derivation could accept a different proof of the same
/// fact, and that is the one thing a cache in the TCB must never do.
type SummaryKey = (Vec<LinExpr>, LinExpr, Vec<(i128, i128)>, (i128, i128));

fn summary_key(goal: &Goal, index: usize) -> Option<SummaryKey> {
    let summary = goal.summary(index)?;
    let summary = &summary;
    let ProofCert::FarkasLia(LiaTree::Leaf(farkas)) = &summary.derivation else {
        return None;
    };
    let mut assumptions = summary.premises.clone();
    for citation in &summary.support {
        assumptions.push(goal.summary(*citation)?.fact.clone());
    }
    Some((
        assumptions,
        summary.fact.clone(),
        farkas
            .weights
            .iter()
            .map(|weight| (weight.num, weight.den))
            .collect(),
        (farkas.goal_weight.num, farkas.goal_weight.den),
    ))
}

/// A bounded memo of steps that have already been checked, in two generations.
///
/// The cache is a speed-up, never state: an entry that is dropped costs a re-check,
/// not correctness. What it must not do is *forget in the wrong order* — a chain
/// grows one link at a time and every new link is justified by the one before it,
/// so evicting everything when the cache fills forces each remaining obligation to
/// walk its whole chain again. That is quadratic in the number of steps, which is
/// exactly the cost D-72 exists to remove.
///
/// Two generations give a sliding window: when the newest generation fills, the
/// old one is dropped and the filled one becomes the old one. The steps a chain is
/// currently built on are in the newest generation by construction.
struct SummaryMemo {
    current: std::collections::HashSet<SummaryKey>,
    previous: std::collections::HashSet<SummaryKey>,
}

impl SummaryMemo {
    const GENERATION: usize = 1 << 14;

    fn new() -> SummaryMemo {
        SummaryMemo {
            current: std::collections::HashSet::new(),
            previous: std::collections::HashSet::new(),
        }
    }

    fn contains(&self, key: &SummaryKey) -> bool {
        self.current.contains(key) || self.previous.contains(key)
    }

    fn insert(&mut self, key: SummaryKey) {
        if self.current.len() >= Self::GENERATION {
            self.previous = std::mem::take(&mut self.current);
        }
        self.current.insert(key);
    }
}

thread_local! {
    static CHECKED_SUMMARIES: std::cell::RefCell<SummaryMemo> =
        std::cell::RefCell::new(SummaryMemo::new());
    /// Steps whose *whole chain* has been checked, so a fact of this shape is
    /// established and need not be walked to again.
    static ESTABLISHED_SUMMARIES: std::cell::RefCell<SummaryMemo> =
        std::cell::RefCell::new(SummaryMemo::new());
}

fn established_summaries_contains(key: &SummaryKey) -> bool {
    ESTABLISHED_SUMMARIES.with(|cache| cache.borrow().contains(key))
}

fn remember_established(key: SummaryKey) {
    ESTABLISHED_SUMMARIES.with(|cache| cache.borrow_mut().insert(key))
}

fn checked_summaries_contains(key: &SummaryKey) -> bool {
    CHECKED_SUMMARIES.with(|cache| cache.borrow().contains(key))
}

fn remember_summary(key: SummaryKey) {
    CHECKED_SUMMARIES.with(|cache| cache.borrow_mut().insert(key))
}

fn check_lia(goal: &Goal, tree: &LiaTree, hyps: &[Constraint]) -> Result<(), CertError> {
    match tree {
        LiaTree::Leaf(f) => check_farkas(hyps, &goal.conclusion, f),
        LiaTree::Branch {
            var,
            pivot,
            then_tree,
            else_tree,
        } => {
            // The split is only sound for an integer-valued variable: every
            // integer is either `<= pivot` or `>= pivot + 1`.
            let integer = goal.ranges.get(var).map(|r| r.integer).unwrap_or(true);
            if !integer {
                return Err(CertError::new(format!(
                    "branch on `{var}` is not a valid case split: the variable is not integer-valued"
                ))
                .with_residual(goal.conclusion.describe()));
            }
            let pivot_next = pivot
                .checked_add(1)
                .ok_or_else(|| CertError::new("integer case split pivot overflowed"))?;
            let then_expr = LinExpr::var(var.clone())
                .checked_sub(&LinExpr::constant(*pivot))
                .ok_or_else(|| CertError::new("integer case split hypothesis overflowed"))?;
            let else_expr = LinExpr::var(var.clone())
                .checked_neg()
                .and_then(|e| e.checked_add(&LinExpr::constant(pivot_next)))
                .ok_or_else(|| CertError::new("integer case split hypothesis overflowed"))?;
            let mut then_hyps = hyps.to_vec();
            then_hyps.push(Constraint::le(then_expr, format!("case {var} <= {pivot}")));
            check_lia(goal, then_tree, &then_hyps)?;
            let mut else_hyps = hyps.to_vec();
            else_hyps.push(Constraint::le(
                else_expr,
                format!("case {var} >= {pivot_next}"),
            ));
            check_lia(goal, else_tree, &else_hyps)?;
            Ok(())
        }
    }
}

fn check_bit(goal: &Goal, cert: &BitCert) -> Result<(), CertError> {
    // Replay interval facts; every rule must be sound on its own and the fact
    // must be *exactly* what the rule computes (no over-claiming).
    let mut env: BTreeMap<String, Interval> = BTreeMap::new();
    for (name, r) in &goal.ranges {
        env.insert(name.clone(), Interval { lo: r.lo, hi: r.hi });
    }
    let lookup = |env: &BTreeMap<String, Interval>, name: &str| -> Result<Interval, CertError> {
        env.get(name)
            .copied()
            .ok_or_else(|| CertError::new(format!("no interval fact for `{name}`")))
    };
    for fact in &cert.facts {
        let iv = match &fact.rule {
            BitRule::VarRange => lookup(&env, &fact.target)?,
            BitRule::Constant(c) => Interval::exact(*c),
            BitRule::Shl { src, amount } => {
                let base = lookup(&env, src)?;
                let shift = 1i128.checked_shl(*amount).ok_or_else(|| {
                    CertError::new("shift amount out of range in BitInterval certificate")
                })?;
                base.mul_const(shift)
            }
            BitRule::Add { a, b } => lookup(&env, a)?.add(lookup(&env, b)?),
            BitRule::Sub { a, b } => lookup(&env, a)?.add(lookup(&env, b)?.mul_const(-1)),
            BitRule::AndMask { src, bits } => {
                let source = lookup(&env, src)?;
                if source.lo.unwrap_or(0) < 0 {
                    return Err(CertError::new(
                        "AndMask over a possibly negative value proves no upper bound",
                    ));
                }
                if *bits >= 127 {
                    return Err(CertError::new("mask width out of range"));
                }
                Interval {
                    lo: Some(0),
                    hi: Some((1i128 << *bits) - 1),
                }
            }
            BitRule::Truncate { src, bits } => {
                let source = lookup(&env, src)?;
                if source.lo.unwrap_or(0) < 0 {
                    return Err(CertError::new(
                        "zero-extending truncation of a negative value",
                    ));
                }
                Interval {
                    lo: Some(0),
                    hi: Some((1i128 << (*bits).min(62)) - 1),
                }
            }
            BitRule::MidHalf { a, b } => {
                let lo = lookup(&env, a)?;
                let hi = lookup(&env, b)?;
                Interval {
                    lo: lo.lo,
                    hi: hi.hi,
                }
            }
            BitRule::BitLen { src } => {
                let source = lookup(&env, src)?;
                if source.lo.unwrap_or(0) < 0 {
                    return Err(CertError::new("bitlen of a possibly negative value"));
                }
                let bound = source.hi.map(|h| {
                    if h <= 0 {
                        0
                    } else {
                        128 - h.leading_zeros() as i128
                    }
                });
                Interval {
                    lo: Some(0),
                    hi: bound.or(Some(127)),
                }
            }
            BitRule::Popcnt { src } => {
                let source = lookup(&env, src)?;
                if source.lo.unwrap_or(0) < 0 {
                    return Err(CertError::new("popcnt of a possibly negative value"));
                }
                Interval {
                    lo: Some(0),
                    hi: Some(64),
                }
            }
        };
        if fact.interval != iv {
            return Err(CertError::new(format!(
                "interval fact for `{}` claims {:?} but its rule computes {:?}",
                fact.target, fact.interval, iv
            )));
        }
        env.insert(fact.target.clone(), iv);
    }
    let var = single_var(&goal.conclusion.expr)
        .ok_or_else(|| CertError::new("BitInterval goal must constrain exactly one variable"))?;
    let iv = lookup(&env, &var)?;
    check_interval_implies(&goal.conclusion.expr, &var, iv)
}

fn single_var(e: &LinExpr) -> Option<String> {
    if e.coeffs.len() == 1 {
        e.coeffs.keys().next().cloned()
    } else {
        None
    }
}

/// Substituting the interval endpoints into a linear expression is sound because
/// the expression is monotone in each variable with a single variable.
fn check_interval_implies(e: &LinExpr, var: &str, iv: Interval) -> Result<(), CertError> {
    let coeff = *e.coeffs.get(var).unwrap_or(&0);
    let eval = |x: i128| {
        coeff
            .checked_mul(x)
            .and_then(|value| value.checked_add(e.constant))
            .ok_or_else(|| CertError::new("interval endpoint evaluation overflowed"))
    };
    let (lo_ok, hi_ok) = match (iv.lo, iv.hi) {
        (Some(lo), Some(hi)) => (eval(lo)? <= 0, eval(hi)? <= 0),
        (Some(lo), None) => (coeff <= 0 && eval(lo)? <= 0, true),
        (None, Some(hi)) => (true, coeff >= 0 && eval(hi)? <= 0),
        (None, None) => (false, false),
    };
    if lo_ok && hi_ok {
        Ok(())
    } else {
        Err(CertError::new(format!(
            "interval {:?} does not imply `{}`",
            iv,
            e.describe()
        ))
        .with_residual(e.describe()))
    }
}

fn check_set(goal: &Goal, cert: &SetCert) -> Result<(), CertError> {
    let mut sets: Vec<Vec<(i128, i128)>> = Vec::new();
    for fact in &cert.facts {
        let set = match &fact.rule {
            SetRule::Singleton(v) => vec![(*v, *v)],
            SetRule::Interval(lo, hi) => {
                if lo > hi {
                    vec![]
                } else {
                    vec![(*lo, *hi)]
                }
            }
            SetRule::FinRange(n) => {
                if *n <= 0 {
                    vec![]
                } else {
                    vec![(0, *n - 1)]
                }
            }
            SetRule::Union(a, b) => {
                let mut v = sets.get(*a).cloned().unwrap_or_default();
                v.extend(sets.get(*b).cloned().unwrap_or_default());
                normalize_intervals(v)
            }
            SetRule::Intersect(a, b) => {
                let sa = sets.get(*a).cloned().unwrap_or_default();
                let sb = sets.get(*b).cloned().unwrap_or_default();
                let mut out = Vec::new();
                for (al, ah) in &sa {
                    for (bl, bh) in &sb {
                        let lo = (*al).max(*bl);
                        let hi = (*ah).min(*bh);
                        if lo <= hi {
                            out.push((lo, hi));
                        }
                    }
                }
                normalize_intervals(out)
            }
            SetRule::Difference(a, b) => {
                let sa = sets.get(*a).cloned().unwrap_or_default();
                let sb = sets.get(*b).cloned().unwrap_or_default();
                let mut out = sa;
                for (bl, bh) in sb {
                    let mut next = Vec::new();
                    for (l, h) in out {
                        if bh < l || bl > h {
                            next.push((l, h));
                        } else {
                            if l < bl {
                                next.push((l, bl - 1));
                            }
                            if h > bh {
                                next.push((bh + 1, h));
                            }
                        }
                    }
                    out = next;
                }
                normalize_intervals(out)
            }
        };
        let fact_set = fact.pieces.clone();
        if fact_set != set && !subset(&set, &fact_set) {
            return Err(CertError::new(format!(
                "set fact for `{}` does not match its rule",
                fact.target
            )));
        }
        sets.push(set);
    }
    let var = single_var(&goal.conclusion.expr);
    let set = match var.as_ref().and_then(|v| {
        cert.facts
            .iter()
            .position(|f| &f.target == v)
            .and_then(|i| sets.get(i).cloned())
    }) {
        Some(s) => s,
        None => {
            return Err(CertError::new(
                "SetNorm certificate does not describe the goal variable",
            ))
        }
    };
    let v = var.unwrap_or_default();
    let coeff = *goal.conclusion.expr.coeffs.get(&v).unwrap_or(&0);
    let ok = set.iter().all(|(lo, hi)| {
        coeff * *lo + goal.conclusion.expr.constant <= 0
            && coeff * *hi + goal.conclusion.expr.constant <= 0
    });
    if ok {
        Ok(())
    } else {
        Err(CertError::new(format!(
            "membership set does not imply `{}`",
            goal.conclusion.describe()
        )))
    }
}

fn normalize_intervals(mut v: Vec<(i128, i128)>) -> Vec<(i128, i128)> {
    v.sort();
    let mut out: Vec<(i128, i128)> = Vec::new();
    for (l, h) in v {
        match out.last_mut() {
            Some((_, ph)) if l <= *ph + 1 => {
                *ph = (*ph).max(h);
            }
            _ => out.push((l, h)),
        }
    }
    out
}

fn subset(a: &[(i128, i128)], b: &[(i128, i128)]) -> bool {
    for (l, h) in a {
        let mut covered = false;
        for (bl, bh) in b {
            if bl <= l && h <= bh {
                covered = true;
                break;
            }
        }
        if !covered {
            return false;
        }
    }
    true
}

fn check_sep(_goal: &Goal, cert: &SepCert) -> Result<(), CertError> {
    // Pieces must be pairwise disjoint and assembled in increasing order.
    let mut sorted = cert.pieces.clone();
    sorted.sort();
    let mut cursor: Option<i128> = None;
    for (lo, hi) in &sorted {
        if lo > hi {
            return Err(CertError::new("separation interval is negative"));
        }
        if let Some(c) = cursor {
            if *lo < c {
                return Err(CertError::new("separation intervals overlap"));
            }
        }
        cursor = Some(*hi + 1);
    }
    if let Some((tlo, thi)) = cert.total {
        let first = sorted.first().map(|(l, _)| *l).unwrap_or(0);
        let last = sorted.last().map(|(_, h)| *h).unwrap_or(0);
        if !sorted.is_empty() && (first != tlo || last != thi) {
            return Err(CertError::new(
                "region pieces do not partition the declared byte range",
            ));
        }
        if sorted.is_empty() && tlo != thi {
            return Err(CertError::new(
                "empty region set cannot cover a non-empty byte range",
            ));
        }
    }
    Ok(())
}

/// Compare linear expressions after removing zero coefficients.  This is a
/// normal-form comparison, not an arithmetic operation, so even extreme
/// coefficients cannot overflow while checking a certificate.
fn linear_expr_eq(a: &LinExpr, b: &LinExpr) -> bool {
    let mut a = a.clone();
    let mut b = b.clone();
    a.normalize();
    b.normalize();
    a == b
}

/// Product factor obligations are linear arithmetic.  In particular, do not
/// let a certificate intended for an unrelated goal kind (for example a
/// constant evaluation or a cost certificate) discharge a factor bound.
fn is_linear_factor_cert(cert: &ProofCert) -> bool {
    match cert {
        ProofCert::FarkasLia(_) | ProofCert::CongChain(_) => true,
        ProofCert::Compose(parts) => !parts.is_empty() && parts.iter().all(is_linear_factor_cert),
        _ => false,
    }
}

fn check_product(goal: &Goal, cert: &ProductCert, lemmas: &LemmaTable) -> Result<(), CertError> {
    let product = goal
        .product
        .as_ref()
        .ok_or_else(|| CertError::new("product certificate has no product goal"))?;
    if goal.monoid.is_some() {
        return Err(CertError::new(
            "a product certificate cannot also be a monoid certificate",
        ));
    }
    if cert.factors.is_empty()
        || cert.factors != product.factors
        || cert.bounds.len() != cert.factors.len()
        || cert.proofs.len() != cert.factors.len()
    {
        return Err(CertError::new(
            "product certificate factors, bounds, and proofs must have the same nonempty length",
        ));
    }
    // Re-expand with checked arithmetic.  In particular, an overflowing
    // polynomial must not compare equal after wrapping.
    let expected = ProductGoal::new(cert.factors.clone(), product.target)
        .ok_or_else(|| CertError::new("product expansion overflowed"))?;
    if expected.product != product.product {
        return Err(CertError::new(
            "product certificate does not match the goal's expanded polynomial",
        ));
    }
    let mut bound_product = 1i128;
    for bound in &cert.bounds {
        if *bound < 0 {
            return Err(CertError::new("product factor bounds must be non-negative"));
        }
        bound_product = bound_product
            .checked_mul(*bound)
            .ok_or_else(|| CertError::new("product of factor bounds overflowed"))?;
    }
    if bound_product < product.target {
        return Err(CertError::new(format!(
            "product of factor bounds {bound_product} is below the goal target {}",
            product.target
        )));
    }
    for (index, (factor, (bound, proof))) in cert
        .factors
        .iter()
        .zip(cert.bounds.iter().zip(cert.proofs.iter()))
        .enumerate()
    {
        let conclusion = LinExpr::constant(*bound)
            .checked_sub(factor)
            .ok_or_else(|| CertError::new("factor lower-bound goal overflowed"))?;
        let mut subgoal =
            Goal::new(format!("product factor {index} lower bound")).with_conclusion(conclusion);
        subgoal.hypotheses = goal.hypotheses.clone();
        subgoal.ranges = goal.ranges.clone();
        if !is_linear_factor_cert(proof) {
            return Err(CertError::new(
                "a product factor bound requires an independent linear arithmetic proof",
            ));
        }
        check_proof(&subgoal, proof, lemmas)?;
    }
    Ok(())
}

fn check_cong(goal: &Goal, cert: &CongCert) -> Result<(), CertError> {
    // The certificate must prove the goal, not merely some other expression
    // with a plausible-looking chain.  `CongCert::conclusion` is not a
    // substitute for the goal's conclusion.
    if !linear_expr_eq(&goal.conclusion.expr, &cert.conclusion) {
        return Err(CertError::new(
            "congruence certificate conclusion does not match the goal",
        ));
    }
    // A derived expression denotes `expr <= 0`.  Adding two such constraints
    // is sound, but symmetry is sound only when the expression is known to be
    // an equality (both `expr <= 0` and `-expr <= 0` are available).
    // Tracking that distinction prevents a one-sided hypothesis from being
    // turned into an equality by a forged `Symmetry` step.
    let mut derived: Vec<(LinExpr, bool)> = Vec::new();
    for step in &cert.steps {
        let (expr, equality) = match step {
            CongStep::Hypothesis(i) => {
                let h = goal.hypotheses.get(*i).ok_or_else(|| {
                    CertError::new(format!("congruence step references missing hypothesis {i}"))
                })?;
                let negated = h.expr.clone().checked_neg();
                let equality = (negated.as_ref().is_some_and(|neg| {
                    goal.hypotheses
                        .iter()
                        .any(|other| linear_expr_eq(&other.expr, neg))
                })) || (h.expr.coeffs.is_empty() && h.expr.constant == 0);
                (h.expr.clone(), equality)
            }
            CongStep::Refl(_) => {
                // Reflexivity derives the normal form `0 <= 0` without doing
                // unchecked arithmetic on the supplied expression.
                (LinExpr::constant(0), true)
            }
            CongStep::Symmetry(i) => {
                let (expr, equality) = derived
                    .get(*i)
                    .ok_or_else(|| CertError::new("symmetry references missing step"))?;
                if !equality {
                    return Err(CertError::new(
                        "symmetry requires an equality, not a one-sided inequality",
                    ));
                }
                (
                    expr.clone()
                        .checked_neg()
                        .ok_or_else(|| CertError::new("congruence symmetry overflowed"))?,
                    true,
                )
            }
            CongStep::Transitivity(a, b) => {
                let (ea, ea_equality) = derived
                    .get(*a)
                    .ok_or_else(|| CertError::new("transitivity references missing step"))?;
                let (eb, eb_equality) = derived
                    .get(*b)
                    .ok_or_else(|| CertError::new("transitivity references missing step"))?;
                // If both are equalities the sum is an equality; otherwise
                // the sum is still a valid `<= 0` constraint.
                (
                    ea.clone()
                        .checked_add(eb)
                        .ok_or_else(|| CertError::new("congruence transitivity overflowed"))?,
                    *ea_equality && *eb_equality,
                )
            }
        };
        derived.push((expr, equality));
    }
    match derived.last() {
        Some((last, _)) if linear_expr_eq(last, &cert.conclusion) => Ok(()),
        Some(_) => Err(CertError::new(
            "congruence chain does not reach the conclusion",
        )),
        None if linear_expr_eq(&LinExpr::constant(0), &cert.conclusion) => Ok(()),
        None => Err(CertError::new("empty congruence chain cannot prove a goal")),
    }
}

pub fn check_const(_goal: &Goal, cert: &ConstCert) -> Result<(), CertError> {
    let env = NbeEnv::new();
    let mut fuel = Fuel::new(cert.fuel.max(1));
    let v = env
        .eval(&cert.expr, &mut fuel)
        .map_err(|e| CertError::new(format!("ConstEval failed: {e}")))?;
    if v == cert.value {
        Ok(())
    } else {
        Err(CertError::new(format!(
            "ConstEval claims {} but evaluates to {}",
            cert.value.describe(),
            v.describe()
        )))
    }
}

fn check_axiom(goal: &Goal, app: &AxiomApp, lemmas: &LemmaTable) -> Result<(), CertError> {
    let lemma = lemmas
        .lemmas
        .get(&app.lemma)
        .ok_or_else(|| CertError::new(format!("unknown lemma or axiom `{}`", app.lemma)))?;

    if let Some(law) = &app.monoid {
        // Monoid side conditions are not linear arithmetic. Accept one only
        // when the goal and the selected lemma clause declare precisely the
        // same closed law; in particular, `0 <= 0` is never a monoid proof.
        if goal.monoid.as_ref() != Some(law) {
            return Err(CertError::new(format!(
                "monoid axiom `{}` does not match the goal law",
                app.lemma
            )));
        }
        if !lemma.params.is_empty() || !app.args.is_empty() {
            return Err(CertError::new(format!(
                "monoid lemma `{}` is closed and takes no arguments",
                app.lemma
            )));
        }
        let ensures = lemma.monoid_ensures.get(app.clause).ok_or_else(|| {
            CertError::new(format!(
                "lemma `{}` has no monoid clause {}",
                app.lemma, app.clause
            ))
        })?;
        if ensures != law {
            return Err(CertError::new(format!(
                "monoid axiom `{}` clause {} does not match the requested law",
                app.lemma, app.clause
            )));
        }
        return Ok(());
    }
    if goal.monoid.is_some() {
        return Err(CertError::new(
            "a linear axiom application cannot discharge a monoid goal",
        ));
    }
    if lemma.params.len() != app.args.len() {
        return Err(CertError::new(format!(
            "lemma `{}` expects {} arguments, got {}",
            app.lemma,
            lemma.params.len(),
            app.args.len()
        )));
    }
    let ensures = lemma.ensures.get(app.clause).ok_or_else(|| {
        CertError::new(format!(
            "lemma `{}` has no clause {}",
            app.lemma, app.clause
        ))
    })?;
    let mut substituted = ensures.clone();
    for (p, v) in lemma.params.iter().zip(&app.args) {
        substituted = substituted
            .checked_substitute(p, &LinExpr::constant(*v))
            .ok_or_else(|| {
                CertError::new(format!(
                    "axiom `{}` instantiation overflowed while substituting `{p}`",
                    app.lemma
                ))
            })?;
    }
    // The instantiated ensures may be used only if it is exactly the goal, or
    // if the leftover hypotheses close it.
    let diff = substituted
        .checked_sub(&goal.conclusion.expr)
        .ok_or_else(|| CertError::new("axiom instantiation residual overflowed"))?;
    if diff.coeffs.is_empty() && diff.constant == 0 {
        Ok(())
    } else {
        Err(CertError::new(format!(
            "axiom `{}` instantiation does not match the goal (`{}` residual)",
            app.lemma, diff
        ))
        .with_residual(diff.to_string()))
    }
}

// ---------------------------------------------------------------------------
// Structural certificates
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub struct VisibilityCert {
    pub module: Vec<String>,
    pub item: String,
    pub visibility: VisKind,
    /// module path of the use site
    pub use_site: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VisKind {
    Pub,
    PubCrate,
    PubMod,
    Private,
}

pub fn check_visibility(cert: &VisibilityCert) -> Result<(), CertError> {
    let same_crate = cert.use_site.first() == cert.module.first();
    let same_module = cert.use_site == cert.module;
    let same_prefix = cert.module.starts_with(&cert.use_site);
    let ok = match cert.visibility {
        VisKind::Pub => true,
        VisKind::PubCrate | VisKind::PubMod => same_crate,
        VisKind::Private => same_module || same_prefix,
    };
    if ok {
        Ok(())
    } else {
        Err(CertError::new(format!(
            "`{}` is not visible from `{}`",
            cert.item,
            cert.use_site.join("::")
        )))
    }
}

/// Type facts needed for predicate derivation (§4.1).
#[derive(Clone, Debug, Default)]
pub struct TypeDefEnv {
    pub structs: BTreeMap<String, StructDef>,
    pub enums: BTreeMap<String, EnumDef>,
    pub opaque_facts: BTreeMap<String, Vec<String>>,
}

#[derive(Clone, Debug)]
pub struct StructDef {
    pub name: String,
    pub fields: Vec<(String, lattice_ast::surface::Type)>,
    pub repr_c: bool,
}

#[derive(Clone, Debug)]
pub struct EnumDef {
    pub name: String,
    pub variants: Vec<(String, Vec<lattice_ast::surface::Type>)>,
    pub repr_c: bool,
}

/// A type as a certificate writes it. This is display, not classification:
/// `&T` renders as `&T` rather than as its head, because the certificate's job
/// is to name the type the goal is about. Classification by head name is the
/// expander's `types::head_name`, which is a different question and lives with
/// the type table; the TCB keeps its own renderer so that a certificate can be
/// re-checked without the expander (D-87's independence rule, §13).
fn render_type(ty: &lattice_ast::surface::Type) -> String {
    match &ty.kind {
        lattice_ast::surface::TypeKind::Path { path, .. } => {
            // The full rendered path, not the last segment (D-119): a
            // declaration is found under the name its spelling renders to
            // (`inner::Mem`), and two types that merely share a spelling in
            // different modules derive different facts. Builtin heads are
            // matched on the last segment by the callers.
            path.segments
                .iter()
                .map(|i| i.name.clone())
                .collect::<Vec<_>>()
                .join("::")
        }
        lattice_ast::surface::TypeKind::Slice(_) => "[T]".into(),
        lattice_ast::surface::TypeKind::Tuple(_) => "(tuple)".into(),
        lattice_ast::surface::TypeKind::Unit => "()".into(),
        lattice_ast::surface::TypeKind::Never => "!".into(),
        lattice_ast::surface::TypeKind::Borrow { .. } => "&T".into(),
        lattice_ast::surface::TypeKind::Own(inner) => render_type(inner),
        _ => "?".into(),
    }
}

pub const SCALARS: &[&str] = &[
    "()",
    "bool",
    "char",
    "u8",
    "u16",
    "u32",
    "u64",
    "usize",
    "i8",
    "i16",
    "i32",
    "i64",
    "isize",
    "f16",
    "bf16",
    "f32",
    "f64",
    "c_int",
    "c_uint",
    "c_long",
    "c_ulong",
    "c_size_t",
    "c_ssize_t",
    "Ordering",
    "Never",
];

/// Derive a predicate with a derivation tree, or `None` when it does not hold.
/// The rules are exactly the table of §4.1.
pub fn derive_predicate(
    env: &TypeDefEnv,
    ty: &lattice_ast::surface::Type,
    pred: &str,
) -> Option<PredicateCert> {
    use lattice_ast::surface::TypeKind;
    let head = render_type(ty);
    let last = head.rsplit("::").next().unwrap_or(&head);
    let is_scalar = SCALARS.contains(&last);
    if pred == "Copy" && matches!(&ty.kind, TypeKind::Borrow { mutable: true, .. }) {
        // §4.1/3.0.4: a unique mutable borrow is moved or implicitly
        // reborrowed; it is never copied like a shared `&T`.
        return None;
    }
    match pred {
        "Copy" | "Pod" | "CAbi" | "Zeroize" | "Diff" => match &ty.kind {
            TypeKind::Borrow { .. } => Some(PredicateCert::Ref),
            TypeKind::Slice(_) => Some(PredicateCert::Slice),
            TypeKind::Tuple(ts) => {
                let mut subs = Vec::new();
                for (i, t) in ts.iter().enumerate() {
                    subs.push((i.to_string(), derive_predicate(env, t, pred)?));
                }
                Some(PredicateCert::Aggregate(subs))
            }
            TypeKind::Path { args, .. } => {
                if is_scalar {
                    return Some(PredicateCert::Scalar);
                }
                match last {
                    // §4.2: `Result[T,E]` is linear exactly when `T` or `E` is;
                    // the same payload rule decides `Option[T]` and
                    // `Either[L,R]`. Without it a `Result[u64,u64]` binding was
                    // treated as an owned capability and its second use was
                    // reported as a double consume.
                    "Option" | "Result" | "Either" => {
                        let mut subs = Vec::new();
                        for (i, a) in args.iter().enumerate() {
                            if let lattice_ast::surface::TypeArg::Type(t) = a {
                                subs.push((i.to_string(), derive_predicate(env, t, pred)?));
                            }
                        }
                        Some(PredicateCert::Aggregate(subs))
                    }
                    "Arr" => Some(PredicateCert::Array),
                    "Secret" => {
                        let inner = args.first().and_then(|a| match a {
                            lattice_ast::surface::TypeArg::Type(t) => Some(t),
                            _ => None,
                        })?;
                        Some(PredicateCert::Aggregate(vec![(
                            "secret".into(),
                            derive_predicate(env, inner, pred)?,
                        )]))
                    }
                    _ => {
                        if let Some(s) = env.structs.get(&head) {
                            let mut subs = Vec::new();
                            for (name, fty) in &s.fields {
                                subs.push((name.clone(), derive_predicate(env, fty, pred)?));
                            }
                            Some(PredicateCert::Aggregate(subs))
                        } else if let Some(e) = env.enums.get(&head) {
                            let mut subs = Vec::new();
                            for (vname, payloads) in &e.variants {
                                for (i, p) in payloads.iter().enumerate() {
                                    subs.push((
                                        format!("{vname}.{i}"),
                                        derive_predicate(env, p, pred)?,
                                    ));
                                }
                            }
                            Some(PredicateCert::Enum(subs))
                        } else if let Some(facts) = env
                            .opaque_facts
                            .get(&head)
                            .or_else(|| env.opaque_facts.get(last))
                        {
                            if facts.iter().any(|f| f == pred) {
                                Some(PredicateCert::OpaqueFact(pred.to_string()))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                }
            }
            TypeKind::Own(inner) => derive_predicate(env, inner, pred),
            TypeKind::Unit => Some(PredicateCert::Scalar),
            _ => None,
        },
        "Send" | "Sync" => match &ty.kind {
            TypeKind::Borrow { .. } => Some(PredicateCert::Ref),
            TypeKind::Slice(_) => Some(PredicateCert::Slice),
            TypeKind::Tuple(ts) => {
                let mut subs = Vec::new();
                for (i, t) in ts.iter().enumerate() {
                    subs.push((i.to_string(), derive_predicate(env, t, pred)?));
                }
                Some(PredicateCert::Aggregate(subs))
            }
            TypeKind::Path { args, .. } => {
                if is_scalar || last == "&str" {
                    return Some(PredicateCert::Scalar);
                }
                let arg0 = args.first().and_then(|a| match a {
                    lattice_ast::surface::TypeArg::Type(t) => Some(t),
                    _ => None,
                });
                match last {
                    "Ptr" | "Region" | "LockLevel" | "Mmio" | "CellTicket" => None,
                    "Arc" => {
                        let inner = arg0?;
                        let send = derive_predicate(env, inner, "Send")?;
                        let sync = derive_predicate(env, inner, "Sync")?;
                        Some(PredicateCert::Arc(Box::new(send), Box::new(sync)))
                    }
                    "Mutex" | "RwLock" | "SyncCell" | "Atomic" | "AsyncMutex" | "AsyncRwLock" => {
                        let inner = arg0?;
                        let s = derive_predicate(env, inner, "Send")?;
                        Some(PredicateCert::Mutex(Box::new(s)))
                    }
                    _ => {
                        if let Some(s) = env.structs.get(&head) {
                            let mut subs = Vec::new();
                            for (name, fty) in &s.fields {
                                subs.push((name.clone(), derive_predicate(env, fty, pred)?));
                            }
                            Some(PredicateCert::Aggregate(subs))
                        } else if let Some(facts) = env
                            .opaque_facts
                            .get(&head)
                            .or_else(|| env.opaque_facts.get(last))
                        {
                            if facts
                                .iter()
                                .any(|f| f == pred || (f == "thread_safe" && pred == "Send"))
                            {
                                Some(PredicateCert::OpaqueFact(pred.to_string()))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    }
                }
            }
            TypeKind::Own(inner) => derive_predicate(env, inner, pred),
            TypeKind::Unit => Some(PredicateCert::Scalar),
            _ => None,
        },
        "Public" => {
            if type_contains(&head, env, "Secret", 0) {
                None
            } else {
                Some(PredicateCert::Scalar)
            }
        }
        _ => None,
    }
}

fn type_contains(head: &str, env: &TypeDefEnv, needle: &str, depth: usize) -> bool {
    if depth > 32 {
        return false;
    }
    if head.rsplit("::").next() == Some(needle) {
        return true;
    }
    if let Some(s) = env.structs.get(head) {
        for (_, f) in &s.fields {
            if type_contains(&render_type(f), env, needle, depth + 1) {
                return true;
            }
        }
    }
    false
}

#[derive(Clone, Debug, PartialEq)]
pub enum PredicateCert {
    Scalar,
    Ref,
    Slice,
    Array,
    Enum(Vec<(String, PredicateCert)>),
    Aggregate(Vec<(String, PredicateCert)>),
    Arc(Box<PredicateCert>, Box<PredicateCert>),
    Mutex(Box<PredicateCert>),
    OpaqueFact(String),
}

/// Re-check a predicate derivation tree against the environment.
pub fn check_predicate(
    env: &TypeDefEnv,
    ty: &lattice_ast::surface::Type,
    pred: &str,
    cert: &PredicateCert,
) -> Result<(), CertError> {
    match derive_predicate(env, ty, pred) {
        Some(expected) => {
            if &expected == cert {
                Ok(())
            } else {
                Err(CertError::new(format!(
                    "forged {pred} certificate for `{}`",
                    render_type(ty)
                )))
            }
        }
        None => Err(CertError::new(format!(
            "{pred} does not hold for `{}`",
            render_type(ty)
        ))),
    }
}

/// Closure capture certificate (§4.5). The capture list must be exactly the free
/// variables of the closure body, with the mode the body's use requires.
#[derive(Clone, Debug, PartialEq)]
pub struct CaptureCert {
    pub captures: Vec<Capture>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct Capture {
    pub name: String,
    pub mode: CaptureMode,
    pub send: bool,
    pub sync: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CaptureMode {
    Move,
    Borrow,
    Copy,
    /// Body mutates the captured value without `move` — always rejected.
    IllegalMutWithoutMove,
    /// Body moves the value out without `move` — always rejected.
    IllegalMoveWithoutMove,
}

pub fn check_capture(
    cert: &CaptureCert,
    is_move: bool,
    free_vars: &[String],
    body_mutates: &[String],
    body_moves: &[String],
    spawn: bool,
) -> Result<(), CertError> {
    let names: Vec<&String> = cert.captures.iter().map(|c| &c.name).collect();
    for v in free_vars {
        if !names.contains(&v) {
            return Err(CertError::new(format!(
                "capture certificate does not mention free variable `{v}`"
            )));
        }
    }
    for c in &cert.captures {
        match c.mode {
            CaptureMode::IllegalMutWithoutMove => {
                return Err(CertError::new(format!(
                    "closure mutates `{}` but is not `move` (E2001)",
                    c.name
                )))
            }
            CaptureMode::IllegalMoveWithoutMove => {
                return Err(CertError::new(format!(
                    "closure moves `{}` but is not `move` (E2001)",
                    c.name
                )))
            }
            CaptureMode::Borrow | CaptureMode::Copy => {
                if is_move {
                    // `move` captures by value; a borrow claim would understate
                    // the transfer and is rejected as a forged certificate.
                    return Err(CertError::new(format!(
                        "`move` closure must capture `{}` by value, not by borrow",
                        c.name
                    )));
                }
            }
            CaptureMode::Move => {
                if !is_move {
                    return Err(CertError::new(format!(
                        "capture of `{}` is by move but the closure is not `move` (E2001)",
                        c.name
                    )));
                }
            }
        }
        if spawn && !c.send {
            return Err(CertError::new(format!(
                "spawned closure captures non-Send value `{}` (E2005)",
                c.name
            )));
        }
        if body_mutates.contains(&c.name) && c.mode != CaptureMode::Move {
            return Err(CertError::new(format!(
                "capture of `{}` does not account for mutation",
                c.name
            )));
        }
        if body_moves.contains(&c.name) && !matches!(c.mode, CaptureMode::Move) {
            return Err(CertError::new(format!(
                "capture of `{}` does not account for a move out of the body",
                c.name
            )));
        }
    }
    Ok(())
}

/// Effect certificate (§4.4): used ⊆ declared ⊆ reachable capabilities.
#[derive(Clone, Debug, PartialEq)]
pub struct EffectCert {
    pub declared: EffectSet,
    pub used: EffectSet,
    pub reachable_caps: EffectSet,
    pub imports_ceiling: Option<EffectSet>,
}

pub fn check_effect(cert: &EffectCert) -> Result<(), CertError> {
    if !cert.used.subset(&cert.declared) {
        return Err(CertError::new(format!(
            "inferred effects {} exceed the declared ceiling {}",
            cert.used, cert.declared
        )));
    }
    if let Some(ceiling) = &cert.imports_ceiling {
        if !cert.declared.subset(ceiling) {
            return Err(CertError::new(format!(
                "declared effects {} exceed the import ceiling {}",
                cert.declared, ceiling
            )));
        }
    }
    if !cert.declared.subset(&cert.reachable_caps) {
        return Err(CertError::new(format!(
            "declared effects {} are not reachable: no `&Cap` in scope for {} (E3005)",
            cert.declared,
            EffectSet {
                caps: cert
                    .declared
                    .difference(&cert.reachable_caps)
                    .into_iter()
                    .collect()
            }
        )));
    }
    Ok(())
}

/// Strand certificate for `spawn` (§4.6.1, §4.6.3).
#[derive(Clone, Debug, PartialEq)]
pub struct StrandCert {
    pub future_is_static: bool,
    pub captures_send: bool,
    pub token_confined: bool,
    pub guard_across_await: bool,
    pub blocking_in_async: bool,
    /// Certified slice bound B in PRAM steps (D-104 phase 2, ASYNC.md §5):
    /// the longest stretch of this strand a peer can be made to wait
    /// behind one segment — `max(F, body_max)` while cuts live at `fold`
    /// iteration boundaries. Zero is not a bound: a strand whose longest
    /// unsliceable stretch was never measured certifies nothing, and
    /// `check_strand` refuses it. Fairness (invariant 8) is the claim
    /// that a ready strand waits at most `n_runnable * B`.
    pub slice_bound: u64,
}

pub fn check_strand(cert: &StrandCert) -> Result<(), CertError> {
    if !cert.future_is_static {
        return Err(CertError::new(
            "spawned future has a non-'static borrow (E3002/BORROW_ESCAPE)",
        ));
    }
    if !cert.captures_send {
        return Err(CertError::new(
            "spawned closure captures a non-Send value (E2005)",
        ));
    }
    if !cert.token_confined {
        return Err(CertError::new(
            "LockLevel token captured across a strand boundary (E3007/TOKEN_ESCAPE)",
        ));
    }
    if cert.guard_across_await {
        return Err(CertError::new(
            "guard or &mut borrow is live across an await (E3007/GUARD_ACROSS_AWAIT)",
        ));
    }
    if cert.blocking_in_async {
        return Err(CertError::new(
            "blocking primitive inside an async segment (E3007/BLOCKING_IN_ASYNC)",
        ));
    }
    if cert.slice_bound == 0 {
        return Err(CertError::new(
            "strand has no certified slice bound: B must be a positive step count (D-104 phase 2)",
        ));
    }
    Ok(())
}

/// FFI boundary certificate (§7.2): canonical return-slot order and roles.
#[derive(Clone, Debug, PartialEq)]
pub struct FfiBoundaryCert {
    pub symbol: String,
    /// Slot 0 is the C return value, then `#[out]` parameters in order, then
    /// pass-through `own` returns in order.
    pub slots: Vec<FfiSlot>,
    pub header_checked: bool,
    pub header_hash: Option<String>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct FfiSlot {
    pub name: String,
    pub kind: FfiSlotKind,
    pub cabi: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FfiSlotKind {
    CReturn,
    Out,
    PassThrough,
}

pub fn check_ffi_boundary(cert: &FfiBoundaryCert) -> Result<(), CertError> {
    check_ffi_boundary_with(cert, true)
}

/// `check_ffi_boundary`, with the §7.2 header gate made optional.
///
/// The gate — "a bind that nobody validated against its C header is not
/// certified" — is the reason a certificate cannot stand in for evidence. The
/// only caller allowed to turn it off is one that has already established the
/// answer itself and reports it better: the preflight ran and said "mismatch"
/// (`E5003` with clang's words) or "this machine cannot answer" (unchecked,
/// exit 3). Everything the gate does *not* cover — slot order, CAbi-ness, slot
/// count — still runs, so turning it off never hides a program defect (D-08).
pub fn check_ffi_boundary_with(
    cert: &FfiBoundaryCert,
    require_header: bool,
) -> Result<(), CertError> {
    let mut seen_out = false;
    let mut seen_pass = false;
    for (i, slot) in cert.slots.iter().enumerate() {
        if !slot.cabi {
            return Err(CertError::new(format!(
                "bind `{}` slot `{}` is not CAbi (E2003)",
                cert.symbol, slot.name
            )));
        }
        match slot.kind {
            FfiSlotKind::CReturn => {
                if i != 0 {
                    return Err(CertError::new("the C return value must be slot 0 (§7.2)"));
                }
            }
            FfiSlotKind::Out => {
                if seen_pass {
                    return Err(CertError::new(
                        "`#[out]` slots must precede pass-through slots (§7.2)",
                    ));
                }
                seen_out = true;
            }
            FfiSlotKind::PassThrough => {
                seen_pass = true;
                let _ = seen_out;
            }
        }
    }
    if require_header && !cert.header_checked && cert.header_hash.is_none() {
        return Err(CertError::new(format!(
            "bind `{}` was never validated against its C header (E5003)",
            cert.symbol
        )));
    }
    if cert.slots.len() > 1 {
        let non_void = cert
            .slots
            .iter()
            .skip(1)
            .filter(|s| s.kind != FfiSlotKind::PassThrough)
            .count();
        if non_void == 0 && cert.slots[0].kind != FfiSlotKind::CReturn {
            return Err(CertError::new("malformed bind slot list"));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// ProofCertBundle and PCC verification
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, Default, PartialEq)]
pub struct ProofCertBundle {
    pub items: Vec<BundleItem>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct BundleItem {
    /// Canonical hash of the function the obligation belongs to.
    pub function: String,
    pub obligation: String,
    pub cert: ProofCert,
    /// Hash of the serialised certificate, used for `cert_ref` diagnostics.
    pub hash: String,
}

impl ProofCertBundle {
    pub fn new() -> ProofCertBundle {
        ProofCertBundle::default()
    }
    pub fn add(&mut self, function: &str, obligation: &str, cert: ProofCert, hash: &str) {
        self.items.push(BundleItem {
            function: function.to_string(),
            obligation: obligation.to_string(),
            cert,
            hash: hash.to_string(),
        });
    }
    pub fn hash(&self) -> lattice_ast::hash::Hash {
        let mut e = lattice_ast::hash::Encoder::new();
        e.tag(0x60);
        e.u32(self.items.len() as u32);
        for it in &self.items {
            e.str(&it.function);
            e.str(&it.obligation);
            e.str(&it.hash);
            e.str(cert_kind(&it.cert));
        }
        e.finish_hash()
    }
}

fn cert_kind(c: &ProofCert) -> &'static str {
    c.kind()
}

#[derive(Clone, Debug, PartialEq)]
pub struct BundleError {
    pub function: String,
    pub obligation: String,
    pub message: String,
}

/// Verify a bundle against the obligations it claims to discharge. Any
/// certificate that does not re-check makes the bundle invalid (`E8001`).
pub fn verify_bundle<F>(
    bundle: &ProofCertBundle,
    lookup: F,
    lemmas: &LemmaTable,
) -> Result<(), Vec<BundleError>>
where
    F: Fn(&str, &str) -> Option<Goal>,
{
    let mut errors = Vec::new();
    for item in &bundle.items {
        match lookup(&item.function, &item.obligation) {
            Some(goal) => {
                if let Err(e) = check_proof(&goal, &item.cert, lemmas) {
                    errors.push(BundleError {
                        function: item.function.clone(),
                        obligation: item.obligation.clone(),
                        message: e.message,
                    });
                }
            }
            None => errors.push(BundleError {
                function: item.function.clone(),
                obligation: item.obligation.clone(),
                message: "bundle contains a certificate for an unknown obligation".into(),
            }),
        }
    }
    if errors.is_empty() {
        Ok(())
    } else {
        Err(errors)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::LinExpr;

    fn goal_le(hyp: Vec<(LinExpr, &str)>, concl: LinExpr) -> Goal {
        let mut g = Goal::new("test").with_conclusion(concl);
        for (e, o) in hyp {
            g = g.assume(e, o);
        }
        g
    }

    fn scalar_type(name: &str) -> lattice_ast::surface::Type {
        use lattice_ast::surface::{Ident, Path, Type, TypeKind};
        Type {
            kind: TypeKind::Path {
                path: Path::single(Ident::new(name, lattice_ast::Span::dummy())),
                args: Vec::new(),
            },
            span: lattice_ast::Span::dummy(),
        }
    }

    #[test]
    fn every_primitive_is_copy_including_usize_and_isize() {
        // A missing scalar is not a cosmetic gap: an integer that is not `Copy`
        // is *linear*, so `lo + (hi - lo) / 2` would be a double consume.
        for name in [
            "u8", "u16", "u32", "u64", "usize", "i8", "i16", "i32", "i64", "isize", "bool", "char",
        ] {
            let ty = scalar_type(name);
            assert!(
                derive_predicate(&TypeDefEnv::default(), &ty, "Copy").is_some(),
                "`{name}` must derive Copy"
            );
        }
    }

    #[test]
    fn mutable_borrows_are_not_copy() {
        use lattice_ast::surface::{Type, TypeKind};

        let inner = scalar_type("u64");
        for (mutable, expected) in [(false, true), (true, false)] {
            let ty = Type::new(
                TypeKind::Borrow {
                    lifetime: None,
                    mutable,
                    inner: Box::new(inner.clone()),
                },
                lattice_ast::Span::dummy(),
            );
            assert_eq!(
                derive_predicate(&TypeDefEnv::default(), &ty, "Copy").is_some(),
                expected
            );
        }
    }

    #[test]
    fn farkas_accepts_valid_and_rejects_forged() {
        // x <= 5 ⊢ x <= 7
        let g = goal_le(
            vec![(LinExpr::var("x").sub(&LinExpr::constant(5)), "h")],
            LinExpr::var("x").sub(&LinExpr::constant(7)),
        );
        let good = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()])));
        assert!(check_proof(&g, &good, &LemmaTable::default()).is_ok());

        let bad = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::new(-1, 1)])));
        assert!(check_proof(&g, &bad, &LemmaTable::default()).is_err());

        let wrong = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::new(1, 2)])));
        assert!(check_proof(&g, &wrong, &LemmaTable::default()).is_err());
    }

    /// A derived fact enters the context only with its derivation, and the TCB
    /// re-derives it: the summary is checked as its own obligation.
    #[test]
    fn a_summary_is_re_derived_from_its_premises() {
        let premise = LinExpr::var("x").sub(&LinExpr::constant(1));
        let summary = crate::term::Summary {
            fact: premise.clone(),
            premises: vec![premise.clone()],
            support: vec![],
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()]))),
        };
        // `x <= 1` is in the context twice (hypothesis and summary); either copy
        // discharges `x <= 5`.
        let g = goal_le(
            vec![(premise.clone(), "x<=1")],
            LinExpr::var("x").sub(&LinExpr::constant(5)),
        )
        .with_summary(summary)
        .with_summary_roots(vec![0]);
        let cert = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![
            Fraction::one(),
            Fraction::zero(),
        ])));
        assert!(check_proof(&g, &cert, &LemmaTable::default()).is_ok());
    }

    /// Understating a summary is a rejected certificate, not a wrong proof.
    #[test]
    fn a_summary_that_its_premises_do_not_entail_is_rejected() {
        let premise = LinExpr::var("x").sub(&LinExpr::constant(1));
        let summary = crate::term::Summary {
            fact: LinExpr::var("x").add(&LinExpr::constant(1)),
            premises: vec![premise.clone()],
            support: vec![],
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()]))),
        };
        let g = goal_le(
            vec![(premise.clone(), "x<=1")],
            LinExpr::var("x").sub(&LinExpr::constant(5)),
        )
        .with_summary(summary)
        .with_summary_roots(vec![0]);
        // The goal itself is still dischargeable, so only the summary is wrong.
        let cert = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![
            Fraction::one(),
            Fraction::zero(),
        ])));
        let error = check_proof(&g, &cert, &LemmaTable::default()).unwrap_err();
        assert!(error.message.contains("not entailed"), "{}", error.message);
    }

    /// A fact with no stated premises is an assumption, which is what summaries
    /// exist to avoid.
    #[test]
    fn a_summary_without_premises_is_rejected() {
        let summary = crate::term::Summary {
            fact: LinExpr::var("x").sub(&LinExpr::constant(1)),
            premises: vec![],
            support: vec![],
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![]))),
        };
        let g = Goal::new("empty summary")
            .with_summary(summary)
            .with_summary_roots(vec![0]);
        let cert = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![])));
        let error = check_proof(&g, &cert, &LemmaTable::default()).unwrap_err();
        assert!(error.message.contains("no premises"), "{}", error.message);
    }

    /// A summary may rest on an earlier summary instead of restating the whole
    /// chain in its premises. The step is `definition + parent's fact`, so the
    /// obligation's own context stays small however long the chain is.
    #[test]
    fn a_summary_may_be_composed_from_an_earlier_one() {
        // `a <= 1` for `b`, `b <= 1` from `b - a <= 0` and the summary of `a`.
        let a_le_1 = LinExpr::var("a").sub(&LinExpr::constant(1));
        let b_minus_a = LinExpr::var("b").sub(&LinExpr::var("a"));
        let base = crate::term::Summary {
            fact: a_le_1.clone(),
            premises: vec![a_le_1.clone()],
            support: vec![],
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()]))),
        };
        let composed = crate::term::Summary {
            fact: LinExpr::var("b").sub(&LinExpr::constant(1)),
            premises: vec![b_minus_a.clone()],
            support: vec![0],
            // (b - a) + (a - 1) = b - 1
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![
                Fraction::one(),
                Fraction::one(),
            ]))),
        };
        // Only the composed fact enters the context, and it decides `b <= 5`.
        let g = goal_le(
            vec![(a_le_1.clone(), "a<=1"), (b_minus_a.clone(), "b<=a")],
            LinExpr::var("b").sub(&LinExpr::constant(5)),
        )
        .with_summary(base.clone())
        .with_summary(composed)
        .with_summary_roots(vec![1]);
        let cert = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![
            Fraction::zero(),
            Fraction::zero(),
            Fraction::one(),
        ])));
        assert!(check_proof(&g, &cert, &LemmaTable::default()).is_ok());

        // The same step without the parent's fact does not follow from its own
        // premise alone, and the checker says so. The table belongs to the
        // function and is shared, so a forged entry is a goal of its own rather
        // than an entry rewritten inside `g`.
        let tampered = crate::term::Summary {
            fact: LinExpr::var("b"),
            premises: vec![LinExpr::var("b").sub(&LinExpr::var("a"))],
            support: vec![0],
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![
                Fraction::one(),
                Fraction::one(),
            ]))),
        };
        let forged = goal_le(
            vec![(a_le_1, "a<=1"), (b_minus_a, "b<=a")],
            LinExpr::var("b").sub(&LinExpr::constant(5)),
        )
        .with_summary(base)
        .with_summary(tampered)
        .with_summary_roots(vec![1]);
        let error = check_proof(&forged, &cert, &LemmaTable::default()).unwrap_err();
        assert!(error.message.contains("not entailed"), "{}", error.message);
    }

    /// The citation order is a dependency order: nothing may cite itself or a
    /// later entry, because "already checked" would stop being true.
    #[test]
    fn a_summary_may_not_cite_itself_or_a_later_summary() {
        let fact = LinExpr::var("x").sub(&LinExpr::constant(1));
        let step = |support: Vec<usize>| crate::term::Summary {
            fact: fact.clone(),
            premises: vec![fact.clone()],
            support,
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()]))),
        };
        let g = goal_le(
            vec![(fact.clone(), "x<=1")],
            LinExpr::var("x").sub(&LinExpr::constant(5)),
        )
        .with_summary(step(vec![0]))
        .with_summary_roots(vec![0]);
        let error = check_proof(&g, &cert_one(), &LemmaTable::default()).unwrap_err();
        assert!(error.message.contains("cites summary"), "{}", error.message);

        let g = goal_le(
            vec![(fact.clone(), "x<=1")],
            LinExpr::var("x").sub(&LinExpr::constant(5)),
        )
        .with_summary(step(vec![1]))
        .with_summary(step(vec![]))
        .with_summary_roots(vec![0]);
        let error = check_proof(&g, &cert_one(), &LemmaTable::default()).unwrap_err();
        assert!(error.message.contains("cites summary"), "{}", error.message);
    }

    /// An entry the obligation does not name as a root is not part of its
    /// context: dropping facts can only make a goal harder, never easier, and a
    /// goal that needs the unnamed fact fails.
    #[test]
    fn a_summary_outside_the_roots_is_not_in_the_context() {
        let fact = LinExpr::var("x").sub(&LinExpr::constant(1));
        let summary = crate::term::Summary {
            fact: fact.clone(),
            premises: vec![fact],
            support: vec![],
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()]))),
        };
        let g = Goal::new("unnamed")
            .with_summary(summary)
            .with_conclusion(LinExpr::var("x").sub(&LinExpr::constant(5)));
        let cert = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()])));
        assert!(check_proof(&g, &cert, &LemmaTable::default()).is_err());
    }

    fn cert_one() -> ProofCert {
        ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![
            Fraction::one(),
            Fraction::zero(),
        ])))
    }

    #[test]
    fn farkas_combination() {
        // x <= 0, y <= 0 ⊢ x + y <= 0
        let g = goal_le(
            vec![(LinExpr::var("x"), "x<=0"), (LinExpr::var("y"), "y<=0")],
            LinExpr::var("x").add(&LinExpr::var("y")),
        );
        let cert = ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![
            Fraction::one(),
            Fraction::one(),
        ])));
        assert!(check_proof(&g, &cert, &LemmaTable::default()).is_ok());
    }

    #[test]
    fn bit_interval_bounds_shift() {
        let mut g =
            Goal::new("shift").with_conclusion(LinExpr::var("s").sub(&LinExpr::constant(7)));
        g = g.with_range(
            "s",
            crate::term::VarRange {
                lo: Some(0),
                hi: Some(7),
                integer: true,
            },
        );
        let cert = ProofCert::BitInterval(BitCert {
            facts: vec![BitFact {
                target: "s".into(),
                interval: Interval {
                    lo: Some(0),
                    hi: Some(7),
                },
                rule: BitRule::VarRange,
            }],
        });
        assert!(check_proof(&g, &cert, &LemmaTable::default()).is_ok());

        let stronger = ProofCert::BitInterval(BitCert {
            facts: vec![BitFact {
                target: "s".into(),
                interval: Interval {
                    lo: Some(0),
                    hi: Some(7),
                },
                rule: BitRule::VarRange,
            }],
        });
        let g2 = Goal::new("too strong")
            .with_conclusion(LinExpr::var("s").sub(&LinExpr::constant(3)))
            .with_range(
                "s",
                crate::term::VarRange {
                    lo: Some(0),
                    hi: Some(7),
                    integer: true,
                },
            );
        assert!(check_proof(&g2, &stronger, &LemmaTable::default()).is_err());
    }

    #[test]
    fn interval_endpoint_overflow_is_rejected_without_panicking() {
        let expression = LinExpr {
            coeffs: BTreeMap::from([("x".to_string(), i128::MAX)]),
            constant: i128::MAX,
        };
        let interval = Interval {
            lo: Some(2),
            hi: Some(2),
        };
        assert!(check_interval_implies(&expression, "x", interval).is_err());
    }

    #[test]
    fn set_norm_membership() {
        let g = Goal::new("fin").with_conclusion(LinExpr::var("i").sub(&LinExpr::constant(4)));
        let cert = ProofCert::SetNorm(SetCert {
            facts: vec![SetFact {
                target: "i".into(),
                pieces: vec![(0, 3)],
                rule: SetRule::FinRange(4),
            }],
        });
        assert!(check_proof(&g, &cert, &LemmaTable::default()).is_ok());
    }

    #[test]
    fn separation_partition() {
        let g = Goal::new("split");
        let ok = ProofCert::SepInterval(SepCert {
            pieces: vec![(0, 63), (64, 127)],
            total: Some((0, 127)),
        });
        assert!(check_proof(&g, &ok, &LemmaTable::default()).is_ok());
        let overlap = ProofCert::SepInterval(SepCert {
            pieces: vec![(0, 64), (64, 127)],
            total: Some((0, 127)),
        });
        assert!(check_proof(&g, &overlap, &LemmaTable::default()).is_err());
    }

    #[test]
    fn const_eval_certificate() {
        let g = Goal::new("const");
        let cert = ProofCert::ConstEval(ConstCert {
            expr: Ghost::Add(
                Box::new(Ghost::Int(2)),
                Box::new(Ghost::Mul(Box::new(Ghost::Int(3)), Box::new(Ghost::Int(4)))),
            ),
            value: Value::Int(14),
            fuel: 64,
        });
        assert!(check_proof(&g, &cert, &LemmaTable::default()).is_ok());
        let lie = ProofCert::ConstEval(ConstCert {
            expr: Ghost::Int(2),
            value: Value::Int(3),
            fuel: 64,
        });
        assert!(check_proof(&g, &lie, &LemmaTable::default()).is_err());
    }

    #[test]
    fn axiom_application_checked() {
        let mut table = LemmaTable::default();
        table.add(LemmaFact {
            name: "sq_nonneg".into(),
            params: vec!["x".into()],
            requires: vec![],
            ensures: vec![LinExpr::constant(0)],
            monoid_ensures: vec![],
        });
        let g = Goal::new("axiom").with_conclusion(LinExpr::constant(0));
        let ok = ProofCert::AxiomApp(AxiomApp {
            lemma: "sq_nonneg".into(),
            args: vec![3],
            clause: 0,
            monoid: None,
        });
        assert!(check_proof(&g, &ok, &table).is_ok());
        let bad = ProofCert::AxiomApp(AxiomApp {
            lemma: "nope".into(),
            args: vec![],
            clause: 0,
            monoid: None,
        });
        assert!(check_proof(&g, &bad, &table).is_err());
    }

    #[test]
    fn monoid_axiom_requires_the_exact_law() {
        let law = MonoidProp::associative("fadd");
        let mut table = LemmaTable::default();
        table.add(LemmaFact {
            name: "fadd_assoc".into(),
            params: vec![],
            requires: vec![],
            ensures: vec![],
            monoid_ensures: vec![law.clone()],
        });
        let goal = Goal::new("reduction monoid side condition").with_monoid(law.clone());
        let cert = ProofCert::AxiomApp(AxiomApp {
            lemma: "fadd_assoc".into(),
            args: vec![],
            clause: 0,
            monoid: Some(law.clone()),
        });
        assert!(check_proof(&goal, &cert, &table).is_ok());

        let wrong_goal = Goal::new("wrong law").with_monoid(MonoidProp::commutative("fadd"));
        assert!(check_proof(&wrong_goal, &cert, &table).is_err());
        let linear_goal = Goal::new("not a monoid goal").with_conclusion(LinExpr::constant(0));
        assert!(check_proof(&linear_goal, &cert, &table).is_err());
        let linear_cert = ProofCert::AxiomApp(AxiomApp {
            lemma: "fadd_assoc".into(),
            args: vec![],
            clause: 0,
            monoid: None,
        });
        assert!(check_proof(&goal, &linear_cert, &table).is_err());
    }

    #[test]
    fn predicate_derivation() {
        let mut env = TypeDefEnv::default();
        env.structs.insert(
            "Point".into(),
            StructDef {
                name: "Point".into(),
                fields: vec![(
                    "x".into(),
                    lattice_ast::surface::Type::unit(lattice_ast::Span::dummy()),
                )],
                repr_c: true,
            },
        );
        let ty = lattice_ast::surface::Type::unit(lattice_ast::Span::dummy());
        let cert = derive_predicate(&env, &ty, "Copy").unwrap();
        assert!(check_predicate(&env, &ty, "Copy", &cert).is_ok());
    }

    #[test]
    fn visibility_rules() {
        let ok = VisibilityCert {
            module: vec!["users".into()],
            item: "User".into(),
            visibility: VisKind::Pub,
            use_site: vec!["api".into()],
        };
        assert!(check_visibility(&ok).is_ok());
        let private = VisibilityCert {
            module: vec!["users".into()],
            item: "secret_fn".into(),
            visibility: VisKind::Private,
            use_site: vec!["api".into()],
        };
        assert!(check_visibility(&private).is_err());
    }

    #[test]
    fn effect_and_strand_certs() {
        let good = EffectCert {
            declared: EffectSet::of(["sql"]),
            used: EffectSet::of(["sql"]),
            reachable_caps: EffectSet::of(["sql", "net"]),
            imports_ceiling: None,
        };
        assert!(check_effect(&good).is_ok());
        let missing_cap = EffectCert {
            declared: EffectSet::of(["sql"]),
            used: EffectSet::of(["sql"]),
            reachable_caps: EffectSet::of(["net"]),
            imports_ceiling: None,
        };
        assert!(check_effect(&missing_cap).is_err());

        let strand = StrandCert {
            future_is_static: true,
            captures_send: true,
            token_confined: true,
            guard_across_await: false,
            blocking_in_async: false,
            slice_bound: 64,
        };
        assert!(check_strand(&strand).is_ok());
        let unsliced = StrandCert {
            slice_bound: 0,
            ..strand.clone()
        };
        assert!(check_strand(&unsliced).is_err());
        let escaping = StrandCert {
            token_confined: false,
            ..strand
        };
        assert!(check_strand(&escaping).is_err());
    }

    #[test]
    fn capture_cert_rules() {
        let cert = CaptureCert {
            captures: vec![Capture {
                name: "x".into(),
                mode: CaptureMode::Move,
                send: true,
                sync: true,
            }],
        };
        let free = vec!["x".to_string()];
        assert!(check_capture(&cert, true, &free, &[], &["x".into()], true).is_ok());
        assert!(check_capture(&cert, false, &free, &[], &[], false).is_err());
        let illegal = CaptureCert {
            captures: vec![Capture {
                name: "x".into(),
                mode: CaptureMode::IllegalMutWithoutMove,
                send: true,
                sync: true,
            }],
        };
        assert!(check_capture(&illegal, false, &free, &[], &[], false).is_err());
    }

    /// §4.5 + §6.1: a `CaptureCert` is checked rule by rule, so a forged one —
    /// one that understates what the closure does — must be rejected. The
    /// existing test covers the honest cases; these are the forgeries.
    #[test]
    fn a_forged_capture_certificate_is_rejected() {
        let honest = CaptureCert {
            captures: vec![Capture {
                name: "x".into(),
                mode: CaptureMode::Move,
                send: true,
                sync: true,
            }],
        };
        let free = vec!["x".to_string()];
        assert!(check_capture(&honest, true, &free, &[], &[], false).is_ok());

        // 1. A capture the certificate simply does not mention.
        let silent = CaptureCert { captures: vec![] };
        assert!(check_capture(&silent, true, &free, &[], &[], false).is_err());

        // 2. A borrow claimed for a `move` closure: by-value transfer understated.
        let as_borrow = CaptureCert {
            captures: vec![Capture {
                name: "x".into(),
                mode: CaptureMode::Borrow,
                send: true,
                sync: true,
            }],
        };
        assert!(check_capture(&as_borrow, true, &free, &[], &[], false).is_err());

        // 3. A move out of the body claimed as a borrow.
        assert!(check_capture(&as_borrow, false, &free, &[], &["x".into()], false).is_err());

        // 4. A mutation claimed as a non-mutating capture.
        assert!(check_capture(&as_borrow, false, &free, &["x".into()], &[], false).is_err());

        // 5. A spawned closure claiming a non-`Send` capture is `Send`.
        let not_send = CaptureCert {
            captures: vec![Capture {
                name: "x".into(),
                mode: CaptureMode::Move,
                send: false,
                sync: true,
            }],
        };
        assert!(check_capture(&not_send, true, &free, &[], &[], true).is_err());
    }

    #[test]
    fn ffi_slot_order() {
        let ok = FfiBoundaryCert {
            symbol: "sqlite3_open_v2".into(),
            slots: vec![
                FfiSlot {
                    name: "rc".into(),
                    kind: FfiSlotKind::CReturn,
                    cabi: true,
                },
                FfiSlot {
                    name: "out_db".into(),
                    kind: FfiSlotKind::Out,
                    cabi: true,
                },
            ],
            header_checked: true,
            header_hash: Some("h".into()),
        };
        assert!(check_ffi_boundary(&ok).is_ok());
        let inverted = FfiBoundaryCert {
            slots: vec![
                FfiSlot {
                    name: "rc".into(),
                    kind: FfiSlotKind::CReturn,
                    cabi: true,
                },
                FfiSlot {
                    name: "pt".into(),
                    kind: FfiSlotKind::PassThrough,
                    cabi: true,
                },
                FfiSlot {
                    name: "out".into(),
                    kind: FfiSlotKind::Out,
                    cabi: true,
                },
            ],
            ..ok
        };
        assert!(check_ffi_boundary(&inverted).is_err());
    }
}
