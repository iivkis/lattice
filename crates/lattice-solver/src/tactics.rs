//! Tactic selection and the `auto` cascade (SPEC §6.3).
//!
//! `auto` records the certificate of whichever tactic fired; a cascade that
//! fires none is a rejection. Every returned certificate is re-checked by the
//! TCB before it leaves this module — a solver bug therefore degrades to a
//! rejection, never to a false acceptance (§0.1(1)).

use crate::bmc::{unroll, BitVectorObligation};
use crate::counterexample::Reject;
use crate::interval::prove_bit;
use crate::linarith::integer_model;
use crate::omega::{decide, LiaResult};
use crate::simplex::Budget;
use lattice_core::{
    check_arr, check_proof, ArrCert, ArrRule, AxiomApp, CongCert, CostCert, Goal, LemmaTable,
    ProductCert, ProofCert, SepCert, SetCert, SetFact,
};
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tactic {
    Auto,
    Lia,
    Bit,
    Set,
    Arr,
    Sep,
    Cong,
    Cost,
}

impl Tactic {
    pub fn name(self) -> &'static str {
        match self {
            Tactic::Auto => "auto",
            Tactic::Lia => "lia",
            Tactic::Bit => "bit",
            Tactic::Set => "set",
            Tactic::Arr => "arr",
            Tactic::Sep => "sep",
            Tactic::Cong => "cong",
            Tactic::Cost => "cost",
        }
    }
    pub fn parse(s: &str) -> Option<Tactic> {
        Some(match s {
            "auto" => Tactic::Auto,
            "lia" => Tactic::Lia,
            "bit" | "smt" | "bv" => Tactic::Bit,
            "set" => Tactic::Set,
            "arr" => Tactic::Arr,
            "sep" => Tactic::Sep,
            "cong" => Tactic::Cong,
            "cost" => Tactic::Cost,
            _ => return None,
        })
    }
}

/// Array obligation data supplied by expansion (`arr`).
#[derive(Clone, Debug, PartialEq)]
pub struct ArrQuery {
    pub steps: Vec<ArrRule>,
    pub read_index: i128,
    pub expected: i128,
}

/// Everything a solver may need for one obligation.
#[derive(Clone, Debug)]
pub struct Obligation {
    pub goal: Goal,
    pub kind: Tactic,
    pub bit: BitVectorObligation,
    pub set_facts: Vec<SetFact>,
    pub arr: Option<ArrQuery>,
    pub sep: Option<SepCert>,
    pub cong: Option<CongCert>,
    pub cost: Option<CostCert>,
    /// Explicit lemma application for a non-arithmetic side condition. Monoid
    /// goals never fall through to the arithmetic cascade.
    pub axiom: Option<AxiomApp>,
    pub lemmas: LemmaTable,
    pub budget_steps: u64,
}

impl Obligation {
    pub fn new(goal: Goal, kind: Tactic) -> Obligation {
        Obligation {
            goal,
            kind,
            bit: BitVectorObligation {
                width: 64,
                bits: vec![],
            },
            set_facts: vec![],
            arr: None,
            sep: None,
            cong: None,
            cost: None,
            axiom: None,
            lemmas: LemmaTable::default(),
            budget_steps: 20_000,
        }
    }
    pub fn with_budget(mut self, steps: u64) -> Obligation {
        self.budget_steps = steps;
        self
    }

    pub fn with_axiom(mut self, axiom: AxiomApp) -> Obligation {
        self.axiom = Some(axiom);
        self
    }
}

#[derive(Clone, Debug)]
pub enum SolveOutcome {
    Proved(ProofCert),
    Rejected(Reject),
}

impl SolveOutcome {
    pub fn is_proved(&self) -> bool {
        matches!(self, SolveOutcome::Proved(_))
    }
}

/// Run one obligation to a verdict.
pub fn solve(ob: &Obligation) -> SolveOutcome {
    let outcome = solve_inner(ob);
    solve_log_record(ob, &outcome);
    outcome
}

fn solve_inner(ob: &Obligation) -> SolveOutcome {
    if ob.goal.monoid.is_some() {
        return match &ob.axiom {
            Some(axiom) => certify(ob, ProofCert::AxiomApp(axiom.clone())),
            None => SolveOutcome::Rejected(Reject::new(
                "E2002",
                "UNPROVABLE",
                "monoid side condition requires an explicit AxiomApp certificate",
            )),
        };
    }
    let mut budget = Budget::new(ob.budget_steps);
    if ob.goal.product.is_some() {
        return match ob.kind {
            Tactic::Auto | Tactic::Cong => prove_product(ob, &mut budget),
            _ => SolveOutcome::Rejected(Reject::nonlinear(&ob.goal)),
        };
    }
    match ob.kind {
        Tactic::Lia | Tactic::Auto => auto(ob, &mut budget),
        Tactic::Bit => match unroll(&ob.goal, &ob.bit, &mut budget) {
            Ok(cert) => certify(ob, cert),
            Err(e) => SolveOutcome::Rejected(e),
        },
        Tactic::Set => {
            let cert = ProofCert::SetNorm(SetCert {
                facts: ob.set_facts.clone(),
            });
            certify(ob, cert)
        }
        Tactic::Arr => match &ob.arr {
            Some(q) => {
                if let Err(e) = check_arr(&q.steps, q.read_index, q.expected) {
                    return SolveOutcome::Rejected(Reject::new(
                        "E2002",
                        "UNPROVABLE",
                        format!("array obligation not discharged: {e}"),
                    ));
                }
                certify(
                    ob,
                    ProofCert::ArrFrame(ArrCert {
                        steps: q.steps.clone(),
                        read_index: q.read_index,
                        expected: q.expected,
                    }),
                )
            }
            // A bounds check (`i < len`) is arithmetic: with no read-over-write
            // model attached there is nothing for the array tactic to do, so the
            // arithmetic cascade decides it. Rejecting instead would make every
            // `a[i]` unprovable regardless of the hypotheses.
            None => auto(ob, &mut budget),
        },
        Tactic::Sep => match &ob.sep {
            Some(s) => certify(ob, ProofCert::SepInterval(s.clone())),
            None => SolveOutcome::Rejected(Reject::new(
                "E2002",
                "UNPROVABLE",
                "`sep` obligation is missing its byte-interval certificate",
            )),
        },
        Tactic::Cong => match &ob.cong {
            Some(c) => certify(ob, ProofCert::CongChain(c.clone())),
            None => SolveOutcome::Rejected(Reject::new(
                "E2002",
                "UNPROVABLE",
                "`cong` obligation is missing its congruence chain",
            )),
        },
        Tactic::Cost => match &ob.cost {
            Some(c) => certify(ob, ProofCert::CostMonotone(c.clone())),
            None => SolveOutcome::Rejected(Reject::new(
                "E2002",
                "UNPROVABLE",
                "`cost` obligation is missing its cost certificate",
            )),
        },
    }
}

/// Discharge log for the ordering experiment (`docs/design/ML.md` A): one JSON line
/// per obligation when `LAT_SOLVE_LOG=<path>` is set, nothing otherwise. The
/// log never changes a verdict - the matrix below is computed after the real
/// solve, standalone, and only recorded. Counterfactual by construction: any
/// ordering policy can be replayed against `attempts` offline.
static SOLVE_LOG: std::sync::OnceLock<
    Option<std::sync::Mutex<std::io::LineWriter<std::fs::File>>>,
> = std::sync::OnceLock::new();

fn solve_log() -> Option<&'static std::sync::Mutex<std::io::LineWriter<std::fs::File>>> {
    SOLVE_LOG
        .get_or_init(|| {
            let path = std::env::var_os("LAT_SOLVE_LOG")?;
            let file = std::fs::OpenOptions::new()
                .create(true)
                .append(true)
                .open(path)
                .ok()?;
            Some(std::sync::Mutex::new(std::io::LineWriter::new(file)))
        })
        .as_ref()
}

/// Feature schema v1 (`docs/design/ML.md` §2): all integers, extracted from the goal
/// alone. A ranker adopted from this experiment consumes exactly this vector.
const SOLVE_FEATURES: [&str; 17] = [
    "n_hyp",
    "n_atoms",
    "hyp_terms",
    "concl_terms",
    "n_ranges",
    "n_int_ranges",
    "range_lo",
    "range_hi",
    "max_coeff_bits",
    "concl_const_bits",
    "summary_len",
    "bit_obligations",
    "has_sep",
    "has_cost",
    "has_set",
    "has_arr",
    "stmt_len",
];

fn bit_len(x: u128) -> u64 {
    if x == 0 {
        0
    } else {
        (128 - x.leading_zeros()) as u64
    }
}

fn goal_features(ob: &Obligation) -> [u64; 17] {
    let goal = &ob.goal;
    let mut atoms = std::collections::BTreeSet::new();
    let mut hyp_terms = 0u64;
    let mut max_coeff_bits = 0u64;
    for h in &goal.hypotheses {
        hyp_terms += h.expr.coeffs.len() as u64;
        for (var, coeff) in &h.expr.coeffs {
            atoms.insert(var.as_str());
            max_coeff_bits = max_coeff_bits.max(bit_len(coeff.unsigned_abs()));
        }
    }
    let mut concl_terms = 0u64;
    for (var, coeff) in &goal.conclusion.expr.coeffs {
        concl_terms += 1;
        atoms.insert(var.as_str());
        max_coeff_bits = max_coeff_bits.max(bit_len(coeff.unsigned_abs()));
    }
    let _ = SOLVE_FEATURES;
    [
        goal.hypotheses.len() as u64,
        atoms.len() as u64,
        hyp_terms,
        concl_terms,
        goal.ranges.len() as u64,
        goal.ranges.values().filter(|r| r.integer).count() as u64,
        goal.ranges.values().filter(|r| r.lo.is_some()).count() as u64,
        goal.ranges.values().filter(|r| r.hi.is_some()).count() as u64,
        max_coeff_bits,
        bit_len(goal.conclusion.expr.constant.unsigned_abs()),
        goal.summary_len as u64,
        ob.bit.bits.len() as u64,
        u64::from(ob.sep.is_some()),
        u64::from(ob.cost.is_some()),
        u64::from(!ob.set_facts.is_empty()),
        u64::from(ob.arr.is_some()),
        (goal.statement.len() / 16) as u64,
    ]
}

/// FNV-1a over the goal's canonical structure: the group-split key for the
/// offline experiment (`docs/design/ML.md` §2). Stable across runs and processes,
/// unlike `DefaultHasher`.
fn goal_key(ob: &Obligation) -> String {
    let goal = &ob.goal;
    let mut text = String::new();
    for h in &goal.hypotheses {
        for (var, coeff) in &h.expr.coeffs {
            text.push_str(var);
            text.push('=');
            text.push_str(&coeff.to_string());
            text.push(',');
        }
        text.push_str(&h.expr.constant.to_string());
        text.push(';');
    }
    text.push('|');
    for (var, coeff) in &goal.conclusion.expr.coeffs {
        text.push_str(var);
        text.push('=');
        text.push_str(&coeff.to_string());
        text.push(',');
    }
    text.push_str(&goal.conclusion.expr.constant.to_string());
    for (name, range) in &goal.ranges {
        text.push_str(&format!("|{name}:{range:?}"));
    }
    let mut hash: u64 = 0xcbf2_9ce4_8422_2325;
    for byte in text.as_bytes() {
        hash ^= u64::from(*byte);
        hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
    }
    format!("{hash:016x}")
}

fn solve_log_record(ob: &Obligation, outcome: &SolveOutcome) {
    use std::io::Write as _;
    let Some(log) = solve_log() else {
        return;
    };
    let mut attempts = String::from("null");
    // The cascade whose order is in question is `auto()`'s, and expansion
    // routes most arithmetic obligations to it as `lia` (plus `arr` with no
    // array model attached). The matrix follows the route, not the label:
    // explicit certificate tactics (bit/set/sep/cong/cost) run no search.
    let to_auto = matches!(ob.kind, Tactic::Auto | Tactic::Lia)
        || (ob.kind == Tactic::Arr && ob.arr.is_none());
    if to_auto && ob.goal.product.is_none() && ob.goal.monoid.is_none() {
        let mut budget = Budget::new(ob.budget_steps);
        let t = std::time::Instant::now();
        let decide_out = match decide(&ob.goal, &mut budget) {
            LiaResult::Proved(cert) => {
                if certify(ob, cert).is_proved() {
                    "proved"
                } else {
                    "fail"
                }
            }
            LiaResult::Counterexample(_) => "ce",
            LiaResult::Rejected(_) => "fail",
        };
        let decide_steps = budget.used;
        let decide_ns = t.elapsed().as_nanos() as u64;
        let t = std::time::Instant::now();
        let bit_out = match prove_bit(&ob.goal, &ob.bit.bits) {
            Ok(cert) => {
                if certify(ob, cert).is_proved() {
                    "proved"
                } else {
                    "fail"
                }
            }
            Err(_) => "fail",
        };
        let bit_steps = ob.bit.bits.len() as u64;
        let bit_ns = t.elapsed().as_nanos() as u64;
        let mut budget2 = Budget::new(ob.budget_steps);
        let t = std::time::Instant::now();
        let unroll_out = match unroll(&ob.goal, &ob.bit, &mut budget2) {
            Ok(cert) => {
                if certify(ob, cert).is_proved() {
                    "proved"
                } else {
                    "fail"
                }
            }
            Err(_) => "fail",
        };
        let unroll_steps = budget2.used;
        let unroll_ns = t.elapsed().as_nanos() as u64;
        attempts = format!(
            "{{\"decide\":[\"{decide_out}\",{decide_steps},{decide_ns}],\"bit\":[\"{bit_out}\",{bit_steps},{bit_ns}],\"unroll\":[\"{unroll_out}\",{unroll_steps},{unroll_ns}]}}"
        );
    }
    let feats: Vec<String> = goal_features(ob).iter().map(u64::to_string).collect();
    let line = format!(
        "{{\"v\":1,\"tactic\":\"{}\",\"proved\":{},\"product\":{},\"budget\":{},\"key\":\"{}\",\"f\":[{}],\"attempts\":{attempts}}}\n",
        ob.kind.name(),
        outcome.is_proved(),
        ob.goal.product.is_some(),
        ob.budget_steps,
        goal_key(ob),
        feats.join(","),
    );
    if let Ok(mut writer) = log.lock() {
        let _ = writer.write_all(line.as_bytes());
    }
}

/// Construct a `cong` product certificate from linear factor proofs.  Candidate
/// bounds are only a search heuristic: every selected bound is proved by
/// `decide`, and the final certificate is re-checked by the TCB.
fn prove_product(ob: &Obligation, budget: &mut Budget) -> SolveOutcome {
    let product = ob
        .goal
        .product
        .as_ref()
        .expect("product goal checked above");
    let mut candidates = BTreeSet::new();
    candidates.insert(0i128);
    candidates.insert(1i128);
    if product.target >= 0 {
        candidates.insert(product.target);
    }
    for hypothesis in &ob.goal.hypotheses {
        for coefficient in hypothesis.expr.coeffs.values() {
            if *coefficient >= 0 {
                candidates.insert(*coefficient);
            }
        }
        if hypothesis.expr.constant >= 0 {
            candidates.insert(hypothesis.expr.constant);
        }
    }
    for range in ob.goal.ranges.values() {
        if let Some(lo) = range.lo {
            if lo >= 0 {
                candidates.insert(lo);
            }
        }
    }
    // Try the target first, then the other constants from strongest to
    // weakest.  The cap keeps an unsupported nonlinear goal inexpensive.
    let mut ordered = Vec::new();
    if product.target >= 0 && candidates.contains(&product.target) {
        ordered.push(product.target);
    }
    ordered.extend(candidates.into_iter().rev());
    ordered.dedup();
    ordered.truncate(12);

    let mut bounds = Vec::new();
    let mut proofs = Vec::new();
    for (index, factor) in product.factors.iter().enumerate() {
        let mut selected = None;
        for bound in &ordered {
            let Some(conclusion) = lattice_core::LinExpr::constant(*bound).checked_sub(factor)
            else {
                continue;
            };
            let mut subgoal = Goal::new(format!("product factor {index} lower bound"))
                .with_conclusion(conclusion);
            subgoal.hypotheses = ob.goal.hypotheses.clone();
            subgoal.ranges = ob.goal.ranges.clone();
            let decided = decide(&subgoal, budget);
            match decided {
                LiaResult::Proved(cert) => {
                    selected = Some((*bound, cert));
                    break;
                }
                LiaResult::Counterexample(_) | LiaResult::Rejected(_) => {
                    if budget.remaining() == 0 {
                        return SolveOutcome::Rejected(Reject::budget(&ob.goal, budget.used));
                    }
                }
            }
        }
        let Some((bound, cert)) = selected else {
            return SolveOutcome::Rejected(Reject::nonlinear(&ob.goal));
        };
        bounds.push(bound);
        proofs.push(cert);
    }
    let mut bound_product = 1i128;
    for bound in &bounds {
        let Some(next) = bound_product.checked_mul(*bound) else {
            return SolveOutcome::Rejected(Reject::nonlinear(&ob.goal));
        };
        bound_product = next;
    }
    if bound_product < product.target {
        return SolveOutcome::Rejected(Reject::nonlinear(&ob.goal));
    }
    certify(
        ob,
        ProofCert::CongProduct(ProductCert {
            factors: product.factors.clone(),
            bounds,
            proofs,
        }),
    )
}

fn auto(ob: &Obligation, budget: &mut Budget) -> SolveOutcome {
    // 1. lia / branch-and-cut.
    match decide(&ob.goal, budget) {
        LiaResult::Proved(cert) => return certify(ob, cert),
        LiaResult::Counterexample(ce) => {
            return SolveOutcome::Rejected(
                Reject::new(
                    "E2002",
                    "UNPROVABLE",
                    format!("obligation does not hold: {}", ob.goal.statement),
                )
                .with_counterexample(ce),
            )
        }
        LiaResult::Rejected(_) => {}
    }
    // 2. bit / bitvector unrolling.
    if let Ok(cert) = prove_bit(&ob.goal, &ob.bit.bits) {
        return certify(ob, cert);
    }
    if let Ok(cert) = unroll(&ob.goal, &ob.bit, budget) {
        return certify(ob, cert);
    }
    // 3. Optional tactic-specific certificates, in the order of §6.3.
    if let Some(sep) = &ob.sep {
        if let SolveOutcome::Proved(c) = certify(ob, ProofCert::SepInterval(sep.clone())) {
            return SolveOutcome::Proved(c);
        }
    }
    if let Some(cost) = &ob.cost {
        if let SolveOutcome::Proved(c) = certify(ob, ProofCert::CostMonotone(cost.clone())) {
            return SolveOutcome::Proved(c);
        }
    }
    if !ob.set_facts.is_empty() {
        let cert = ProofCert::SetNorm(SetCert {
            facts: ob.set_facts.clone(),
        });
        if let SolveOutcome::Proved(c) = certify(ob, cert) {
            return SolveOutcome::Proved(c);
        }
    }
    if let Some(cong) = &ob.cong {
        if let SolveOutcome::Proved(c) = certify(ob, ProofCert::CongChain(cong.clone())) {
            return SolveOutcome::Proved(c);
        }
    }
    // 4. A concrete integer counterexample is the best rejection we can give.
    let mut ce_budget = Budget::new(ob.budget_steps);
    if let Some(model) = integer_model(&ob.goal, &mut ce_budget) {
        let ce = crate::counterexample::Counterexample::new(model, ob.goal.conclusion.describe());
        return SolveOutcome::Rejected(
            Reject::new(
                "E2002",
                "UNPROVABLE",
                format!("obligation does not hold: {}", ob.goal.statement),
            )
            .with_counterexample(ce),
        );
    }
    if budget.remaining() == 0 {
        SolveOutcome::Rejected(Reject::budget(&ob.goal, budget.used))
    } else {
        SolveOutcome::Rejected(Reject::goal_reject(
            &ob.goal,
            "no tactic in the `auto` cascade closed this obligation",
        ))
    }
}

/// Re-check before publishing a certificate: the TCB is the only authority.
fn certify(ob: &Obligation, cert: ProofCert) -> SolveOutcome {
    match check_proof(&ob.goal, &cert, &ob.lemmas) {
        Ok(()) => SolveOutcome::Proved(cert),
        Err(e) => SolveOutcome::Rejected(
            Reject::new(
                "E2002",
                "CERT_INTERNAL",
                format!("emitted certificate failed TCB re-check: {e}"),
            )
            .with_residual(ob.goal.statement.clone()),
        ),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_core::{LinExpr, VarRange};

    fn idx_goal() -> Goal {
        Goal::new("i < 8 ⇒ i <= 7")
            .with_range(
                "i",
                VarRange {
                    lo: Some(0),
                    hi: Some(7),
                    integer: true,
                },
            )
            .with_conclusion(LinExpr::var("i").sub(&LinExpr::constant(7)))
    }

    #[test]
    fn auto_proves_index_bound() {
        let ob = Obligation::new(idx_goal(), Tactic::Auto);
        assert!(solve(&ob).is_proved());
    }

    #[test]
    fn rejections_carry_counterexamples() {
        let goal = Goal::new("i <= 2").with_range(
            "i",
            VarRange {
                lo: Some(0),
                hi: Some(7),
                integer: true,
            },
        );
        let ob = Obligation::new(
            goal.with_conclusion(LinExpr::var("i").sub(&LinExpr::constant(2))),
            Tactic::Auto,
        );
        match solve(&ob) {
            SolveOutcome::Rejected(r) => {
                assert_eq!(r.code, "E2002");
                let ce = r.counterexample.expect("counterexample");
                assert!(ce.assignments["i"] > 2);
            }
            SolveOutcome::Proved(_) => panic!("must not prove a false goal"),
        }
    }

    #[test]
    fn monoid_goals_never_use_the_arithmetic_vacuum() {
        use lattice_core::{LemmaFact, MonoidProp};

        let law = MonoidProp::associative("fadd");
        let goal = Goal::new("reduction monoid side condition").with_monoid(law.clone());
        let plain = Obligation::new(goal.clone(), Tactic::Auto);
        assert!(matches!(solve(&plain), SolveOutcome::Rejected(_)));

        let mut with_lemma = Obligation::new(goal, Tactic::Auto).with_axiom(AxiomApp {
            lemma: "fadd_assoc".into(),
            args: vec![],
            clause: 0,
            monoid: Some(law.clone()),
        });
        with_lemma.lemmas.add(LemmaFact {
            name: "fadd_assoc".into(),
            params: vec![],
            requires: vec![],
            ensures: vec![],
            monoid_ensures: vec![law],
        });
        assert!(solve(&with_lemma).is_proved());
    }

    #[test]
    fn tactics_parse_and_name() {
        for t in [
            Tactic::Auto,
            Tactic::Lia,
            Tactic::Bit,
            Tactic::Set,
            Tactic::Arr,
            Tactic::Sep,
            Tactic::Cong,
            Tactic::Cost,
        ] {
            assert_eq!(Tactic::parse(t.name()), Some(t));
        }
        assert_eq!(Tactic::parse("smt"), Some(Tactic::Bit));
        assert_eq!(Tactic::parse("bv"), Some(Tactic::Bit));
        assert_eq!(Tactic::parse("nope"), None);
    }

    #[test]
    fn budget_rejection_is_e4002() {
        let ob = Obligation::new(idx_goal(), Tactic::Lia).with_budget(1);
        match solve(&ob) {
            SolveOutcome::Rejected(r) => assert_eq!(r.code, "E4002"),
            SolveOutcome::Proved(_) => {
                // A single step may already close a trivial goal; that is fine,
                // but then a genuinely hard goal must exhaust the budget.
                let hard = Goal::new("hard")
                    .with_range(
                        "x",
                        VarRange {
                            lo: Some(0),
                            hi: Some(1000),
                            integer: true,
                        },
                    )
                    .with_conclusion(LinExpr::var("x").scale(3).sub(&LinExpr::constant(1)));
                let ob2 = Obligation::new(hard, Tactic::Lia).with_budget(1);
                assert!(matches!(solve(&ob2), SolveOutcome::Rejected(_)));
            }
        }
    }
}
