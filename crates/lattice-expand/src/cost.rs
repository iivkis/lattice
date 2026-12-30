//! Cost as a certificate, first step: a declared bound may not ignore an input
//! that bounds a loop (stage B of `docs/design/AI.md`).
//!
//! `cost(time <= 1)` on a body with a loop over a parameter is false for every
//! large enough argument, no matter what the unit of `time` is — the loop runs as
//! many times as the parameter, and the bound does not grow with it. That is the
//! one case this module decides, and it is the case `docs/design/AI.md` §2.1 measured as
//! silently accepted.
//!
//! What it deliberately does **not** do, and why (recorded in D-109):
//!
//! * It does not check a *parameterised* bound against the body. Matching
//!   `time <= m * k * n` to a derivation needs the unit question settled — D-01
//!   records that declarations count source operations while erasure counts LIR
//!   instructions (`mid` declares 3, erases to eight) — and a checker built on
//!   the wrong unit either rewrites the whole library or measures the wrong
//!   thing.
//! * It does not look through calls. A callee's bound is the callee's own
//!   obligation there; the synthesis pass further down (COST-AUTO Phase B)
//!   is the one that substitutes callee bounds to *derive* upper bounds,
//!   and refusing certainly-false declarations stays this rule's job.
//! * A `stream fn` step is exempt: §4.6 gives a step a budget and the executor
//!   enforces `STEP_BUDGET`, so a flat number there is a per-step budget rather
//!   than an asymptotic claim (the §14.9 example is exactly that shape).
//! * A parameter that any `requires` clause mentions is exempt, because the
//!   caller has already promised something about it and deciding whether that
//!   promise bounds the loop is the solver's job (`E4002`), not this rule's.
//!   The cost: `requires n >= 0` silences the rule for `n`. That is visible in
//!   the program and pinned by a test rather than left implicit.
//!
//! Everything here is a *lower* bound on what certainly happens: a loop's
//! condition is evaluated at least once, and its body maybe zero times. A missed
//! construct costs a missed refusal, never a false one.
//!
//! The second rule (`check_core`, below) is the declared-vs-inferred half the
//! first step deferred: with the unit settled by D-01 (weighted Core
//! operations, §4.7 — not erased LIR instructions), a *constant* declared
//! `time`/`work` bound below the cheapest execution of the lowered body is
//! certainly false and is refused as `E4007/COST_UNDERDECLARED`. Symbolic
//! bounds and `mem` peaks remain as before.

use crate::walk::{visit_block, visit_expr};
use lattice_ast::core::{CallTarget, CoreFn, FnKind, Op, Terminator};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    Block, CostDim, Expr, ExprKind, FnDecl, Item, ItemKind, Param, ParamKind,
};
use lattice_ast::Span;
use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

/// One loop whose trip count mentions a parameter of the enclosing function.
struct Loop {
    /// How the loop is written, for the message (`while`, `for`, …).
    kind: &'static str,
    /// Parameters the trip count depends on.
    params: Vec<String>,
}

/// Every `fn` in `items` whose declared `time`/`work` ignores a parameter that
/// bounds a loop or a recursive call, as diagnostics.
pub fn check_items(items: &[Item]) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for item in items {
        // A trait method has no body to synthesise from, so every dimension
        // must be declared: `<= auto` here would promise a derivation nobody
        // can perform (COST-AUTO §4). One diagnostic per method.
        if let ItemKind::Trait(t) = &item.kind {
            for it in &t.items {
                if let lattice_ast::surface::TraitItem::Fn(sig) = it {
                    let mut missing: Vec<&str> = Vec::new();
                    for dim in SYNTH_DIMS {
                        // The trait header's own `cost` is the axiom triple
                        // every method inherits (§4.7 capability traits); a
                        // method-level declaration refines it per dimension.
                        let declared =
                            sig.clauses
                                .cost
                                .iter()
                                .chain(t.clauses.cost.iter())
                                .any(|b| {
                                    SynthDim::from_cost_dim(b.dim) == Some(dim)
                                        && !is_auto_bound(&b.expr)
                                });
                        if !declared {
                            missing.push(dim.name());
                        }
                    }
                    if !missing.is_empty() {
                        let mut d = Diagnostic::new(
                            ErrorCode::CostUnderivable,
                            sig.span,
                            format!(
                                "trait method `{}` declares no `{}` bound, and a trait                                  method has no body to synthesise one from — every                                  dimension must be declared on the trait (COST-AUTO §4)",
                                sig.name.name,
                                missing.join("`, `")
                            ),
                        )
                        .with_subcode("COST_UNDERIVABLE");
                        d.goal = Some(format!(
                            "trait method `{}` must declare `cost({} <= …)`",
                            sig.name.name, missing[0]
                        ));
                        out.push(d);
                    }
                }
            }
        }
        let ItemKind::Fn(decl) = &item.kind else {
            continue;
        };
        // A stream/chor step is a budget (§4.6 `STEP_BUDGET`), not an
        // asymptotic claim — see the module comment and D-109.
        if decl.is_stream || decl.chor.is_some() {
            continue;
        }
        out.extend(check_decl(decl));
    }
    out
}

fn check_decl(decl: &FnDecl) -> Vec<Diagnostic> {
    let params: BTreeSet<String> = param_names(&decl.params);
    if params.is_empty() {
        return Vec::new();
    }
    // Parameters a contract mentions: the body's cost may legitimately depend on
    // what the caller promised, and deciding that promise is `E4002`'s job.
    let mut contracted = BTreeSet::new();
    for clause in &decl.clauses.requires {
        identifiers(clause, &mut contracted);
    }
    let mut loops = Vec::new();
    collect_loops(&decl.body, &mut loops);
    if let Some(recursion) = recursion_params(decl, &params) {
        loops.push(recursion);
    }

    let mut out = Vec::new();
    for name in &params {
        if contracted.contains(name) {
            continue;
        }
        let bounded: Vec<&Loop> = loops
            .iter()
            .filter(|l| l.params.iter().any(|p| p == name))
            .collect();
        if bounded.is_empty() {
            continue;
        }
        for bound in &decl.clauses.cost {
            if !matches!(bound.dim, CostDim::Time | CostDim::Work) {
                continue;
            }
            let mut mentioned = BTreeSet::new();
            identifiers(&bound.expr, &mut mentioned);
            if mentioned.contains(name) {
                continue;
            }
            let dim = match bound.dim {
                CostDim::Time => "time",
                CostDim::Work => "work",
                CostDim::Mem => "mem",
                CostDim::Model => "model",
            };
            let site = bounded[0];
            let mut diagnostic = Diagnostic::new(
                ErrorCode::Cost,
                bound.expr.span,
                format!(
                    "`{dim}` is declared without `{name}`, but a {} in this body runs as \
                         many times as `{name}`: the cost grows with it, so a bound that does not \
                         mention `{name}` is false for a large enough argument (D-109). Declare a \
                         bound that mentions `{name}`, or make the trip count constant",
                    site.kind
                ),
            )
            .with_subcode("COST_UNBOUNDED")
            .with_counterexample(format!(
                "{name} = 1000: at least 1000 iterations against a bound that does not \
                     grow with `{name}`"
            ));
            diagnostic.goal = Some(format!(
                "`{dim}` of `{}` must grow with `{name}`",
                decl.name.name
            ));
            out.push(diagnostic);
        }
    }
    out
}

fn param_names(params: &[Param]) -> BTreeSet<String> {
    params
        .iter()
        .filter_map(|p| match &p.kind {
            ParamKind::Named { name, .. } => Some(name.name.clone()),
            ParamKind::SelfValue | ParamKind::SelfRef { .. } => Some("self".to_string()),
            _ => None,
        })
        .collect()
}

/// A self-call whose arguments mention parameters: recursion is a loop whose
/// trip count is the parameter that shrinks (or does not).
fn recursion_params(decl: &FnDecl, params: &BTreeSet<String>) -> Option<Loop> {
    let mut found: Option<Loop> = None;
    visit_block(&decl.body, &mut |e| {
        if found.is_some() {
            return;
        }
        let ExprKind::Call { callee, args } = &e.kind else {
            return;
        };
        let ExprKind::Path { path, .. } = &callee.kind else {
            return;
        };
        if path.segments.last().map(|id| id.name.as_str()) != Some(decl.name.name.as_str()) {
            return;
        }
        let mut mentioned = BTreeSet::new();
        for a in args {
            identifiers(a, &mut mentioned);
        }
        let hits: Vec<String> = mentioned.intersection(params).cloned().collect();
        if !hits.is_empty() {
            found = Some(Loop {
                kind: "recursive call",
                params: hits,
            });
        }
    });
    found
}

fn collect_loops(block: &Block, out: &mut Vec<Loop>) {
    visit_block(block, &mut |e| {
        // A declared measure is the trip count; without one, the condition
        // itself is what the parameter has to appear in.
        let (kind, counted): (&'static str, Option<&Expr>) = match &e.kind {
            ExprKind::While { cond, meas, .. } => (
                "`while` loop",
                Some(meas.as_ref().map(|m| &m.0).unwrap_or(cond)),
            ),
            ExprKind::For { hi, .. } => ("`for` loop", Some(&**hi)),
            ExprKind::Fold { meas, .. } => ("`fold`", meas.as_ref().map(|m| &*m.0)),
            _ => ("", None),
        };
        let Some(counted) = counted else {
            return;
        };
        let mut ids = BTreeSet::new();
        identifiers(counted, &mut ids);
        if !ids.is_empty() {
            out.push(Loop {
                kind,
                params: ids.into_iter().collect(),
            });
        }
    });
}

/// Identifiers a trip count depends on. Conservatively the *root* of every path,
/// which is what a parameter can be; a call like `len(x)` contributes `len` and
/// `x`, so the loop over `len(a)` is attributed to `a` — a refusal names the
/// parameter the bound forgot, and `len` itself never matches one.
fn identifiers(e: &Expr, out: &mut BTreeSet<String>) {
    visit_expr(e, &mut |e| {
        if let ExprKind::Path { path, .. } = &e.kind {
            if let Some(root) = path.segments.first() {
                out.insert(root.name.clone());
            }
        }
    });
}

// ---------------------------------------------------------------------------
// Declared constant bounds vs the cheapest execution (D-01).
//
// The unit of `time`/`work` is the weighted count of Core operations under
// §4.7's table — one per operation, data movement (`Copy`, erased `Ghost` /
// `CapCheck` / `Assert`) zero — *not* the erased LIR instruction count:
// `mid` is a single Core operation though erasure emits eight LIR
// instructions, and comparing declarations against erasure measured the
// wrong thing (D-01.7 item 1, resolved 2026-12-30).
//
// Only the certainly-false case is refused (the COST_UNBOUNDED philosophy):
// the cheapest execution of the lowered body, with every call substituted
// by the callee's own inferred minimum (least fixpoint over the call
// graph, iterated from zero — every iterate is a sound lower bound, so a
// capped iteration still licenses the refusal). A loop body the cheapest
// path skips costs nothing here. Symbolic bounds (`time <= m*k*n` on
// dimension instances) and `mem` peaks are not decided by this pass.
// ---------------------------------------------------------------------------

const COST_CAP: i64 = i64::MAX / 4;

/// Constant declared bound of one dimension, from the serialised Core cost
/// (`None` for symbolic or absent bounds — not this pass's business).
fn declared_const(f: &CoreFn, dim: &str) -> Option<i64> {
    f.cost
        .iter()
        .find(|(d, _)| d == dim)
        .and_then(|(_, text)| text.trim().parse::<i64>().ok())
}

/// Callee resolution for the pass: lowering emits call targets as names
/// (`CallTarget::Builtin`, occasionally short — the erasure resolves short
/// forms against the unique qualified name, `resolve_short_targets`), and
/// hash targets where a hash is carried. An ambiguous or unknown target
/// stays unresolved: its minimum is treated as zero, which can only weaken
/// the lower bound, never falsify it.
struct Resolver<'a> {
    by_hash: BTreeMap<&'a str, &'a CoreFn>,
    by_name: BTreeMap<&'a str, &'a CoreFn>,
    /// Last name segment -> the one function carrying it, when unique.
    by_tail: BTreeMap<&'a str, Option<&'a CoreFn>>,
}

impl<'a> Resolver<'a> {
    fn new(funcs: &'a [CoreFn]) -> Resolver<'a> {
        let mut r = Resolver {
            by_hash: BTreeMap::new(),
            by_name: BTreeMap::new(),
            by_tail: BTreeMap::new(),
        };
        for f in funcs {
            r.by_hash.insert(f.hash.hex.as_str(), f);
            r.by_name.insert(f.name.as_str(), f);
            let tail = f.name.rsplit("::").next().unwrap_or(f.name.as_str());
            r.by_tail
                .entry(tail)
                .and_modify(|e| *e = None)
                .or_insert(Some(f));
        }
        r
    }

    fn resolve(&self, target: &CallTarget) -> Option<&'a CoreFn> {
        match target {
            CallTarget::Hash(hex) => self.by_hash.get(hex.as_str()).copied(),
            CallTarget::Builtin(name) | CallTarget::Bind(name) => self
                .by_name
                .get(name.as_str())
                .copied()
                .or_else(|| self.by_tail.get(name.as_str()).copied().flatten()),
        }
    }
}

/// A call costs one step plus the callee's inferred minimum in this
/// dimension (zero for a callee outside the computed set: an unknown
/// minimum can only weaken the lower bound, never falsify it).
fn call_weight(target: &CallTarget, mins: &BTreeMap<String, i64>, resolver: &Resolver) -> i64 {
    let extra = resolver
        .resolve(target)
        .and_then(|c| mins.get(c.hash.hex.as_str()))
        .copied()
        .unwrap_or(0);
    1i64.saturating_add(extra)
}

fn op_weight(op: &Op, mins: &BTreeMap<String, i64>, resolver: &Resolver) -> i64 {
    match op {
        Op::Ghost { .. } | Op::Copy { .. } | Op::CapCheck { .. } | Op::Assert { .. } => 0,
        Op::Call { target, .. } => call_weight(target, mins, resolver),
        Op::Grad { target } => call_weight(target, mins, resolver),
        _ => 1,
    }
}

fn successors_of(term: &Terminator) -> Vec<lattice_ast::core::RegionId> {
    match term {
        Terminator::Br {
            then_region,
            else_region,
            ..
        } => vec![*then_region, *else_region],
        Terminator::Jmp { target, .. } => vec![*target],
        Terminator::Suspend(target, _) => vec![*target],
        _ => Vec::new(),
    }
}

/// The cheapest execution of one lowered body: minimum-weight path from
/// the entry region to a returning terminator, region weights being their
/// instruction weights under the current callee minima. `None` when no
/// returning terminator is reachable (the body does not complete).
fn cheapest_execution(
    f: &CoreFn,
    mins: &BTreeMap<String, i64>,
    resolver: &Resolver,
) -> Option<i64> {
    let index: BTreeMap<lattice_ast::core::RegionId, usize> = f
        .regions
        .iter()
        .enumerate()
        .map(|(i, r)| (r.id, i))
        .collect();
    let weight: Vec<i64> = f
        .regions
        .iter()
        .map(|r| {
            r.instrs.iter().fold(0i64, |a, ins| {
                a.saturating_add(op_weight(&ins.op, mins, resolver))
            })
        })
        .collect();
    let entry = *index.get(&f.entry)?;
    let mut dist: Vec<Option<i64>> = vec![None; f.regions.len()];
    let mut heap: BinaryHeap<Reverse<(i64, usize)>> = BinaryHeap::new();
    dist[entry] = Some(weight[entry]);
    heap.push(Reverse((weight[entry], entry)));
    let mut best: Option<i64> = None;
    while let Some(Reverse((d, i))) = heap.pop() {
        if dist[i] != Some(d) {
            continue;
        }
        if best.is_some_and(|b| d >= b) {
            break;
        }
        match &f.regions[i].term {
            Terminator::Ret(..) | Terminator::Stop(..) | Terminator::Yield(..) => {
                best = Some(best.map_or(d, |b| b.min(d)));
            }
            term => {
                for succ in successors_of(term) {
                    let Some(&j) = index.get(&succ) else {
                        continue;
                    };
                    let nd = d.saturating_add(weight[j]);
                    if dist[j].is_none_or(|old| nd < old) {
                        dist[j] = Some(nd);
                        heap.push(Reverse((nd, j)));
                    }
                }
            }
        }
    }
    best
}

/// Inferred minima for every function reachable from a constant-declared
/// one in `dim`, by least fixpoint from zero. Iteration is monotone, so
/// stopping at the round cap still yields sound lower bounds.
fn inferred_minima(funcs: &[CoreFn], resolver: &Resolver, dim: &str) -> BTreeMap<String, i64> {
    let mut relevant: BTreeSet<String> = BTreeSet::new();
    let mut stack: Vec<&CoreFn> = funcs
        .iter()
        .filter(|f| declared_const(f, dim).is_some())
        .collect();
    while let Some(f) = stack.pop() {
        if !relevant.insert(f.hash.hex.clone()) {
            continue;
        }
        for r in &f.regions {
            for ins in &r.instrs {
                let target = match &ins.op {
                    Op::Call { target, .. } => Some(target),
                    Op::Grad { target } => Some(target),
                    _ => None,
                };
                if let Some(c) = target.and_then(|t| resolver.resolve(t)) {
                    stack.push(c);
                }
            }
        }
    }
    let mut mins: BTreeMap<String, i64> = relevant.iter().map(|h| (h.clone(), 0)).collect();
    for _ in 0..128 {
        let mut updates: Vec<(String, i64)> = Vec::new();
        for f in funcs.iter().filter(|f| mins.contains_key(&f.hash.hex)) {
            if let Some(m) = cheapest_execution(f, &mins, resolver) {
                let m = m.min(COST_CAP);
                if m > mins[&f.hash.hex] {
                    updates.push((f.hash.hex.clone(), m));
                }
            }
        }
        if updates.is_empty() {
            break;
        }
        for (h, m) in updates {
            mins.insert(h, m);
        }
    }
    mins
}

/// Surface spans by lowered name, for diagnostics: exact module-qualified
/// names first, then short names that only one declaration carries.
fn surface_spans(flat: &[(Vec<String>, Item)]) -> BTreeMap<String, Span> {
    fn qualified(module: &[String], name: &str) -> String {
        if module.is_empty() {
            name.to_string()
        } else {
            format!("{}::{name}", module.join("::"))
        }
    }
    let mut exact: BTreeMap<String, Span> = BTreeMap::new();
    let mut bare: BTreeMap<String, Vec<Span>> = BTreeMap::new();
    for (module, item) in flat {
        match &item.kind {
            ItemKind::Fn(decl) => {
                exact
                    .entry(qualified(module, &decl.name.name))
                    .or_insert(item.span);
                bare.entry(decl.name.name.clone())
                    .or_default()
                    .push(item.span);
            }
            ItemKind::Impl(imp) => {
                let owner = crate::types::head_name(&imp.self_ty);
                for it in &imp.items {
                    if let lattice_ast::surface::ImplItem::Fn(decl) = it {
                        exact
                            .entry(qualified(module, &format!("{owner}::{}", decl.name.name)))
                            .or_insert(item.span);
                        bare.entry(decl.name.name.clone())
                            .or_default()
                            .push(item.span);
                    }
                }
            }
            _ => {}
        }
    }
    let mut out = exact;
    for (name, spans) in bare {
        if spans.len() == 1 {
            out.entry(name).or_insert(spans[0]);
        }
    }
    out
}

// ---------------------------------------------------------------------------
// Synthesis of worst-path upper bounds (COST-AUTO §3–§4, Phase B).
//
// The two passes above are *lower* bounds: they refuse declared numbers that
// are certainly too small. This pass is the dual — it *derives* an upper
// bound where the author wrote none, or wrote `<= auto`, and materialises it
// into `CoreFn.cost` before the canonical hash is taken (callers read the
// materialised entry, never the word `auto`).
//
// Composition mirrors §4.7: sequence sums, a branch takes the maximum over
// its arms, `par` lanes take max for `time` and sum for `work` (plus the
// spawn axiom of 1024), a loop back-edge contributes
// `Iter·(body_max + guard_max) + guard_max`. `Iter` is read from the surface
// `meas` (and its decay) with its initial value bounded by a linear reading
// of `requires`/`inv` conjuncts; what does not linearise is ⊤, and ⊤ at a
// contract boundary (`pub` in a `lib` package, `#[export]`, a bind, a public
// `async fn`) is `E4008/COST_UNDERIVABLE`. Recursive call SCCs without any
// declared bound anywhere in the SCC are ⊤ as a whole, as §4 prescribes.
//
// Honest limits of this phase, recorded so they do not widen unnoticed:
// a call argument reconstructs only from constants, parameters of the
// caller, copies and `+`/`-`/`*` — anything else is ⊤ at that call; loop
// measures must be unique per function (several different measures → ⊤);
// `mem` sums every static allocation (a loose peak bound — the peak algebra
// of §4.7 is Phase C); an `async fn` is costed whole, `Yield` counting as a
// segment exit, until the segment unit of §3 is implemented; `stream`/`chor`
// steps keep the exemption the passes above apply and are not synthesised.
// Every one of these only ever *widens* a bound or refuses to derive one —
// no path here can mint a bound smaller than the truth it claims.
// ---------------------------------------------------------------------------

use crate::check::{param_positions, poly_bound, PolyBound};
use lattice_ast::core::{ArithKind, Decay, LitVal, RegionId, ValueId};

/// One synthesis dimension, by position in every 3-array below.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum SynthDim {
    Time,
    Work,
    Mem,
}

const SYNTH_DIMS: [SynthDim; 3] = [SynthDim::Time, SynthDim::Work, SynthDim::Mem];

impl SynthDim {
    fn name(self) -> &'static str {
        match self {
            SynthDim::Time => "time",
            SynthDim::Work => "work",
            SynthDim::Mem => "mem",
        }
    }
    fn idx(self) -> usize {
        self as usize
    }
    fn from_cost_dim(dim: CostDim) -> Option<SynthDim> {
        match dim {
            CostDim::Time => Some(SynthDim::Time),
            CostDim::Work => Some(SynthDim::Work),
            CostDim::Mem => Some(SynthDim::Mem),
            CostDim::Model => None,
        }
    }
}

/// A synthesised bound per function, returned alongside the materialisation
/// so the trait comparison (`check.rs`) can judge derived impl bounds
/// exactly like declared ones. `None` is ⊤ (underivable).
pub(crate) struct SynthesizedFn {
    pub(crate) name: String,
    pub(crate) bounds: [Option<PolyBound>; 3],
}

impl SynthesizedFn {
    pub(crate) fn get(&self, dim: SynthDim) -> Option<&PolyBound> {
        self.bounds[dim.idx()].as_ref()
    }
}

/// The bound of one dimension: `Some` is a certified polynomial over the
/// function's own parameters (`#<position>` atoms); `None` is ⊤.
type SBound = Option<PolyBound>;

fn sb_const(v: i128) -> SBound {
    Some(PolyBound::constant(v))
}

fn sb_add(a: SBound, b: SBound) -> SBound {
    match (a, b) {
        (Some(mut x), Some(y)) => x.absorb(&y, 1).map(|()| x),
        _ => None,
    }
}

fn sb_mul(a: SBound, b: SBound) -> SBound {
    match (a, b) {
        (Some(mut x), Some(y)) => x.mul(&y).map(|()| x),
        _ => None,
    }
}

/// `a − b` where every coefficient stays non-negative — the relative cost of
/// a path inside a loop body, measured from the loop entry. `None` (⊤) when
/// the subtraction would leave the non-negative cone.
fn sb_sub(a: SBound, b: SBound) -> SBound {
    match (a, b) {
        (Some(mut x), Some(y)) => {
            x.absorb(&y, -1)?;
            if x.constant < 0 || x.terms.values().any(|c| *c < 0) {
                None
            } else {
                Some(x)
            }
        }
        _ => None,
    }
}

/// Branch composition: the larger of two bounds. `max` of two distinct
/// polynomials is not a polynomial, so where neither dominates the other
/// coefficient-wise this takes their sum — a valid upper bound on the max
/// for the non-negative cone both sides live in.
fn sb_max(a: SBound, b: SBound) -> SBound {
    match (a, b) {
        (Some(x), Some(y)) => {
            if poly_ge(&x, &y) {
                Some(x)
            } else if poly_ge(&y, &x) {
                Some(y)
            } else {
                sb_add(Some(x), Some(y))
            }
        }
        _ => None,
    }
}

fn poly_ge(a: &PolyBound, b: &PolyBound) -> bool {
    let mut d = a.clone();
    if d.absorb(b, -1).is_none() {
        return false;
    }
    d.constant >= 0 && d.terms.values().all(|c| *c >= 0)
}

/// Is this bound expression the bare word `auto`?
fn is_auto_bound(e: &Expr) -> bool {
    matches!(&e.kind, ExprKind::Path { path, .. } if path.segments.len() == 1 && path.segments[0].name == "auto")
}

/// What the surface says about one dimension of one function.
enum Declared {
    /// Nothing written (or `<= auto` written): synthesis owes the bound.
    Absent,
    /// A written bound this pass can read as a polynomial.
    Known(PolyBound),
    /// A written bound past the polynomial caps: callers cannot substitute
    /// it, so it behaves as ⊤ *for substitution* while still counting as
    /// declared (no synthesis is materialised over it).
    Opaque,
}

fn declared_of(decl: &FnDecl, dim: SynthDim) -> Declared {
    for b in &decl.clauses.cost {
        if SynthDim::from_cost_dim(b.dim) != Some(dim) {
            continue;
        }
        if is_auto_bound(&b.expr) {
            return Declared::Absent;
        }
        let positions = param_positions(&decl.params);
        return match poly_bound(&b.expr, &positions) {
            Some(p) => Declared::Known(p),
            None => Declared::Opaque,
        };
    }
    Declared::Absent
}

/// The surface declaration behind one lowered function, plus the two facts
/// the boundary rule (§4) reads: `pub` and `#[export]`.
#[derive(Clone, Copy)]
struct Surf<'a> {
    decl: &'a FnDecl,
    vis_pub: bool,
    exported: bool,
    span: Span,
}

fn surface_index<'a>(
    flat: &'a [(Vec<String>, Item)],
) -> (
    BTreeMap<String, Surf<'a>>,
    BTreeMap<String, Option<Surf<'a>>>,
) {
    fn qualified(module: &[String], name: &str) -> String {
        if module.is_empty() {
            name.to_string()
        } else {
            format!("{}::{name}", module.join("::"))
        }
    }
    let mut exact: BTreeMap<String, Surf<'a>> = BTreeMap::new();
    let mut bare: BTreeMap<String, Option<Surf<'a>>> = BTreeMap::new();
    fn note<'a>(bare: &mut BTreeMap<String, Option<Surf<'a>>>, key: &str, surf: Surf<'a>) {
        bare.entry(key.to_string())
            .and_modify(|e| *e = None)
            .or_insert(Some(surf));
    }
    for (module, item) in flat {
        let vis_pub = item.vis == lattice_ast::surface::Vis::Pub;
        let exported = item.has_attr("export");
        match &item.kind {
            ItemKind::Fn(decl) => {
                let surf = Surf {
                    decl,
                    vis_pub,
                    exported,
                    span: item.span,
                };
                let key = qualified(module, &decl.name.name);
                note(&mut bare, &key, surf);
                exact.insert(key, surf);
            }
            ItemKind::Impl(imp) => {
                let owner = crate::types::head_name(&imp.self_ty);
                for it in &imp.items {
                    if let lattice_ast::surface::ImplItem::Fn(decl) = it {
                        let surf = Surf {
                            decl,
                            vis_pub,
                            exported,
                            span: item.span,
                        };
                        let key = format!("{owner}::{}", decl.name.name);
                        note(&mut bare, &key, surf);
                        exact.insert(key, surf);
                    }
                }
            }
            _ => {}
        }
    }
    (exact, bare)
}

fn lookup_surf<'a>(
    exact: &BTreeMap<String, Surf<'a>>,
    bare: &BTreeMap<String, Option<Surf<'a>>>,
    core_name: &str,
) -> Option<Surf<'a>> {
    if let Some(s) = exact.get(core_name) {
        return Some(*s);
    }
    let tail = core_name.rsplit("::").next().unwrap_or(core_name);
    bare.get(tail).copied().flatten()
}

/// Loop measures of one function, read once from the surface body.
struct LoopCtx {
    /// `(measure polynomial, is_half_decay)` for every `while`/`fold` meas.
    meas: Vec<(PolyBound, bool)>,
    /// `hi − lo` for every `for` whose `lo` is a constant.
    for_uppers: Vec<PolyBound>,
    /// Every loop `inv` in the body: it bounds the measure on every
    /// iteration, so it bounds the initial value too.
    invs: Vec<Expr>,
}

fn loop_ctx(decl: &FnDecl, positions: &BTreeMap<String, usize>) -> LoopCtx {
    let mut ctx = LoopCtx {
        meas: Vec::new(),
        for_uppers: Vec::new(),
        invs: Vec::new(),
    };
    visit_block(&decl.body, &mut |e| {
        match &e.kind {
            ExprKind::While {
                state, meas, inv, ..
            }
            | ExprKind::Fold {
                state, meas, inv, ..
            } => {
                if let Some((m, decay)) = meas {
                    // μ₀ is the measure at loop entry: the measure over the
                    // loop's own locals, read at their initial values (`with
                    // (i = 0)` gives `n - i` the entry value `n`).
                    let mut inits: BTreeMap<String, PolyBound> = BTreeMap::new();
                    for init in state {
                        if let Some(pv) = poly_bound(&init.value, positions) {
                            if pv
                                .terms
                                .keys()
                                .all(|mono| mono.iter().all(|a| a.starts_with('#')))
                            {
                                inits.insert(init.name.name.clone(), pv);
                            }
                        }
                    }
                    if let Some(p) = poly_bound(m, positions) {
                        if let Some(mu0) = meas_initial(&p, &inits) {
                            ctx.meas.push((mu0, decay == "HALF"));
                        }
                    }
                }
                if let Some(inv) = inv {
                    ctx.invs.push((**inv).clone());
                }
            }
            ExprKind::For { lo, hi, inv, .. } => {
                if let (Some(hip), Some(lop)) =
                    (poly_bound(hi, positions), poly_bound(lo, positions))
                {
                    if lop.terms.is_empty() && lop.constant >= 0 {
                        if let Some(d) = sb_sub(Some(hip), Some(lop)) {
                            ctx.for_uppers.push(d);
                        }
                    }
                }
                if let Some(inv) = inv {
                    ctx.invs.push((**inv).clone());
                }
            }
            _ => {}
        }
    });
    ctx
}

/// The entry value of a measure: its linear form with the loop locals
/// replaced by their initial polynomials. An atom that is neither a
/// parameter (`#<position>`) nor an initialised local refuses the reading.
fn meas_initial(meas: &PolyBound, inits: &BTreeMap<String, PolyBound>) -> Option<PolyBound> {
    let (constant, terms) = meas.linear_part()?;
    let mut acc = PolyBound::constant(constant);
    for (atom, coeff) in &terms {
        if atom.starts_with('#') {
            acc.add_term(vec![atom.clone()], *coeff)?;
        } else {
            let init = inits.get(atom)?;
            let mut scaled = init.clone();
            scaled.scale(*coeff)?;
            acc.absorb(&scaled, 1)?;
        }
    }
    Some(acc)
}

/// Flatten `a && b && …` conjuncts.
fn conjuncts<'a>(e: &'a Expr, out: &mut Vec<&'a Expr>) {
    if let ExprKind::Binary {
        op: lattice_ast::surface::BinOp::And,
        lhs,
        rhs,
    } = &e.kind
    {
        conjuncts(lhs, out);
        conjuncts(rhs, out);
    } else {
        out.push(e);
    }
}

/// One conjunct read as an upper bound on the measure's linear form:
/// `μ <= E`, `E >= μ`, `μ < E` (strict adds one), for either orientation.
/// `E` must not itself mention the measure.
fn cmp_upper(
    e: &Expr,
    meas_lin: &(i128, BTreeMap<String, i128>),
    positions: &BTreeMap<String, usize>,
) -> Option<PolyBound> {
    let (op, lhs, rhs) = match &e.kind {
        ExprKind::Binary { op, lhs, rhs } => (op, lhs, rhs),
        _ => return None,
    };
    use lattice_ast::surface::BinOp;
    let (lp, rp) = (
        poly_bound(lhs, positions)?.linear_part()?,
        poly_bound(rhs, positions)?.linear_part()?,
    );
    let mentions_meas = |lin: &(i128, BTreeMap<String, i128>)| {
        lin.1.keys().any(|atom| meas_lin.1.contains_key(atom))
    };
    let as_poly = |lin: &(i128, BTreeMap<String, i128>)| {
        let mut p = PolyBound::constant(lin.0);
        for (atom, coeff) in &lin.1 {
            let _ = p.add_term(vec![atom.clone()], *coeff);
        }
        p
    };
    match op {
        BinOp::Le if lp == *meas_lin && !mentions_meas(&rp) => Some(as_poly(&rp)),
        BinOp::Lt if lp == *meas_lin && !mentions_meas(&rp) => {
            let mut p = as_poly(&rp);
            p.constant += 1;
            Some(p)
        }
        BinOp::Ge if rp == *meas_lin && !mentions_meas(&lp) => Some(as_poly(&lp)),
        BinOp::Gt if rp == *meas_lin && !mentions_meas(&lp) => {
            let mut p = as_poly(&lp);
            p.constant += 1;
            Some(p)
        }
        BinOp::Eq if lp == *meas_lin && !mentions_meas(&rp) => Some(as_poly(&rp)),
        BinOp::Eq if rp == *meas_lin && !mentions_meas(&lp) => Some(as_poly(&lp)),
        _ => None,
    }
}

/// The initial measure μ₀, bounded above by a linear reading of
/// `requires` and loop `inv`s. A constant measure needs no reading. When
/// several conjuncts bound μ₀, a constant bound wins (it is the strongest
/// claim of the same shape); ties break by clause order, so the result is
/// deterministic.
fn mu_upper(meas: &PolyBound, clauses: &[Expr], positions: &BTreeMap<String, usize>) -> SBound {
    if meas.terms.is_empty() {
        return if meas.constant >= 0 {
            sb_const(meas.constant)
        } else {
            None
        };
    }
    let meas_lin = meas.linear_part()?;
    let mut first: Option<PolyBound> = None;
    for clause in clauses {
        let mut parts = Vec::new();
        conjuncts(clause, &mut parts);
        for part in parts {
            if let Some(up) = cmp_upper(part, &meas_lin, positions) {
                if up.terms.is_empty() && up.constant >= 0 {
                    return Some(up);
                }
                if first.is_none() && up.constant >= 0 {
                    first = Some(up);
                }
            }
        }
    }
    first
}

/// Strong-component decomposition (Tarjan) over `0..n`.
fn tarjan_scc(n: usize, succs: &[Vec<usize>]) -> Vec<Vec<usize>> {
    struct T {
        index: Vec<Option<usize>>,
        low: Vec<usize>,
        on_stack: Vec<bool>,
        stack: Vec<usize>,
        counter: usize,
        out: Vec<Vec<usize>>,
    }
    fn visit(t: &mut T, succs: &[Vec<usize>], v: usize) {
        t.index[v] = Some(t.counter);
        t.low[v] = t.counter;
        t.counter += 1;
        t.stack.push(v);
        t.on_stack[v] = true;
        for &w in &succs[v] {
            if t.index[w].is_none() {
                visit(t, succs, w);
                t.low[v] = t.low[v].min(t.low[w]);
            } else if t.on_stack[w] {
                t.low[v] = t.low[v].min(t.index[w].unwrap());
            }
        }
        if t.low[v] == t.index[v].unwrap() {
            let mut comp = Vec::new();
            loop {
                let w = t.stack.pop().unwrap();
                t.on_stack[w] = false;
                comp.push(w);
                if w == v {
                    break;
                }
            }
            t.out.push(comp);
        }
    }
    let mut t = T {
        index: vec![None; n],
        low: vec![0; n],
        on_stack: vec![false; n],
        stack: Vec::new(),
        counter: 0,
        out: Vec::new(),
    };
    for v in 0..n {
        if t.index[v].is_none() {
            visit(&mut t, succs, v);
        }
    }
    t.out
}

/// SCCs of a graph, in the order a callee-before-caller walk needs: a
/// component is emitted only after every component it calls into.
/// Deterministic (smallest ready id first).
fn callees_first(sccs: &[Vec<usize>], succs: &[Vec<usize>], scc_of: &[usize]) -> Vec<usize> {
    let m = sccs.len();
    let mut pending: Vec<usize> = vec![0; m];
    let mut dag: Vec<Vec<usize>> = vec![Vec::new(); m];
    for (v, outs) in succs.iter().enumerate() {
        let from = scc_of[v];
        for &w in outs {
            let to = scc_of[w];
            if to != from && !dag[from].contains(&to) {
                dag[from].push(to);
                pending[from] += 1;
            }
        }
    }
    let mut order = Vec::with_capacity(m);
    let mut done = vec![false; m];
    loop {
        let next = (0..m)
            .find(|&s| !done[s] && pending[s] == 0)
            .or_else(|| (0..m).find(|&s| !done[s]));
        let Some(s) = next else { break };
        done[s] = true;
        order.push(s);
        for from in 0..m {
            if !done[from] && dag[from].contains(&s) {
                pending[from] -= 1;
            }
        }
    }
    order
}

/// A table cell: not yet computed, underivable (⊤), or derived.
#[derive(Clone)]
enum Cell {
    Todo,
    Top,
    Known(PolyBound),
}

impl Cell {
    fn bound(&self) -> SBound {
        match self {
            Cell::Known(p) => Some(p.clone()),
            _ => None,
        }
    }
}

/// Substitution at a call: callee atoms are `#<position>`; an atom that is
/// not a parameter position cannot be read in the caller's terms, so the
/// whole call is ⊤ rather than a bound in the wrong variables.
fn subst(cb: &PolyBound, args: &[PolyBound]) -> SBound {
    let mut acc = PolyBound::constant(0);
    for (mono, coeff) in &cb.terms {
        let mut term = PolyBound::constant(1);
        for atom in mono {
            let pos = atom
                .strip_prefix('#')
                .and_then(|n| n.parse::<usize>().ok())
                .filter(|p| atom == &format!("#{p}"))?;
            let arg = args.get(pos)?;
            term = sb_mul(Some(term), Some(arg.clone()))?;
        }
        term.scale(*coeff)?;
        if term.constant < 0 || term.terms.values().any(|c| *c < 0) {
            return None;
        }
        acc = sb_add(Some(acc), Some(term))?;
    }
    if cb.constant != 0 {
        acc = sb_add(Some(acc), sb_const(cb.constant))?;
    }
    if acc.constant < 0 || acc.terms.values().any(|c| *c < 0) {
        return None;
    }
    Some(acc)
}

/// Static size of one allocation element type, for the loose `mem` sum.
/// Only primitive spellings are read; anything composed is ⊤ for `mem`
/// (`sizeof` over layout is the Phase C peak algebra's business).
fn sizeof_prim(ty: &str) -> Option<u64> {
    Some(match ty {
        "bool" | "u8" | "i8" => 1,
        "u16" | "i16" => 2,
        "u32" | "i32" | "f32" | "char" => 4,
        "u64" | "i64" | "f64" | "usize" | "isize" => 8,
        "u128" | "i128" => 16,
        _ => return None,
    })
}

fn round_up_64(bytes: u64) -> u64 {
    bytes.div_ceil(8) * 8
}

/// Value definitions of one function, for reconstructing call arguments.
/// Parameters of the entry region become `#<decl position>` atoms; every
/// other region parameter is opaque here (its value on a loop edge is an
/// argument of the terminator, and reading it would need a symbolic
/// environment along the path — a later phase).
struct DefMap<'a> {
    f: &'a CoreFn,
    def: BTreeMap<ValueId, (usize, usize)>,
    params: BTreeMap<ValueId, PolyBound>,
}

impl<'a> DefMap<'a> {
    fn new(f: &'a CoreFn, decl: Option<&FnDecl>) -> DefMap<'a> {
        let mut def = BTreeMap::new();
        for (ri, r) in f.regions.iter().enumerate() {
            for (ii, ins) in r.instrs.iter().enumerate() {
                if let Some(v) = ins.result {
                    def.insert(v, (ri, ii));
                }
            }
        }
        let mut params = BTreeMap::new();
        if let Some(decl) = decl {
            let positions = param_positions(&decl.params);
            let atom = |pos: usize| PolyBound {
                constant: 0,
                terms: [(vec![format!("#{pos}")], 1)].into_iter().collect(),
            };
            if let Some(entry) = f.regions.iter().find(|r| r.id == f.entry) {
                for (i, &(v, _)) in entry.params.iter().enumerate() {
                    if let Some(cp) = f.params.get(i) {
                        if let Some(&pos) = positions.get(cp.name.as_str()) {
                            params.insert(v, atom(pos));
                        }
                    }
                }
            }
            // Lowering materialises parameters as `Ghost("param <name>")`
            // instructions in the entry region — read those too.
            for r in &f.regions {
                for ins in &r.instrs {
                    if let (Some(v), Op::Ghost { note }) = (ins.result, &ins.op) {
                        if let Some(name) = note.strip_prefix("param ") {
                            if let Some(&pos) = positions.get(name.trim()) {
                                params.insert(v, atom(pos));
                            }
                        }
                    }
                }
            }
        }
        DefMap { f, def, params }
    }

    fn expr_of(&self, v: ValueId, visiting: &mut BTreeSet<ValueId>) -> SBound {
        if let Some(p) = self.params.get(&v) {
            return Some(p.clone());
        }
        if !visiting.insert(v) {
            return None;
        }
        let result = 'compute: {
            let Some(&(ri, ii)) = self.def.get(&v) else {
                break 'compute None;
            };
            let ins = &self.f.regions[ri].instrs[ii];
            match &ins.op {
                Op::Ghost { .. } => ins.lits.iter().find_map(|l| match l {
                    LitVal::Int(k) => Some(PolyBound::constant(*k)),
                    _ => None,
                }),
                Op::Copy { .. } => match ins.operands.first() {
                    Some(&o) => self.expr_of(o, visiting),
                    None => None,
                },
                Op::Arith { kind, .. } => {
                    let (Some(&x), Some(&y)) = (ins.operands.first(), ins.operands.get(1)) else {
                        break 'compute None;
                    };
                    let (Some(a), Some(b)) = (self.expr_of(x, visiting), self.expr_of(y, visiting))
                    else {
                        break 'compute None;
                    };
                    match kind {
                        ArithKind::Add => sb_add(Some(a), Some(b)),
                        ArithKind::Mul => sb_mul(Some(a), Some(b)),
                        ArithKind::Sub => {
                            let mut d = a;
                            d.absorb(&b, -1).map(|()| d)
                        }
                    }
                }
                _ => None,
            }
        };
        visiting.remove(&v);
        result
    }
}

/// Call-graph plus bound table shared by the per-function walks.
struct SynthCtx<'a> {
    funcs: &'a mut [CoreFn],
    decls: BTreeMap<String, Surf<'a>>,
    by_hash: BTreeMap<String, usize>,
    by_name: BTreeMap<String, usize>,
    by_tail: BTreeMap<String, Option<usize>>,
    table: BTreeMap<String, [Cell; 3]>,
    /// Hashes of the recursive SCC currently being costed, if any.
    scc_now: BTreeSet<String>,
}

impl<'a> SynthCtx<'a> {
    fn resolve_idx(&self, target: &CallTarget) -> Option<usize> {
        match target {
            CallTarget::Hash(hex) => self.by_hash.get(hex.as_str()).copied(),
            CallTarget::Builtin(name) | CallTarget::Bind(name) => self
                .by_name
                .get(name.as_str())
                .copied()
                .or_else(|| self.by_tail.get(name.as_str()).copied().flatten()),
        }
    }

    fn resolve_name(&self, name: &str) -> Option<usize> {
        self.by_name
            .get(name)
            .copied()
            .or_else(|| self.by_tail.get(name).copied().flatten())
    }

    /// The bound a call to `callee` may substitute in `dim`: a declared
    /// bound always counts (it is the callee's signed contract); inside a
    /// recursive SCC only a declared bound counts, never a half-derived
    /// one.
    fn callee_bound(&self, callee: usize, dim: SynthDim) -> SBound {
        let f = &self.funcs[callee];
        if let Some(surf) = self.decls.get(f.name.as_str()) {
            if let Declared::Known(p) = declared_of(surf.decl, dim) {
                return Some(p);
            }
        }
        if self.scc_now.contains(f.hash.hex.as_str()) {
            return None;
        }
        self.table
            .get(f.hash.hex.as_str())
            .and_then(|cells| cells[dim.idx()].bound())
    }

    fn call_bound(
        &self,
        caller: &CoreFn,
        args: &[ValueId],
        callee: usize,
        dim: SynthDim,
    ) -> SBound {
        let surf = self.decls.get(caller.name.as_str()).map(|s| s.decl);
        let dm = DefMap::new(caller, surf);
        let mut arg_polys = Vec::with_capacity(args.len());
        for &a in args {
            arg_polys.push(dm.expr_of(a, &mut BTreeSet::new())?);
        }
        let cb = self.callee_bound(callee, dim)?;
        let sub = subst(&cb, &arg_polys)?;
        // The call step itself is one `time`/`work` unit and zero bytes.
        sb_add(
            Some(sub),
            sb_const(if dim == SynthDim::Mem { 0 } else { 1 }),
        )
    }

    fn instr_cost(
        &self,
        caller: &CoreFn,
        ins: &lattice_ast::core::CoreInstr,
        dim: SynthDim,
    ) -> SBound {
        match &ins.op {
            Op::Ghost { .. } | Op::Copy { .. } | Op::CapCheck { .. } | Op::Assert { .. } => {
                sb_const(0)
            }
            Op::Call { target, nargs } => {
                let n = (*nargs as usize).min(ins.operands.len());
                match self.resolve_idx(target) {
                    Some(c) => self.call_bound(caller, &ins.operands[..n], c, dim),
                    None => match target {
                        CallTarget::Builtin(_) => {
                            sb_const(if dim == SynthDim::Mem { 0 } else { 1 })
                        }
                        _ => None,
                    },
                }
            }
            Op::Grad { target } => match self.resolve_idx(target) {
                Some(c) => self.call_bound(caller, &ins.operands, c, dim),
                None => match target {
                    CallTarget::Builtin(_) => sb_const(if dim == SynthDim::Mem { 0 } else { 1 }),
                    _ => None,
                },
            },
            Op::FfiCall { symbol, nargs, .. } => {
                let n = (*nargs as usize).min(ins.operands.len());
                match self.resolve_name(symbol) {
                    Some(c) => self.call_bound(caller, &ins.operands[..n], c, dim),
                    None => None,
                }
            }
            Op::Alloc { ty, count } | Op::TryAlloc { ty, count } | Op::AllocFill { ty, count } => {
                if dim == SynthDim::Mem {
                    let each = sizeof_prim(ty)?;
                    Some(PolyBound::constant(
                        round_up_64(each * *count as u64) as i128
                    ))
                } else if matches!(ins.op, Op::AllocFill { .. }) {
                    sb_const(*count as i128)
                } else {
                    sb_const(1)
                }
            }
            Op::CopySlice => None,
            // `mem` counts live bytes: only allocation-shaped operations
            // add any; everything else is zero bytes in this dimension.
            _ if dim == SynthDim::Mem => sb_const(0),
            _ => sb_const(1),
        }
    }

    /// Cost of one region in `dim`. A `par` region is split into its lane
    /// slices (backward from the `ParJoin` operands): instructions in no
    /// slice execute once before the fork; `time` takes the dearest lane
    /// plus one spawn axiom, `work` sums lanes plus one spawn axiom per
    /// extra lane, and `mem` sums lanes (a loose peak bound, Phase C).
    fn region_cost(
        &self,
        f: &CoreFn,
        region: &lattice_ast::core::CoreRegion,
        dim: SynthDim,
    ) -> SBound {
        let joins: Vec<usize> = region
            .instrs
            .iter()
            .enumerate()
            .filter_map(|(i, ins)| matches!(ins.op, Op::ParJoin { .. }).then_some(i))
            .collect();
        if joins.is_empty() {
            let mut acc = sb_const(0);
            for ins in &region.instrs {
                acc = sb_add(acc, self.instr_cost(f, ins, dim));
            }
            return acc;
        }
        if joins.len() > 1 {
            return None;
        }
        let join = &region.instrs[joins[0]];
        if join.operands.is_empty() {
            return None;
        }
        let def_of: BTreeMap<ValueId, usize> = region
            .instrs
            .iter()
            .enumerate()
            .filter_map(|(i, ins)| ins.result.map(|v| (v, i)))
            .collect();
        let mut slices: Vec<BTreeSet<usize>> = Vec::new();
        for &opnd in &join.operands {
            let mut slice = BTreeSet::new();
            let mut stack = vec![opnd];
            while let Some(v) = stack.pop() {
                if let Some(&ii) = def_of.get(&v) {
                    if slice.insert(ii) {
                        stack.extend(region.instrs[ii].operands.iter().copied());
                    }
                }
            }
            slices.push(slice);
        }
        let lane_counts: Vec<BTreeSet<usize>> = {
            let mut counts = vec![BTreeSet::new(); region.instrs.len()];
            for (li, slice) in slices.iter().enumerate() {
                for &ii in slice {
                    counts[ii].insert(li);
                }
            }
            counts
        };
        let mut lane_costs: Vec<SBound> = Vec::new();
        for slice in &slices {
            let mut acc = sb_const(0);
            for &ii in slice {
                if lane_counts[ii].len() == 1 {
                    acc = sb_add(acc, self.instr_cost(f, &region.instrs[ii], dim));
                }
            }
            lane_costs.push(acc);
        }
        let mut fork = sb_const(0);
        for (ii, ins) in region.instrs.iter().enumerate() {
            if ii == joins[0] || lane_counts[ii].len() == 1 {
                continue;
            }
            fork = sb_add(fork, self.instr_cost(f, ins, dim));
        }
        let lanes = lane_costs.len();
        match dim {
            SynthDim::Time => {
                let mut dearest = sb_const(0);
                for lc in lane_costs {
                    dearest = sb_max(dearest, lc);
                }
                sb_add(sb_add(fork, dearest), sb_const(1024))
            }
            SynthDim::Work => {
                let mut total = fork;
                for lc in lane_costs {
                    total = sb_add(total, lc);
                }
                sb_add(total, sb_const(1024 * (lanes as i128 - 1).max(0)))
            }
            SynthDim::Mem => {
                let mut total = fork;
                for lc in lane_costs {
                    total = sb_add(total, lc);
                }
                total
            }
        }
    }

    /// `Iter` for one loop SCC: the measure's initial value bounded by
    /// `requires`/`inv`, under the uniqueness rule in the module comment.
    /// A `HALF` decay fold is `bitlen(μ₀) ≤ 128` for every machine measure.
    fn iter_for(&self, f: &CoreFn, scc: &[usize]) -> SBound {
        let surf = self.decls.get(f.name.as_str())?;
        let decl = surf.decl;
        let positions = param_positions(&decl.params);
        // A HALF fold anywhere in the SCC bounds the trip count outright.
        for &ri in scc {
            for ins in &f.regions[ri].instrs {
                if let Op::FoldBegin {
                    decay: Decay::Half, ..
                } = ins.op
                {
                    return sb_const(128);
                }
            }
        }
        let loops = loop_ctx(decl, &positions);
        let mut distinct: Vec<(i128, BTreeMap<Vec<String>, i128>)> = Vec::new();
        let mut half = false;
        for (p, is_half) in &loops.meas {
            let key = (p.constant, p.terms.clone());
            if !distinct.contains(&key) {
                distinct.push(key);
            }
            half = *is_half;
        }
        if distinct.len() == 1 {
            if half {
                return sb_const(128);
            }
            let meas = &loops.meas[0].0;
            let mut clauses: Vec<Expr> = decl.clauses.requires.clone();
            clauses.extend(loops.invs.iter().cloned());
            return mu_upper(meas, &clauses, &positions);
        }
        if loops.meas.is_empty() {
            let mut fdistinct: Vec<(i128, BTreeMap<Vec<String>, i128>)> = Vec::new();
            for p in &loops.for_uppers {
                let key = (p.constant, p.terms.clone());
                if !fdistinct.contains(&key) {
                    fdistinct.push(key);
                }
            }
            if fdistinct.len() == 1 {
                return Some(loops.for_uppers[0].clone());
            }
        }
        None
    }

    /// Worst-path bound of one body in `dim` (§4.7 composition over the
    /// lowered CFG; loop SCCs priced by the `Iter` formula).
    fn body_bound(&self, f: &CoreFn, dim: SynthDim) -> SBound {
        let graph = RegionGraph::build(f);
        let np = graph.succs.len();
        if np == 0 {
            return None;
        }
        let entry = graph.index.get(&f.entry).copied()?;
        let reach = reachable(&graph.succs, entry);
        if !reach[entry] {
            return None;
        }
        let sccs = tarjan_scc(np, &graph.succs);
        // Keep only SCCs reachable from the entry; order them from the
        // entry component outward (predecessors before successors).
        let scc_of: Vec<usize> = {
            let mut m = vec![usize::MAX; np];
            for (si, comp) in sccs.iter().enumerate() {
                for &v in comp {
                    m[v] = si;
                }
            }
            m
        };
        let entry_scc = scc_of[entry];
        let mut order: Vec<usize> = Vec::new();
        let mut placed = vec![false; sccs.len()];
        placed[entry_scc] = true;
        order.push(entry_scc);
        loop {
            let mut progressed = false;
            for (si, comp) in sccs.iter().enumerate() {
                if placed[si] || !comp.iter().any(|&v| reach[v]) {
                    continue;
                }
                let ready = comp.iter().any(|&v| {
                    graph.preds[v]
                        .iter()
                        .any(|&p| placed[scc_of[p]] && scc_of[p] != si)
                });
                if ready {
                    placed[si] = true;
                    order.push(si);
                    progressed = true;
                }
            }
            if !progressed {
                break;
            }
        }
        let rcost: Vec<SBound> = f
            .regions
            .iter()
            .map(|r| self.region_cost(f, r, dim))
            .collect();
        let doms = dominators(&graph, entry, &reach);
        let mut dp_in: BTreeMap<usize, SBound> = BTreeMap::new();
        dp_in.insert(entry_scc, sb_const(0));
        let mut answer: SBound = None;
        let mut have_answer = false;
        for &si in &order {
            let comp = &sccs[si];
            let Some(entry_cost) = dp_in.get(&si).cloned() else {
                continue;
            };
            let cyclic = comp.len() > 1 || comp.iter().any(|&v| graph.succs[v].contains(&v));
            if !cyclic {
                let v = comp[0];
                let exit_val = sb_add(entry_cost.clone(), rcost[v].clone());
                let region = &f.regions[v];
                if matches!(
                    region.term,
                    Terminator::Ret(..) | Terminator::Stop(..) | Terminator::Yield(..)
                ) {
                    answer = if have_answer {
                        sb_max(answer, exit_val.clone())
                    } else {
                        exit_val.clone()
                    };
                    have_answer = true;
                }
                for &w in &graph.succs[v] {
                    let ws = scc_of[w];
                    if ws == si {
                        continue;
                    }
                    let merged = match dp_in.get(&ws) {
                        Some(old) => sb_max(old.clone(), exit_val.clone()),
                        None => exit_val.clone(),
                    };
                    dp_in.insert(ws, merged);
                }
                continue;
            }
            // A loop SCC: longest path inside without back-edges, priced by
            // Iter·(body + guard) + guard over the relative costs.
            let is_back = |u: usize, v: usize| -> bool {
                v == u || (u < doms.len() && doms[u].contains(&v) && v != u)
            };
            let mut val_at: BTreeMap<usize, SBound> = BTreeMap::new();
            for &v in comp {
                // Entry points take the component entry price (already the
                // max over outside predecessors, kept in `dp_in`).
                if v == entry || graph.preds[v].iter().any(|&p| scc_of[p] != si) {
                    val_at.insert(v, entry_cost.clone());
                }
            }
            for _ in 0..comp.len() {
                let mut changed = false;
                for &u in comp {
                    let Some(vu) = val_at.get(&u).cloned() else {
                        continue;
                    };
                    let cand = sb_add(vu, rcost[u].clone());
                    for &w in &graph.succs[u] {
                        if scc_of[w] != si || is_back(u, w) {
                            continue;
                        }
                        let merged = match val_at.get(&w) {
                            Some(old) => sb_max(old.clone(), cand.clone()),
                            None => cand.clone(),
                        };
                        if val_at.get(&w) != Some(&merged) {
                            val_at.insert(w, merged);
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
            let mut body_rel: SBound = sb_const(0);
            let mut guard_rel: SBound = sb_const(0);
            let mut has_back = false;
            for &u in comp {
                let Some(vu) = val_at.get(&u).cloned() else {
                    continue;
                };
                let rel = sb_sub(sb_add(vu, rcost[u].clone()), entry_cost.clone());
                let back = graph.succs[u]
                    .iter()
                    .any(|&w| scc_of[w] == si && is_back(u, w));
                let exits = graph.succs[u].iter().any(|&w| scc_of[w] != si);
                if back {
                    has_back = true;
                    body_rel = sb_max(body_rel, rel.clone());
                }
                if back || exits {
                    guard_rel = sb_max(guard_rel, rel);
                }
            }
            // A completing exit inside the loop body is priced by the same
            // Iter formula (it can only shorten the path).
            let iter = self.iter_for(f, comp);
            let per_trip = sb_add(body_rel, guard_rel.clone());
            let scc_val = sb_add(
                sb_add(entry_cost.clone(), sb_mul(iter, per_trip)),
                guard_rel,
            );
            let _ = has_back;
            // Completing terminators inside the SCC complete at loop price.
            if comp.iter().any(|&u| {
                matches!(
                    f.regions[u].term,
                    Terminator::Ret(..) | Terminator::Stop(..) | Terminator::Yield(..)
                )
            }) {
                answer = if have_answer {
                    sb_max(answer, scc_val.clone())
                } else {
                    scc_val.clone()
                };
                have_answer = true;
            }
            for &u in comp {
                for &w in &graph.succs[u] {
                    let ws = scc_of[w];
                    if ws == si {
                        continue;
                    }
                    let merged = match dp_in.get(&ws) {
                        Some(old) => sb_max(old.clone(), scc_val.clone()),
                        None => scc_val.clone(),
                    };
                    dp_in.insert(ws, merged);
                }
            }
        }
        if have_answer {
            answer
        } else {
            None
        }
    }
}

struct RegionGraph {
    index: BTreeMap<RegionId, usize>,
    succs: Vec<Vec<usize>>,
    preds: Vec<Vec<usize>>,
}

impl RegionGraph {
    fn build(f: &CoreFn) -> RegionGraph {
        // Regions are stored in creation order; index by position but
        // resolve ids through the map (ids need not be sequential).
        let mut index = BTreeMap::new();
        for (i, r) in f.regions.iter().enumerate() {
            index.insert(r.id, i);
        }
        let mut succs: Vec<Vec<usize>> = vec![Vec::new(); f.regions.len()];
        let mut preds: Vec<Vec<usize>> = vec![Vec::new(); f.regions.len()];
        for (i, r) in f.regions.iter().enumerate() {
            let targets: Vec<RegionId> = match &r.term {
                Terminator::Br {
                    then_region,
                    else_region,
                    ..
                } => vec![*then_region, *else_region],
                Terminator::Jmp { target, .. } => vec![*target],
                Terminator::Suspend(t, _) => vec![*t],
                Terminator::FoldBrk(t) | Terminator::ParJoin(t) => vec![*t],
                _ => Vec::new(),
            };
            for t in targets {
                if let Some(&j) = index.get(&t) {
                    if !succs[i].contains(&j) {
                        succs[i].push(j);
                    }
                    if !preds[j].contains(&i) {
                        preds[j].push(i);
                    }
                }
            }
        }
        RegionGraph {
            index,
            succs,
            preds,
        }
    }
}

fn reachable(succs: &[Vec<usize>], entry: usize) -> Vec<bool> {
    let mut seen = vec![false; succs.len()];
    let mut stack = vec![entry];
    seen[entry] = true;
    while let Some(v) = stack.pop() {
        for &w in &succs[v] {
            if !seen[w] {
                seen[w] = true;
                stack.push(w);
            }
        }
    }
    seen
}

/// Classic iterative dominators over the reachable regions.
fn dominators(graph: &RegionGraph, entry: usize, reach: &[bool]) -> Vec<BTreeSet<usize>> {
    let n = graph.succs.len();
    let all: BTreeSet<usize> = (0..n).filter(|&i| reach[i]).collect();
    let mut doms: Vec<BTreeSet<usize>> = vec![all.clone(); n];
    doms[entry] = BTreeSet::from([entry]);
    loop {
        let mut changed = false;
        for v in 0..n {
            if !reach[v] || v == entry {
                continue;
            }
            let mut preds = graph.preds[v]
                .iter()
                .filter(|&&p| reach[p])
                .copied()
                .collect::<Vec<_>>();
            if preds.is_empty() {
                continue;
            }
            let mut new = doms[preds.remove(0)].clone();
            for p in preds {
                new = new.intersection(&doms[p]).copied().collect();
            }
            new.insert(v);
            if new != doms[v] {
                doms[v] = new;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    doms
}

/// Render a synthesised polynomial in the function's own parameter names,
/// in the spelling `poly_bound` reads back. Negative coefficients never
/// reach here (substitution rejects them); a negative constant has no
/// upper-bound spelling and refuses the whole materialisation.
fn render_poly(p: &PolyBound, names: &[String]) -> Option<String> {
    if p.constant < 0 || p.terms.values().any(|c| *c <= 0) {
        return None;
    }
    let mut parts: Vec<String> = Vec::new();
    for (mono, coeff) in &p.terms {
        let atoms: Vec<String> = mono
            .iter()
            .map(|a| {
                if let Some(pos) = a
                    .strip_prefix('#')
                    .and_then(|n| n.parse::<usize>().ok())
                    .filter(|pos| a == &format!("#{pos}"))
                {
                    names.get(pos).cloned().unwrap_or_else(|| a.clone())
                } else {
                    a.clone()
                }
            })
            .collect();
        let body = atoms.join(" * ");
        parts.push(if *coeff == 1 {
            body
        } else {
            format!("{coeff} * {body}")
        });
    }
    if p.constant != 0 || parts.is_empty() {
        parts.push(p.constant.to_string());
    }
    Some(parts.join(" + "))
}

/// Synthesise worst-path bounds for every lowered function, materialise
/// the derived ones into `CoreFn.cost` (replacing a written `auto`,
/// appending the rest in dimension order) and rehash what changed, then
/// report `E4008/COST_UNDERIVABLE` at every contract boundary whose
/// dimension stayed ⊤. `lib` marks a `kind = "lib"` package (§4 boundary).
pub(crate) fn synthesize(
    funcs: &mut [CoreFn],
    flat: &[(Vec<String>, Item)],
    lib: bool,
) -> (Vec<Diagnostic>, Vec<SynthesizedFn>) {
    let (exact, bare) = surface_index(flat);
    let mut decls: BTreeMap<String, Surf> = BTreeMap::new();
    for f in funcs.iter() {
        if let Some(s) = lookup_surf(&exact, &bare, &f.name) {
            decls.insert(f.name.clone(), s);
        }
    }
    let mut by_hash: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_name: BTreeMap<String, usize> = BTreeMap::new();
    let mut by_tail: BTreeMap<String, Option<usize>> = BTreeMap::new();
    for (i, f) in funcs.iter().enumerate() {
        by_hash.insert(f.hash.hex.clone(), i);
        by_name.insert(f.name.clone(), i);
        let tail = f.name.rsplit("::").next().unwrap_or(f.name.as_str());
        by_tail
            .entry(tail.to_string())
            .and_modify(|e| *e = None)
            .or_insert(Some(i));
    }
    // Call edges (for the recursion rule) and the callee-first SCC order.
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); funcs.len()];
    for (i, f) in funcs.iter().enumerate() {
        for r in &f.regions {
            for ins in &r.instrs {
                let callee = match &ins.op {
                    Op::Call { target, .. } | Op::Grad { target } => match target {
                        CallTarget::Hash(hex) => by_hash.get(hex.as_str()).copied(),
                        CallTarget::Builtin(name) | CallTarget::Bind(name) => by_name
                            .get(name.as_str())
                            .copied()
                            .or_else(|| by_tail.get(name.as_str()).copied().flatten()),
                    },
                    Op::FfiCall { symbol, .. } => by_name
                        .get(symbol.as_str())
                        .copied()
                        .or_else(|| by_tail.get(symbol.as_str()).copied().flatten()),
                    _ => None,
                };
                if let Some(c) = callee {
                    if !edges[i].contains(&c) {
                        edges[i].push(c);
                    }
                }
            }
        }
    }
    let sccs = tarjan_scc(funcs.len(), &edges);
    let mut scc_of = vec![0usize; funcs.len()];
    for (si, comp) in sccs.iter().enumerate() {
        for &v in comp {
            scc_of[v] = si;
        }
    }
    let order = callees_first(&sccs, &edges, &scc_of);

    let mut table: BTreeMap<String, [Cell; 3]> = BTreeMap::new();
    for f in funcs.iter() {
        table.insert(f.hash.hex.clone(), [Cell::Todo, Cell::Todo, Cell::Todo]);
    }
    let old_hashes: Vec<String> = funcs.iter().map(|f| f.hash.hex.clone()).collect();

    let mut ctx = SynthCtx {
        funcs,
        decls,
        by_hash,
        by_name,
        by_tail,
        table,
        scc_now: BTreeSet::new(),
    };
    for dim in SYNTH_DIMS {
        for &si in &order {
            let comp = sccs[si].clone();
            let cyclic = comp.len() > 1 || comp.iter().any(|&v| edges[v].contains(&v));
            if !cyclic {
                let v = comp[0];
                let f = &ctx.funcs[v];
                let cell = match f.kind {
                    FnKind::Stream | FnKind::Chor => Cell::Top,
                    FnKind::Extern => match_declared(ctx_declared(ctx_surf(&ctx, v), dim)),
                    _ => match ctx_declared(ctx_surf(&ctx, v), dim) {
                        Declared::Known(p) => Cell::Known(p),
                        Declared::Opaque => Cell::Top,
                        Declared::Absent => match ctx.body_bound(f, dim) {
                            Some(p) => Cell::Known(p),
                            None => Cell::Top,
                        },
                    },
                };
                let h = f.hash.hex.clone();
                ctx.table
                    .entry(h)
                    .or_insert([Cell::Todo, Cell::Todo, Cell::Todo])[dim.idx()] = cell;
                continue;
            }
            // Recursive SCC: a member with no declared bound anywhere in
            // the SCC is ⊤; with one, members derive against declared
            // bounds only (never against each other's half-derivations).
            let any_declared = comp
                .iter()
                .any(|&v| matches!(ctx_declared(ctx_surf(&ctx, v), dim), Declared::Known(_)));
            ctx.scc_now = comp
                .iter()
                .map(|&v| ctx.funcs[v].hash.hex.clone())
                .collect();
            for &v in &comp {
                let f = &ctx.funcs[v];
                let cell = match f.kind {
                    FnKind::Stream | FnKind::Chor => Cell::Top,
                    FnKind::Extern => match_declared(ctx_declared(ctx_surf(&ctx, v), dim)),
                    _ => match ctx_declared(ctx_surf(&ctx, v), dim) {
                        Declared::Known(p) => Cell::Known(p),
                        Declared::Opaque => Cell::Top,
                        Declared::Absent => {
                            if !any_declared {
                                Cell::Top
                            } else {
                                match ctx.body_bound(f, dim) {
                                    Some(p) => Cell::Known(p),
                                    None => Cell::Top,
                                }
                            }
                        }
                    },
                };
                let h = f.hash.hex.clone();
                ctx.table
                    .entry(h)
                    .or_insert([Cell::Todo, Cell::Todo, Cell::Todo])[dim.idx()] = cell;
            }
            ctx.scc_now = BTreeSet::new();
        }
    }

    // Boundary refusal (§4): a dimension that resolved neither explicitly
    // nor by synthesis at a contract boundary is E4008. Stream/chor steps
    // are exempt today (segment pricing is a later phase), as are private
    // and app-`pub` functions, which simply claim no bound.
    let mut diags = Vec::new();
    for (i, f) in ctx.funcs.iter().enumerate() {
        if matches!(f.kind, FnKind::Stream | FnKind::Chor) {
            continue;
        }
        // Compiler-generated support code (the drop glue of step 3b and
        // its kin) is not a contract boundary: nobody wrote it, nobody can
        // declare a bound on it, and refusing it would fail every lib
        // package that drops a container.
        if f.name.starts_with("__lat_") {
            continue;
        }
        let surf = ctx_surf(&ctx, i);
        let boundary = f.kind == FnKind::Extern
            || surf
                .map(|s| s.exported || (lib && s.vis_pub) || (f.kind == FnKind::Async && s.vis_pub))
                .unwrap_or(false);
        if !boundary {
            continue;
        }
        for dim in SYNTH_DIMS {
            let declared_absent = matches!(ctx_declared(surf, dim), Declared::Absent);
            if !declared_absent {
                continue;
            }
            let derived = ctx
                .table
                .get(&old_hashes[i])
                .map(|c| matches!(c[dim.idx()], Cell::Known(_)))
                .unwrap_or(false);
            if derived {
                continue;
            }
            let span = surf.map(|s| s.span).unwrap_or(Span::dummy());
            let mut d = Diagnostic::new(
                ErrorCode::CostUnderivable,
                span,
                format!(
                    "`{}` has no derivable `{}` bound: it is not declared, and the \
                     synthesiser could not certify one from the body (an unreadable \
                     loop measure, an opaque callee, or a recursive cycle with no \
                     declared bound — COST-AUTO §3). At a contract boundary an \
                     underivable dimension is refused rather than guessed \
                     (E4008). Declare `cost({} <= …)`, or restructure so the \
                     bound derives",
                    f.name,
                    dim.name(),
                    dim.name()
                ),
            )
            .with_subcode("COST_UNDERIVABLE");
            d.goal = Some(format!(
                "`{}` must resolve a `{}` bound",
                f.name,
                dim.name()
            ));
            diags.push(d);
        }
    }

    // Materialise derived bounds into `CoreFn.cost` and rehash (§3: the
    // bound is part of the signature callers substitute). Declared entries
    // are never rewritten; a written `auto` is replaced in place; missing
    // dimensions append in time/work/mem order.
    let funcs: &mut [CoreFn] = &mut *ctx.funcs;
    let mut synthesized: Vec<SynthesizedFn> = Vec::with_capacity(funcs.len());
    for (i, f) in funcs.iter_mut().enumerate() {
        let cells = &ctx.table[&old_hashes[i]];
        let names: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
        let mut bounds: [Option<PolyBound>; 3] = [None, None, None];
        let mut changed = false;
        for dim in SYNTH_DIMS {
            if let Cell::Known(p) = &cells[dim.idx()] {
                bounds[dim.idx()] = Some(p.clone());
                if matches!(f.kind, FnKind::Stream | FnKind::Chor) {
                    continue;
                }
                let declared_text = f
                    .cost
                    .iter()
                    .find(|(d, _)| d == dim.name())
                    .map(|(_, t)| t.clone());
                match declared_text {
                    Some(t) if t.trim() != "auto" => {}
                    _existing => {
                        if let Some(text) = render_poly(p, &names) {
                            match f.cost.iter_mut().find(|(d, _)| d == dim.name()) {
                                Some(e) => {
                                    e.1 = text;
                                }
                                None => f.cost.push((dim.name().to_string(), text)),
                            }
                            changed = true;
                        }
                    }
                }
            }
        }
        if changed {
            f.hash = lattice_ast::hash::canonical_fn(f);
        }
        synthesized.push(SynthesizedFn {
            name: f.name.clone(),
            bounds,
        });
    }
    (diags, synthesized)
}

fn ctx_surf<'a>(ctx: &SynthCtx<'a>, v: usize) -> Option<Surf<'a>> {
    let f = &ctx.funcs[v];
    ctx.decls.get(f.name.as_str()).copied()
}

fn ctx_declared(surf: Option<Surf>, dim: SynthDim) -> Declared {
    match surf {
        Some(s) => declared_of(s.decl, dim),
        None => Declared::Absent,
    }
}

fn match_declared(d: Declared) -> Cell {
    match d {
        Declared::Known(p) => Cell::Known(p),
        _ => Cell::Top,
    }
}

/// Every lowered function whose constant declared `time`/`work` bound is
/// below its inferred minimum, as `E4007/COST_UNDERDECLARED`. Stream and
/// chor steps are exempt (their flat number is a per-step budget, §4.6 —
/// the same exemption `check_items` applies).
pub fn check_core(funcs: &[CoreFn], flat: &[(Vec<String>, Item)]) -> Vec<Diagnostic> {
    if funcs.is_empty() {
        return Vec::new();
    }
    let spans = surface_spans(flat);
    let resolver = Resolver::new(funcs);
    let mut out = Vec::new();
    for dim in ["time", "work"] {
        let mins = inferred_minima(funcs, &resolver, dim);
        if mins.is_empty() {
            continue;
        }
        for f in funcs {
            if matches!(f.kind, FnKind::Stream | FnKind::Chor) {
                continue;
            }
            let Some(declared) = declared_const(f, dim) else {
                continue;
            };
            let m = mins.get(f.hash.hex.as_str()).copied().unwrap_or(0);
            if m > declared {
                let span = spans.get(f.name.as_str()).copied().unwrap_or(Span::dummy());
                let mut diagnostic = Diagnostic::new(
                    ErrorCode::Cost,
                    span,
                    format!(
                        "`{dim}` is declared <= {declared} but every execution costs at \
                         least {m} operations (the cheapest path through the lowered \
                         body, calls substituted with inferred minima; §4.7 unit, \
                         D-01). Raise the bound to at least {m}, or simplify the body"
                    ),
                )
                .with_subcode("COST_UNDERDECLARED");
                diagnostic = diagnostic.with_counterexample(format!(
                    "any arguments: the cheapest execution already performs {m} \
                     weighted operations"
                ));
                diagnostic.goal = Some(format!("`{dim}` of `{}` must be at least {m}", f.name));
                out.push(diagnostic);
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    fn check(src: &str) -> Vec<Diagnostic> {
        let parsed = lattice_parser::parse_program(0, src);
        assert!(
            parsed.diagnostics.is_empty(),
            "fixture must parse cleanly: {:?}",
            parsed.diagnostics
        );
        check_items(&parsed.program.items)
    }

    #[test]
    fn a_constant_bound_on_a_parameter_loop_is_refused() {
        let d = check(
            "pub fn sum(n: u64) -> u64 eff() cost(time <= 1, work <= 1, mem = 0) {\n\
             \x20 let mut i = 0u64;\n\
             \x20 let mut acc = 0u64;\n\
             \x20 while i < n {\n\
             \x20   acc = acc + i;\n\
             \x20   i = i + 1u64;\n\
             \x20 }\n\
             \x20 acc\n\
             }\n",
        );
        // `time` and `work` are both false; `mem` is not a growth claim.
        assert_eq!(d.len(), 2, "time and work, nothing else: {d:?}");
        assert!(
            d.iter().all(|x| x.subcode == Some("COST_UNBOUNDED")),
            "{d:?}"
        );
        assert!(d.iter().any(|x| x.message.contains("`time`")), "{d:?}");
        assert!(d.iter().any(|x| x.message.contains("`work`")), "{d:?}");
    }

    #[test]
    fn a_bound_that_mentions_the_parameter_is_accepted() {
        let d = check(
            "pub fn sum(n: u64) -> u64 eff() cost(time <= n, work <= n, mem = 0) {\n\
             \x20 let mut i = 0u64;\n\
             \x20 let mut acc = 0u64;\n\
             \x20 while i < n {\n\
             \x20   acc = acc + i;\n\
             \x20   i = i + 1u64;\n\
             \x20 }\n\
             \x20 acc\n\
             }\n",
        );
        assert!(d.is_empty(), "{d:?}");
    }

    #[test]
    fn a_constant_loop_is_not_a_parameter_loop() {
        let d = check(
            "pub fn four() -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {\n\
             \x20 let mut i = 0u64;\n\
             \x20 while i < 4u64 { i = i + 1u64; }\n\
             \x20 i\n\
             }\n",
        );
        assert!(d.is_empty(), "{d:?}");
    }

    /// The documented cost of not deciding clauses: any `requires` mentioning
    /// the parameter silences the rule for it, including a clause that bounds
    /// nothing. Pinned so the limit cannot widen unnoticed.
    #[test]
    fn a_contracted_parameter_is_left_to_the_solver() {
        let d = check(
            "pub fn sum(n: u64) -> u64\n\
             \x20 requires n >= 0\n\
             \x20 eff() cost(time <= 1, work <= 1, mem = 0) {\n\
             \x20 let mut i = 0u64;\n\
             \x20 let mut acc = 0u64;\n\
             \x20 while i < n { acc = acc + i; i = i + 1u64; }\n\
             \x20 acc\n\
             }\n",
        );
        assert!(d.is_empty(), "documented in D-109: {d:?}");
    }

    #[test]
    fn a_stream_step_budget_is_exempt() {
        let d = check(
            "trait BotApi eff(net) cost(time <= 300000, work <= 300000, mem <= 65536) {\n\
             \x20 fn send(&self, n: u64) -> bool eff() cost(time <= 10, work <= 10, mem = 0);\n\
             }\n\
             pub stream fn step[Api: BotApi](n: u64) -> bool\n\
             \x20 state(api: own Api)\n\
             \x20 inv true\n\
             \x20 eff() cost(time <= 500000, work <= 500000, mem <= 131072)\n\
             {\n\
             \x20 let mut i = 0u64;\n\
             \x20 while i < n { i = i + 1u64; }\n\
             \x20 api.send(n)\n\
             }\n",
        );
        assert!(d.is_empty(), "a step budget must stay legal: {d:?}");
    }
}
