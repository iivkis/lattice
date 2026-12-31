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
    Block, CostDim, Expr, ExprKind, FnDecl, ImplItem, Item, ItemKind, Param, ParamKind, TraitItem,
    Type, TypeArg, TypeKind,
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
                    // `span` is opt-in (§4.7): the must-declare rule
                    // engages only when the trait itself speaks of span
                    // — on the header (inherited by every method) or on
                    // this method. Either way a concrete declaration is
                    // owed where the triple above is owed one; `auto`
                    // still refuses, trait methods having no body.
                    let engages_span = t
                        .clauses
                        .cost
                        .iter()
                        .chain(sig.clauses.cost.iter())
                        .any(|b| b.dim == CostDim::Span);
                    if engages_span {
                        let declared = sig
                            .clauses
                            .cost
                            .iter()
                            .chain(t.clauses.cost.iter())
                            .any(|b| b.dim == CostDim::Span && !is_auto_bound(&b.expr));
                        if !declared {
                            missing.push("span");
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
            // `span` rides the same trip count (iterations are sequential
            // on the critical path), so a span that ignores the parameter
            // is false for the same reason; `mem` is a peak, not growth.
            if !matches!(bound.dim, CostDim::Time | CostDim::Work | CostDim::Span) {
                continue;
            }
            // `auto` (and an omitted dimension, which is the same thing) asks
            // for a derivation rather than naming a constant: a bound that is
            // underivable is `E4008/COST_UNDERIVABLE` at a contract boundary,
            // not a "does not grow" claim — reading the word itself as a small
            // constant refused `cost(time <= auto)` on exactly the bodies where
            // writing nothing was accepted.
            if is_auto_bound(&bound.expr) {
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
                CostDim::Span => "span",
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

/// One synthesis dimension, by position in every 4-array below.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub(crate) enum SynthDim {
    Time,
    Work,
    Mem,
    /// Critical path (§4.7, COST-AUTO Phase C). Opt-in: unlike the three
    /// always-resolved dimensions, `span` is owed only where written —
    /// `SYNTH_DIMS` (the resolve-or-refuse set) excludes it, and the
    /// span pass in `synthesize` computes cells only for functions that
    /// asked, plus everything they call.
    Span,
}

const SYNTH_DIMS: [SynthDim; 3] = [SynthDim::Time, SynthDim::Work, SynthDim::Mem];

impl SynthDim {
    fn name(self) -> &'static str {
        match self {
            SynthDim::Time => "time",
            SynthDim::Work => "work",
            SynthDim::Mem => "mem",
            SynthDim::Span => "span",
        }
    }
    pub(crate) fn idx(self) -> usize {
        self as usize
    }
    fn from_cost_dim(dim: CostDim) -> Option<SynthDim> {
        match dim {
            CostDim::Time => Some(SynthDim::Time),
            CostDim::Work => Some(SynthDim::Work),
            CostDim::Mem => Some(SynthDim::Mem),
            CostDim::Span => Some(SynthDim::Span),
            CostDim::Model => None,
        }
    }
}

/// A synthesised bound per function, returned alongside the materialisation
/// so the trait comparison (`check.rs`) can judge derived impl bounds
/// exactly like declared ones. `None` is ⊤ (underivable).
pub(crate) struct SynthesizedFn {
    pub(crate) name: String,
    pub(crate) bounds: [Option<PolyBound>; 4],
    /// What the body alone allows, for every dimension — including the ones the
    /// author declared, where `bounds` keeps the declaration. This is what a
    /// declared bound is judged against (`E4007/COST_BELOW_DERIVED`).
    pub(crate) derived: [Option<PolyBound>; 4],
    /// Whether that derivation is the *exact* cost rather than an
    /// over-approximation: a straight-line body (no loop SCC, no conditional
    /// terminator, so no `Iter` and no `max`-by-sum) whose callees are exact
    /// too. Only an exact derivation proves a declared bound false.
    pub(crate) exact: [bool; 4],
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

/// Caps every atom of `p` by its upper bound from the contract (`requires`
/// plus loop invariants), giving a bound that no longer mentions the atom.
///
/// This is what makes the `Iter` rule sound when `Iter` itself was capped: the
/// trip count and the per-trip price may share a parameter, and
/// `(cap of trips) · (price in that parameter)` is not an upper bound of the
/// product — the true product is `trips · price(n)`, and with `trips <= 1000`
/// and `price = 6n` the capped form `1000 · 6n` is below `6n²` at `n = 500`.
/// Capping the price as well gives `1000 · 6000`, which holds.
fn cap_atoms(p: &PolyBound, clauses: &[Expr], positions: &BTreeMap<String, usize>) -> SBound {
    if p.terms.is_empty() {
        return if p.constant >= 0 {
            sb_const(p.constant)
        } else {
            None
        };
    }
    let mut out = PolyBound::constant(p.constant);
    for (mono, coeff) in &p.terms {
        if *coeff < 0 {
            return None;
        }
        let mut term = PolyBound::constant(*coeff);
        for atom in mono {
            let single = PolyBound {
                constant: 0,
                terms: [(vec![atom.clone()], 1)].into_iter().collect(),
            };
            let cap = mu_upper(&single, clauses, positions)?;
            if !cap.terms.is_empty() {
                return None;
            }
            term.mul(&cap)?;
        }
        out.absorb(&term, 1)?;
    }
    if out.constant < 0 || out.terms.values().any(|c| *c < 0) {
        return None;
    }
    Some(out)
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
fn subst(cb: &PolyBound, args: &[Option<PolyBound>]) -> SBound {
    let mut acc = PolyBound::constant(0);
    for (mono, coeff) in &cb.terms {
        let mut term = PolyBound::constant(1);
        for atom in mono {
            let pos = atom
                .strip_prefix('#')
                .and_then(|n| n.parse::<usize>().ok())
                .filter(|p| atom == &format!("#{p}"))?;
            // An argument with no polynomial reading (a container value,
            // say) fails the substitution only when the callee bound
            // actually references its atom; an unreferenced position
            // prices nothing, whatever was passed there.
            let arg = args.get(pos).and_then(|a| a.as_ref())?;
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
/// Names the block parameters that carry a value the walk can resolve.
///
/// Every CFG edge constrains its target region's parameter to the argument it
/// passes, so parameters and arguments fall into equivalence classes. A class
/// that holds exactly one *nameable* value — a value that is not itself a block
/// parameter (a `Ghost` for a function parameter, any instruction result) —
/// names every parameter in it, which is what makes a loop-invariant call
/// argument readable. A class with two nameable values is a parameter the loop
/// assigns differently on different edges, and a class with none is a rotation
/// with no way in: both stay unnamed, the answer this map gave before for every
/// block parameter.
fn block_parameter_aliases(f: &CoreFn) -> BTreeMap<ValueId, ValueId> {
    let is_param: BTreeSet<ValueId> = f
        .regions
        .iter()
        .flat_map(|r| r.params.iter().map(|(v, _)| *v))
        .collect();
    if is_param.is_empty() {
        return BTreeMap::new();
    }

    fn find(parent: &mut BTreeMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
        let mut root = v;
        while let Some(&p) = parent.get(&root) {
            if p == root {
                break;
            }
            root = p;
        }
        while v != root {
            let next = parent[&v];
            parent.insert(v, root);
            v = next;
        }
        root
    }

    let mut parent: BTreeMap<ValueId, ValueId> = BTreeMap::new();
    let mut members: BTreeSet<ValueId> = is_param.iter().copied().collect();
    for r in &f.regions {
        let mut edges: Vec<(&[ValueId], RegionId)> = Vec::new();
        match &r.term {
            Terminator::Jmp { target, args } => edges.push((args, *target)),
            Terminator::Br {
                then_args,
                then_region,
                else_args,
                else_region,
                ..
            } => {
                edges.push((then_args, *then_region));
                edges.push((else_args, *else_region));
            }
            _ => {}
        }
        for (args, target) in edges {
            let Some(t) = f.regions.iter().find(|t| t.id == target) else {
                continue;
            };
            for (k, (p, _)) in t.params.iter().enumerate() {
                let Some(&arg) = args.get(k) else {
                    continue;
                };
                members.insert(arg);
                let (ra, rb) = (find(&mut parent, *p), find(&mut parent, arg));
                if ra != rb {
                    parent.insert(ra, rb);
                }
            }
        }
    }

    // The nameable value of each class, or `None` where the class holds two.
    let mut named: BTreeMap<ValueId, Option<ValueId>> = BTreeMap::new();
    for &m in &members {
        let root = find(&mut parent, m);
        if is_param.contains(&m) {
            named.entry(root).or_insert(None);
            continue;
        }
        let slot = named.entry(root).or_insert(Some(m));
        if let Some(existing) = *slot {
            if existing != m {
                *slot = None;
            }
        }
    }

    let mut out = BTreeMap::new();
    for &m in &members {
        if !is_param.contains(&m) {
            continue;
        }
        let root = find(&mut parent, m);
        if let Some(Some(value)) = named.get(&root) {
            out.insert(m, *value);
        }
    }
    out
}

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

/// Bytes of a closed `Arr[T, n]` value whose element has a scalar size.
///
/// `None` when the length or the element size is not a constant this pass can
/// read — the same honesty the `Alloc` arm applies to an aggregate element.
fn array_bytes(ty: &Type) -> Option<u64> {
    let TypeKind::Path { path, args } = &ty.kind else {
        return None;
    };
    if path.segments.last()?.name != "Arr" {
        return None;
    }
    let elem = match args.first()? {
        TypeArg::Type(t) => t,
        _ => return None,
    };
    let len = match args.get(1)? {
        TypeArg::Const(e) => crate::types::const_int(e)?,
        TypeArg::Type(t) => match &t.kind {
            TypeKind::Path { path, args } if args.is_empty() => {
                path.segments.last()?.name.parse::<i128>().ok()?
            }
            _ => return None,
        },
        _ => return None,
    };
    let each = sizeof_prim(&crate::types::type_key(elem))?;
    Some(each.saturating_mul(u64::try_from(len).ok()?))
}

/// §4.7's `round_up_64`: heap allocations are 64-byte aligned, so a
/// live allocation's size counts rounded up to the alignment.
fn round_up_64(bytes: u64) -> u64 {
    bytes.div_ceil(64) * 64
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
    /// Block parameters that carry a value this map can name: lowering threads
    /// loop-invariant values (a call argument read inside a loop) through block
    /// parameters, so the use inside the loop is a parameter rather than the
    /// value the caller passed. Each entry names the one value the whole
    /// rotation agrees on; a parameter the loop actually assigns stays unnamed.
    block_alias: BTreeMap<ValueId, ValueId>,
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
        let block_alias = block_parameter_aliases(f);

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
        DefMap {
            f,
            def,
            params,
            block_alias,
        }
    }

    fn expr_of(&self, v: ValueId, visiting: &mut BTreeSet<ValueId>) -> SBound {
        if let Some(p) = self.params.get(&v) {
            return Some(p.clone());
        }
        if !visiting.insert(v) {
            return None;
        }
        if let Some(&aliased) = self.block_alias.get(&v) {
            let seen = self.expr_of(aliased, visiting);
            visiting.remove(&v);
            return seen;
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
    table: BTreeMap<String, [Cell; 4]>,
    /// Synthesised `mem` nets by (pre-materialisation) hash — the live
    /// change a callee leaves behind, for caller composition. Absent or
    /// `None` = unknown (callers fall back to the peak).
    mem_net: BTreeMap<String, Option<PolyBound>>,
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

    /// The table cell for one function in one dimension: stream/chor
    /// steps are exempt (⊤), externs take their declaration or nothing,
    /// a written bound is the cell, and an absent one derives from the
    /// body — unless the function sits in a recursive SCC with no
    /// declared bound anywhere in it (`may_derive` false), where §3
    /// makes the whole SCC ⊤. `mem` additionally returns the body's
    /// synthesised net (walked even under a declared peak, whose caller
    /// composition needs it); other dimensions return `None` there.
    fn synth_cell(&self, v: usize, dim: SynthDim, may_derive: bool) -> (Cell, Option<PolyBound>) {
        let f = &self.funcs[v];
        match f.kind {
            FnKind::Stream | FnKind::Chor => (Cell::Top, None),
            FnKind::Extern => (match_declared(ctx_declared(ctx_surf(self, v), dim)), None),
            _ => match ctx_declared(ctx_surf(self, v), dim) {
                Declared::Known(p) => {
                    let net = if dim == SynthDim::Mem {
                        self.body_bound_mem(f).and_then(|pr| pr.net)
                    } else {
                        None
                    };
                    (Cell::Known(p), net)
                }
                Declared::Opaque => (Cell::Top, None),
                Declared::Absent => {
                    if !may_derive {
                        (Cell::Top, None)
                    } else if dim == SynthDim::Mem {
                        match self.body_bound_mem(f) {
                            Some(pr) => (pr.peak.map(Cell::Known).unwrap_or(Cell::Top), pr.net),
                            None => (Cell::Top, None),
                        }
                    } else {
                        match self.body_bound(f, dim) {
                            Some(p) => (Cell::Known(p), None),
                            None => (Cell::Top, None),
                        }
                    }
                }
            },
        }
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
            arg_polys.push(dm.expr_of(a, &mut BTreeSet::new()));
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
            // A deep array copy (D-132) allocates the array's own bytes: `n` is
            // closed in the type, so the size is a constant of the program, and
            // `mem` counts it like any other live allocation.
            Op::CopyArr { .. } => {
                if dim != SynthDim::Mem {
                    sb_const(1)
                } else {
                    let bytes = ins.result_ty.as_ref().and_then(array_bytes);
                    sb_const(round_up_64(bytes?) as i128)
                }
            }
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
    /// extra lane plus the join step itself, and `mem` sums lanes (a loose
    /// peak bound, Phase C).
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
                // The join step itself: the cheapest-path judge weighs the
                // `ParJoin` instruction 1, and a synthesised bound below the
                // cheapest path is unsound. With one lane the spawn axiom
                // contributes 0, so without this step a trivial lane
                // synthesises `work <= 0` under a body that does one op
                // (span charges the same +1 below).
                sb_add(total, sb_const(1024 * (lanes as i128 - 1).max(0) + 1))
            }
            SynthDim::Mem => {
                let mut total = fork;
                for lc in lane_costs {
                    total = sb_add(total, lc);
                }
                total
            }
            // Critical path (§3): fork plus the dearest lane, plus one
            // step for the join itself. The 1024 spawn axiom is a
            // time/work charge — §4.7 states it for those two only — so
            // span does not pay it: the fork is parallelisable work the
            // critical path does not wait beyond the join.
            SynthDim::Span => {
                let mut dearest = sb_const(0);
                for lc in lane_costs {
                    dearest = sb_max(dearest, lc);
                }
                sb_add(sb_add(fork, dearest), sb_const(1))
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

    /// `requires` plus every loop invariant of `f`, with the parameter
    /// positions — the hypotheses `mu_upper` and `cap_atoms` read.
    fn contract_clauses(&self, f: &CoreFn) -> Option<(Vec<Expr>, BTreeMap<String, usize>)> {
        let surf = self.decls.get(f.name.as_str())?;
        let decl = surf.decl;
        let positions = param_positions(&decl.params);
        let loops = loop_ctx(decl, &positions);
        let mut clauses: Vec<Expr> = decl.clauses.requires.clone();
        clauses.extend(loops.invs.iter().cloned());
        Some((clauses, positions))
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
            let mut per_trip = sb_add(body_rel, guard_rel.clone());
            // A capped `Iter` (a constant from the contract) must not multiply a
            // price that still mentions the parameter the cap came from: cap the
            // price too, or give up. An `Iter` read off the measure itself (`n`)
            // is exact and multiplies whatever the body costs.
            let iter_is_capped = matches!(&iter, Some(p) if p.terms.is_empty());
            if iter_is_capped && matches!(&per_trip, Some(p) if !p.terms.is_empty()) {
                per_trip = match (per_trip.as_ref(), self.contract_clauses(f)) {
                    (Some(p), Some((clauses, positions))) => cap_atoms(p, &clauses, &positions),
                    _ => None,
                };
            }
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

// `render_poly` (after this block) renders a synthesised polynomial in
// the function's own parameter names, in the spelling `poly_bound`
// reads back. Negative coefficients never reach it (substitution
// rejects them); a negative constant has no upper-bound spelling and
// refuses the whole materialisation.
// ---------------------------------------------------------------------------
// `mem`: the §4.7 peak algebra (COST-AUTO Phase C).
//
// `live(p)` is the sum of `round_up_64(size)` over the allocations live at
// `p`; a function's `mem` bound is the peak of `live` over its executions.
// Synthesis tracks, per fragment, the pair the algebra composes:
//
//   peak — upper bound on (live − entry live) inside the fragment;
//   net  — signed upper bound on the live change across it (negative
//          only when the fragment frees more than stays live).
//
// Composition is §4.7 verbatim: sequence `peak = max(peak₁, net₁ + peak₂)`
// (with `net` clamped to its non-negative envelope where the sum needs an
// upper bound, and a fragment of unknown net falling back to its peak —
// everything it allocated may still be live); branch and join merge by
// `max` at equal live-in; `par` is conservative (`live_in + Σ` lane
// peak-additionals); a fold repeats its trip pair `Iter` times, so a body
// whose net is zero costs its peak once however often it runs — the
// Phase B crude sum charged `Iter` unconditionally and flooded `mem` to
// ⊤ on loops that allocate nothing.
//
// Sizes: static `Alloc`/`TryAlloc`/`AllocFill` cells are `round_up_64`
// of the layout size (`sizeof_prim` — primitive spellings only, anything
// composed stays ⊤ for `mem`). `Free` subtracts exactly the bytes of the
// allocation that defines its operand when SSA provenance within the
// walked region proves it; an unproven free is ignored (net +0 — sound,
// because net only ever upper-bounds live growth). Calls compose the
// callee's (peak, net) pair, substituting arguments like every other
// dimension; a callee whose net is unknown (extern, opaque declaration)
// contributes its peak as its net.
//
// Container builtins (`__lat_vec_*`, `__lat_str_*`) allocate inside the
// runtime, invisible to Core ops, so they carry a model of their own,
// read off the two executors' shared layout (object 64 B; first block
// 8 elements/bytes; capacity doubles): a push to a container whose
// length and element size this walk can see (created here, `__lat_vec_lane`
// marking `u64` elements) charges the capacity growth of the doubling
// policy; `free` credits the lower bound of the live bytes. A push to a
// container of unknown length is ⊤ in the strict walk. The loop rescue
// below (the fold rule: "uses the invariant's live bound", here read as
// the contract's length estimates plus this loop's `Iter`) prices those
// by total growth: entry length from the contract (0 for a container
// created in this function, a `requires … len(p) <= …` bound for a
// parameter) plus `Iter` times the worst-path pushes per trip, through
// the same capacity policy. Element sizes beyond the `u64` lane marking
// are not visible in lowered Core and stay ⊤ — recorded, not guessed.
// ---------------------------------------------------------------------------

/// One fragment's memory effect, relative to its entry live bytes.
#[derive(Clone, PartialEq)]
struct MemPair {
    /// Upper bound on (live − entry live) inside the fragment; `None` ⊤.
    peak: SBound,
    /// Signed upper bound on the live change across the fragment.
    /// `None` = unknown (composition falls back to `peak`).
    net: Option<PolyBound>,
}

fn mp_zero() -> MemPair {
    MemPair {
        peak: sb_const(0),
        net: Some(PolyBound::constant(0)),
    }
}

fn mp_top() -> MemPair {
    MemPair {
        peak: None,
        net: None,
    }
}

/// The non-negative envelope of a signed poly: negative coefficients and
/// a negative constant read as zero. Pointwise ≥ the original (atoms are
/// non-negative), so it upper-bounds any use the composition makes of a
/// signed net.
fn clamp_pos(p: &PolyBound) -> PolyBound {
    PolyBound {
        constant: p.constant.max(0),
        terms: p
            .terms
            .iter()
            .filter(|(_, c)| **c > 0)
            .map(|(m, c)| (m.clone(), *c))
            .collect(),
    }
}

fn add_signed(a: &PolyBound, b: &PolyBound) -> Option<PolyBound> {
    let mut out = a.clone();
    out.absorb(b, 1)?;
    Some(out)
}

/// `k · x` where a zero factor still yields zero even when the other side
/// is ⊤ — the arithmetic heart of "a zero-net trip does not flood".
fn sb_mul_maybe_zero(k: &SBound, x: &SBound) -> SBound {
    if let Some(p) = x {
        if p.is_zero() {
            return sb_const(0);
        }
    }
    sb_mul(k.clone(), x.clone())
}

fn sb_mul_signed(k: &SBound, n: &Option<PolyBound>) -> Option<PolyBound> {
    let n = n.as_ref()?;
    if n.is_zero() {
        return Some(PolyBound::constant(0));
    }
    let k = k.as_ref()?;
    let mut out = n.clone();
    out.mul(k)?;
    Some(out)
}

impl MemPair {
    /// Upper bound usable where the composition needs a non-negative
    /// live-at-this-point: the clamped net, or the peak when the net is
    /// unknown (everything allocated may still be live).
    fn net_ub(&self) -> SBound {
        match &self.net {
            Some(n) => Some(clamp_pos(n)),
            None => self.peak.clone(),
        }
    }
}

/// Sequence composition (§4.7): `peak = max(peak₁, net₁ + peak₂)`.
fn mp_seq(a: &MemPair, b: &MemPair) -> MemPair {
    let peak = match (&a.peak, &b.peak) {
        (Some(pa), Some(pb)) => match a.net_ub().and_then(|u| add_signed(&u, pb)) {
            Some(cand) => sb_max(Some(pa.clone()), Some(cand)),
            None => None,
        },
        _ => None,
    };
    let net = match (&a.net, &b.net) {
        (Some(x), Some(y)) => add_signed(x, y),
        _ => None,
    };
    MemPair { peak, net }
}

/// Branch/join merge at equal live-in: peak by max, net by max (worst
/// exit live). Two incomparable signed nets fall back to the sum of
/// their envelopes, an upper bound on either.
fn mp_max(a: &MemPair, b: &MemPair) -> MemPair {
    let peak = sb_max(a.peak.clone(), b.peak.clone());
    let net = match (&a.net, &b.net) {
        (Some(x), Some(y)) => {
            if poly_ge(x, y) {
                Some(x.clone())
            } else if poly_ge(y, x) {
                Some(y.clone())
            } else {
                add_signed(&clamp_pos(x), &clamp_pos(y))
            }
        }
        _ => None,
    };
    MemPair { peak, net }
}

/// `f` repeated `trips` times: peak grows only through a positive net,
/// and a zero net (or zero trips) needs no trip bound at all.
fn mp_repeat(f: &MemPair, trips: &SBound) -> MemPair {
    if let Some(k) = trips {
        if k.is_zero() {
            return mp_zero();
        }
    }
    let acc = sb_mul_maybe_zero(trips, &f.net_ub());
    let peak = match &f.peak {
        Some(p) => sb_add(Some(p.clone()), acc),
        None => None,
    };
    MemPair {
        peak,
        net: sb_mul_signed(trips, &f.net),
    }
}

/// One fold: `Iter` trips of (body, guard) plus the final guard —
/// the pair form of §4.7's `Iter·(body_max + guard_max) + guard_max`.
fn mp_loop(body: &MemPair, guard: &MemPair, trips: &SBound) -> MemPair {
    let trip = mp_seq(body, guard);
    let rep = mp_repeat(&trip, trips);
    mp_seq(&rep, guard)
}

/// Signed substitution for callee nets: `subst` without the
/// non-negative-cone requirement (a net may legitimately go negative).
fn subst_signed(cb: &PolyBound, args: &[Option<PolyBound>]) -> Option<PolyBound> {
    let mut acc = PolyBound::constant(0);
    for (mono, coeff) in &cb.terms {
        let mut term = PolyBound::constant(1);
        for atom in mono {
            let pos = atom
                .strip_prefix('#')
                .and_then(|n| n.parse::<usize>().ok())
                .filter(|p| atom == &format!("#{p}"))?;
            let arg = args.get(pos).and_then(|a| a.as_ref())?;
            term.mul(arg)?;
        }
        term.scale(*coeff)?;
        acc.absorb(&term, 1)?;
    }
    acc.absorb(&PolyBound::constant(cb.constant), 1)?;
    Some(acc)
}

/// Container-state tracked by one region walk: lengths and accounted
/// live upper bounds of containers created (or threaded through `Copy`)
/// inside the walk, plus the static-allocation sizes `Free` can prove.
#[derive(Clone, Default)]
struct MemWalk {
    alloc_bytes: BTreeMap<ValueId, u64>,
    cont_ub: BTreeMap<ValueId, PolyBound>,
    cont_len: BTreeMap<ValueId, PolyBound>,
    cont_elem: BTreeMap<ValueId, u64>,
    /// Net-side bytes charged for this container inside this walk
    /// (creation plus every growth fragment). `Free` credits exactly
    /// this, so a container created and freed inside one trip nets to
    /// zero instead of leaving the ub/lb residue for the loop fold to
    /// multiply by `Iter`.
    cont_charged: BTreeMap<ValueId, PolyBound>,
    /// Largest length the container has reached in this walk: the
    /// capacity (hence the accounted ub) never shrinks below the
    /// policy at this length, whatever `clear`/`pop` do to the length.
    cont_floor: BTreeMap<ValueId, PolyBound>,
    /// Lower bound on capacity: a push reallocates (and pays a new
    /// block peak-side) only past it. Grows with the length, survives
    /// `clear`, resets at `shrink`.
    cont_cap_lb: BTreeMap<ValueId, PolyBound>,
}

impl MemWalk {
    fn copy_value(&mut self, src: ValueId, dst: ValueId) {
        if let Some(b) = self.alloc_bytes.get(&src).copied() {
            self.alloc_bytes.insert(dst, b);
        }
        if let Some(p) = self.cont_ub.get(&src).cloned() {
            self.cont_ub.insert(dst, p);
        }
        if let Some(p) = self.cont_len.get(&src).cloned() {
            self.cont_len.insert(dst, p);
        }
        if let Some(e) = self.cont_elem.get(&src).copied() {
            self.cont_elem.insert(dst, e);
        }
        if let Some(p) = self.cont_charged.get(&src).cloned() {
            self.cont_charged.insert(dst, p);
        }
        if let Some(p) = self.cont_floor.get(&src).cloned() {
            self.cont_floor.insert(dst, p);
        }
        if let Some(p) = self.cont_cap_lb.get(&src).cloned() {
            self.cont_cap_lb.insert(dst, p);
        }
    }
}

/// Pushes recorded in one region walk: value → (count, per-push growth
/// in elements/bytes when a single constant covers every push).
type PushCounts = BTreeMap<ValueId, (u64, Option<u64>)>;

fn record_push(map: &mut PushCounts, v: ValueId, delta: Option<u64>) {
    let e = map.entry(v).or_insert((0, delta));
    e.0 += 1;
    if e.1 != delta {
        e.1 = None;
    }
}

fn merge_push_counts(a: &PushCounts, b: &PushCounts, add: bool) -> PushCounts {
    let mut out = a.clone();
    for (v, (cnt, delta)) in b {
        let e = out.entry(*v).or_insert((0, *delta));
        e.0 = if add {
            e.0.saturating_add(*cnt)
        } else {
            (*cnt).max(e.0)
        };
        if e.1 != *delta {
            e.1 = None;
        }
    }
    out
}

/// Coefficient-wise maximum of two bounds: an upper bound on either
/// (monomials are products of non-negative atoms), used where the
/// accounted size must never fall below either of two estimates.
fn poly_max(a: &PolyBound, b: &PolyBound) -> PolyBound {
    let mut out = a.clone();
    for (mono, coeff) in &b.terms {
        let e = out.terms.entry(mono.clone()).or_insert(0);
        if *coeff > *e {
            *e = *coeff;
        }
    }
    if b.constant > out.constant {
        out.constant = b.constant;
    }
    out
}

/// Accounted live upper bound of a container of `len` elements/bytes at
/// element size `elem`: object 64 + block `elem · max(8, 2·len)` (first
/// block 8, doubling growth), with the `round_up_64` slack folded in as
/// `+63` (an upper bound on the rounding of any block size).
fn cont_cap_ub(elem: u64, len: &PolyBound) -> Option<PolyBound> {
    let mut t = len.clone();
    t.scale(2 * elem as i128)?;
    t.absorb(&PolyBound::constant(64 + 8 * elem as i128 + 63), 1)?;
    Some(t)
}

/// The growth fragment of appending `delta` to a tracked container.
/// The accounted ub is the capacity policy at the largest length ever
/// reached (capacity never shrinks on `clear`/`pop`), floored at the
/// previous ub, so the net fragment — the ub change — is never
/// negative and telescopes through the walk into `cont_charged`.
/// Peak pays a new block (the old block is still live while the new
/// one is allocated — both executors reallocate that way) only when
/// the push passes the tracked capacity lower bound; a push within
/// capacity allocates nothing.
fn cont_growth(walk: &mut MemWalk, v: ValueId, delta: &PolyBound) -> Option<MemPair> {
    let elem = walk.cont_elem.get(&v).copied()?;
    let len_b = walk.cont_len.get(&v)?.clone();
    let old_ub = walk.cont_ub.get(&v)?.clone();
    let mut len_a = len_b.clone();
    len_a.absorb(delta, 1)?;
    let floor_old = walk
        .cont_floor
        .get(&v)
        .cloned()
        .unwrap_or_else(|| len_b.clone());
    let floor_new = poly_max(&floor_old, &len_a);
    let policy_ub = cont_cap_ub(elem, &floor_new)?;
    let new_ub = poly_max(&policy_ub, &old_ub);
    let mut frag_net = new_ub.clone();
    frag_net.absorb(&old_ub, -1)?;
    let cap_lb_old = walk
        .cont_cap_lb
        .get(&v)
        .cloned()
        .unwrap_or_else(|| len_b.clone());
    let frag_peak = if poly_ge(&cap_lb_old, &len_a) {
        sb_const(0)
    } else {
        let mut p = new_ub.clone();
        p.absorb(&PolyBound::constant(64), -1)?;
        Some(p)
    };
    let cap_lb_new = poly_max(&cap_lb_old, &len_a);
    let charged = walk
        .cont_charged
        .entry(v)
        .or_insert_with(|| PolyBound::constant(0));
    charged.absorb(&frag_net, 1)?;
    walk.cont_len.insert(v, len_a);
    walk.cont_floor.insert(v, floor_new);
    walk.cont_cap_lb.insert(v, cap_lb_new);
    walk.cont_ub.insert(v, new_ub);
    Some(MemPair {
        peak: frag_peak,
        net: Some(frag_net),
    })
}

/// Forgetting a tracked container: credits exactly the net-side
/// bytes this walk charged for it (`cont_charged` — creation plus
/// growth fragments). A container created and freed in one walk nets
/// to zero; a threaded-in one credits only its in-walk growth, never
/// the entry storage the caller already accounted, so the computed
/// net stays an upper bound on the true one in both shapes. An
/// untracked container credits nothing (its storage was charged, if
/// anywhere, by whoever created it).
fn cont_free(walk: &mut MemWalk, v: ValueId) -> MemPair {
    walk.cont_len.remove(&v);
    walk.cont_elem.remove(&v);
    walk.cont_ub.remove(&v);
    walk.cont_floor.remove(&v);
    walk.cont_cap_lb.remove(&v);
    match walk.cont_charged.remove(&v) {
        Some(mut charged) => match charged.scale(-1) {
            Some(()) => MemPair {
                peak: sb_const(0),
                net: Some(charged),
            },
            None => MemPair {
                peak: sb_const(0),
                net: None,
            },
        },
        None => MemPair {
            peak: sb_const(0),
            net: Some(PolyBound::constant(0)),
        },
    }
}

/// Constant integer value of an operand, when the definition folds to one.
fn const_int_of(dm: &DefMap, v: ValueId) -> Option<u64> {
    let p = dm.expr_of(v, &mut BTreeSet::new())?;
    if !p.terms.is_empty() || p.constant < 0 {
        return None;
    }
    u64::try_from(p.constant).ok()
}

/// Byte length of a string literal behind an operand (through `Copy`).
fn const_str_len(dm: &DefMap, v: ValueId, seen: &mut BTreeSet<ValueId>) -> Option<u64> {
    if !seen.insert(v) {
        return None;
    }
    let &(ri, ii) = dm.def.get(&v)?;
    let ins = &dm.f.regions[ri].instrs[ii];
    match &ins.op {
        Op::Ghost { .. } => ins.lits.iter().find_map(|l| match l {
            LitVal::Str(s) => Some(s.len() as u64),
            _ => None,
        }),
        Op::Copy { .. } => ins
            .operands
            .first()
            .and_then(|&o| const_str_len(dm, o, seen)),
        _ => None,
    }
}

/// The byte length of a string operand when this walk can see it: a
/// tracked container length, a literal, or a constant polynomial.
fn str_len_poly(walk: &MemWalk, dm: &DefMap, v: ValueId) -> Option<PolyBound> {
    if let Some(l) = walk.cont_len.get(&v) {
        return Some(l.clone());
    }
    const_str_len(dm, v, &mut BTreeSet::new()).map(|n| PolyBound::constant(n as i128))
}

/// One region's mem pair plus the growth pushes the walk met (the loop
/// rescue prices untracked pushes by worst-path count, so the walk
/// records them whether or not it could charge them).
struct MemRegion {
    pair: MemPair,
    pushes: PushCounts,
}

/// Builtin names whose mem effect the model above charges exactly (or
/// conservatively zero). Anything else in the container families is
/// ⊤ in the strict walk — and bars the loop rescue, which would price
/// the trip as if only recorded pushes grew containers.
const MEM_BUILTIN_HANDLED: [&str; 26] = [
    "__lat_vec_new",
    "__lat_vec_lane",
    "__lat_vec_push",
    "__lat_vec_insert",
    "__lat_vec_free",
    "__lat_vec_len",
    "__lat_vec_at",
    "__lat_vec_at_last",
    "__lat_vec_set",
    "__lat_vec_kind",
    "__lat_vec_pop",
    "__lat_vec_clear",
    "__lat_vec_shrink",
    "__lat_vec_remove",
    "__lat_str_new",
    "__lat_str_push",
    "__lat_str_push_char",
    "__lat_str_push_bool",
    "__lat_str_free",
    "__lat_str_clear",
    "__lat_str_len",
    "__lat_str_char_count",
    "__lat_str_decode_at",
    "__lat_str_as_str",
    "__lat_str_as_bytes",
    "__lat_str_buf_from_str",
];

impl<'a> SynthCtx<'a> {
    /// The pair a call to `callee` contributes in `mem`: the callee's
    /// peak substituted at the call, and its synthesised net (falling
    /// back to the peak — retained-all — where no net is derivable).
    fn callee_mem_pair(
        &self,
        caller: &CoreFn,
        args: &[ValueId],
        callee: usize,
        dm: &DefMap,
    ) -> MemPair {
        let peak = self.call_bound(caller, args, callee, SynthDim::Mem);
        let net = (|| {
            let hash = self.funcs[callee].hash.hex.as_str();
            let cn = self.mem_net.get(hash).and_then(|o| o.clone())?;
            let mut polys = Vec::with_capacity(args.len());
            for &a in args {
                polys.push(dm.expr_of(a, &mut BTreeSet::new()));
            }
            subst_signed(&cn, &polys).or_else(|| peak.clone())
        })();
        MemPair { peak, net }
    }

    #[allow(clippy::too_many_arguments)] // the walk state and its inputs travel together
    fn call_mem(
        &self,
        f: &CoreFn,
        ins: &lattice_ast::core::CoreInstr,
        args: &[ValueId],
        target: &CallTarget,
        walk: &mut MemWalk,
        dm: &DefMap,
        lenient: bool,
    ) -> MemPair {
        match self.resolve_idx(target) {
            Some(c) => self.callee_mem_pair(f, args, c, dm),
            None => match target {
                CallTarget::Builtin(name) => self.builtin_mem(f, ins, name, walk, dm, lenient),
                _ => mp_top(),
            },
        }
    }

    /// The container runtime's mem model, read off the shared layout of
    /// the two executors (object 64 B, first block 8, doubling growth).
    /// `lenient` is the loop rescue's base walk: growth it cannot price
    /// reads as zero there (the rescue charges the total instead) where
    /// the strict walk is honest ⊤.
    #[allow(clippy::too_many_arguments)]
    fn builtin_mem(
        &self,
        f: &CoreFn,
        ins: &lattice_ast::core::CoreInstr,
        name: &str,
        walk: &mut MemWalk,
        dm: &DefMap,
        lenient: bool,
    ) -> MemPair {
        let _ = f;
        let ops = &ins.operands;
        let grew = |p: Option<MemPair>| match p {
            Some(p) => p,
            None => {
                if lenient {
                    mp_zero()
                } else {
                    mp_top()
                }
            }
        };
        let res = ins.result;
        match name {
            "__lat_vec_new" => {
                if let Some(r) = res {
                    walk.cont_len.insert(r, PolyBound::constant(0));
                    walk.cont_ub.insert(r, PolyBound::constant(64));
                    walk.cont_charged.insert(r, PolyBound::constant(64));
                    walk.cont_floor.insert(r, PolyBound::constant(0));
                    walk.cont_cap_lb.insert(r, PolyBound::constant(0));
                }
                MemPair {
                    peak: sb_const(64),
                    net: Some(PolyBound::constant(64)),
                }
            }
            "__lat_vec_lane" => {
                if ops.len() >= 2 {
                    if let Some(k) = const_int_of(dm, ops[1]) {
                        walk.cont_elem.insert(ops[0], k);
                    }
                }
                mp_zero()
            }
            "__lat_vec_push" | "__lat_vec_insert" => {
                let d = PolyBound::constant(1);
                match ops.first().and_then(|&v| cont_growth(walk, v, &d)) {
                    Some(p) => p,
                    None => grew(None),
                }
            }
            "__lat_vec_free" | "__lat_str_free" => match ops.first() {
                Some(&v) => cont_free(walk, v),
                None => mp_zero(),
            },
            "__lat_str_new" => {
                let ub = cont_cap_ub(1, &PolyBound::constant(0))
                    .unwrap_or_else(|| PolyBound::constant(135));
                if let Some(r) = res {
                    walk.cont_len.insert(r, PolyBound::constant(0));
                    walk.cont_ub.insert(r, ub.clone());
                    walk.cont_elem.insert(r, 1);
                    walk.cont_charged.insert(r, ub.clone());
                    walk.cont_floor.insert(r, PolyBound::constant(0));
                    walk.cont_cap_lb.insert(r, PolyBound::constant(8));
                }
                MemPair {
                    peak: Some(ub.clone()),
                    net: Some(ub),
                }
            }
            "__lat_str_from_str" => {
                let len = ops.get(1).and_then(|&a| str_len_poly(walk, dm, a));
                match len.and_then(|l| {
                    let mut ub = l.clone();
                    ub.absorb(&PolyBound::constant(135), 1)?;
                    if let Some(r) = res {
                        walk.cont_len.insert(r, l.clone());
                        walk.cont_ub.insert(r, ub.clone());
                        walk.cont_elem.insert(r, 1);
                        walk.cont_charged.insert(r, ub.clone());
                        walk.cont_floor.insert(r, l.clone());
                        walk.cont_cap_lb.insert(r, l.clone());
                    }
                    Some(MemPair {
                        peak: Some(ub.clone()),
                        net: Some(ub),
                    })
                }) {
                    Some(p) => p,
                    None => grew(None),
                }
            }
            "__lat_str_push" => {
                let delta = ops.get(1).and_then(|&a| str_len_poly(walk, dm, a));
                match delta.and_then(|d| ops.first().and_then(|&v| cont_growth(walk, v, &d))) {
                    Some(p) => p,
                    None => grew(None),
                }
            }
            "__lat_str_push_char" => {
                let d = PolyBound::constant(4);
                match ops.first().and_then(|&v| cont_growth(walk, v, &d)) {
                    Some(p) => p,
                    None => grew(None),
                }
            }
            "__lat_str_push_bool" => {
                let d = PolyBound::constant(5);
                match ops.first().and_then(|&v| cont_growth(walk, v, &d)) {
                    Some(p) => p,
                    None => grew(None),
                }
            }
            "__lat_str_clear" => {
                if let Some(&v) = ops.first() {
                    walk.cont_len.insert(v, PolyBound::constant(0));
                }
                mp_zero()
            }
            "__lat_vec_shrink" => {
                // Capacity becomes the length: the floor and the
                // capacity lower bound reset to it, and the accounted
                // ub drops to the policy there. The net fragment stays
                // zero — the dividend is kept inside `cont_charged`,
                // so a later free still telescopes exactly.
                if let Some(&v) = ops.first() {
                    if let (Some(elem), Some(len)) = (
                        walk.cont_elem.get(&v).copied(),
                        walk.cont_len.get(&v).cloned(),
                    ) {
                        if let Some(ub) = cont_cap_ub(elem, &len) {
                            walk.cont_floor.insert(v, len.clone());
                            walk.cont_cap_lb.insert(v, len);
                            walk.cont_ub.insert(v, ub);
                        }
                    }
                }
                mp_zero()
            }
            "__lat_str_push_buf" => {
                // Formatter growth (StringBuf/ByteBuf display): appends
                // the source buffer's stored length. Priced when the
                // source is tracked in this walk, honestly ⊤
                // otherwise — never the zero the old arm charged.
                let delta = ops.get(1).and_then(|&s| walk.cont_len.get(&s).cloned());
                match delta.and_then(|d| ops.first().and_then(|&v| cont_growth(walk, v, &d))) {
                    Some(p) => p,
                    None => grew(None),
                }
            }
            "__lat_vec_len"
            | "__lat_vec_at"
            | "__lat_vec_at_last"
            | "__lat_vec_set"
            | "__lat_vec_kind"
            | "__lat_vec_pop"
            | "__lat_vec_clear"
            | "__lat_vec_remove"
            | "__lat_str_len"
            | "__lat_str_char_count"
            | "__lat_str_decode_at"
            | "__lat_str_as_str"
            | "__lat_str_as_bytes"
            | "__lat_str_buf_from_str" => mp_zero(),
            _ if name.starts_with("__lat_vec_") || name.starts_with("__lat_str_") => grew(None),
            _ => mp_zero(),
        }
    }

    /// One instruction's mem fragment within a region walk.
    fn instr_mem(
        &self,
        f: &CoreFn,
        ins: &lattice_ast::core::CoreInstr,
        walk: &mut MemWalk,
        dm: &DefMap,
        lenient: bool,
    ) -> MemPair {
        match &ins.op {
            Op::Ghost { .. } | Op::CapCheck { .. } | Op::Assert { .. } => mp_zero(),
            Op::Copy { .. } => {
                if let (Some(res), Some(&src)) = (ins.result, ins.operands.first()) {
                    walk.copy_value(src, res);
                }
                mp_zero()
            }
            Op::Alloc { ty, count } | Op::TryAlloc { ty, count } | Op::AllocFill { ty, count } => {
                match sizeof_prim(ty) {
                    Some(each) => {
                        let bytes = round_up_64(each * *count as u64);
                        if let Some(res) = ins.result {
                            walk.alloc_bytes.insert(res, bytes);
                        }
                        let p = PolyBound::constant(bytes as i128);
                        MemPair {
                            peak: Some(p.clone()),
                            net: Some(p),
                        }
                    }
                    None => mp_top(),
                }
            }
            Op::Free => {
                let bytes = ins
                    .operands
                    .first()
                    .and_then(|v| walk.alloc_bytes.get(v).copied());
                match bytes {
                    Some(b) => MemPair {
                        peak: sb_const(0),
                        net: Some(PolyBound::constant(-(b as i128))),
                    },
                    None => mp_zero(),
                }
            }
            Op::Call { target, nargs } => {
                let n = (*nargs as usize).min(ins.operands.len());
                self.call_mem(f, ins, &ins.operands[..n], target, walk, dm, lenient)
            }
            Op::Grad { target } => self.call_mem(f, ins, &ins.operands, target, walk, dm, lenient),
            Op::FfiCall { symbol, nargs, .. } => {
                let n = (*nargs as usize).min(ins.operands.len());
                match self.resolve_name(symbol) {
                    Some(c) => self.callee_mem_pair(f, &ins.operands[..n], c, dm),
                    None => mp_top(),
                }
            }
            Op::CopySlice => mp_top(),
            _ => mp_zero(),
        }
    }

    /// One region's mem pair. A `par` region splits into lane slices
    /// exactly as `region_cost` does; the fragment is the §4.7
    /// conservative `live_in + Σ` lane peak-additionals, with nets
    /// summing likewise. Lane walks start from the pre-fork state —
    /// a value a lane creates is untracked after the join (its pushes
    /// there are ⊤ strict, rescued only by a loop), never guessed.
    fn region_cost_mem(
        &self,
        f: &CoreFn,
        region: &lattice_ast::core::CoreRegion,
        lenient: bool,
    ) -> MemRegion {
        let surf = self.decls.get(f.name.as_str()).map(|s| s.decl);
        let dm = DefMap::new(f, surf);
        let joins: Vec<usize> = region
            .instrs
            .iter()
            .enumerate()
            .filter_map(|(i, ins)| matches!(ins.op, Op::ParJoin { .. }).then_some(i))
            .collect();
        let fold = |ctx: &SynthCtx<'_>,
                    f: &CoreFn,
                    walk: &mut MemWalk,
                    dm: &DefMap,
                    instrs: &[&lattice_ast::core::CoreInstr]|
         -> (MemPair, PushCounts) {
            let mut acc = mp_zero();
            let mut pushes = PushCounts::new();
            for ins in instrs {
                acc = mp_seq(&acc, &ctx.instr_mem(f, ins, walk, dm, lenient));
                record_region_push(&mut pushes, ins, walk, dm);
            }
            (acc, pushes)
        };
        if joins.is_empty() {
            let mut walk = MemWalk::default();
            let refs: Vec<&lattice_ast::core::CoreInstr> = region.instrs.iter().collect();
            let (pair, pushes) = fold(self, f, &mut walk, &dm, &refs);
            return MemRegion { pair, pushes };
        }
        if joins.len() > 1 {
            return MemRegion {
                pair: mp_top(),
                pushes: PushCounts::new(),
            };
        }
        let jidx = joins[0];
        let join = &region.instrs[jidx];
        if join.operands.is_empty() {
            return MemRegion {
                pair: mp_top(),
                pushes: PushCounts::new(),
            };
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
        let mut lane_counts: Vec<BTreeSet<usize>> = vec![BTreeSet::new(); region.instrs.len()];
        for (li, slice) in slices.iter().enumerate() {
            for &ii in slice {
                lane_counts[ii].insert(li);
            }
        }
        let exclusive = |ii: usize| lane_counts[ii].len() == 1;
        let mut walk_pre = MemWalk::default();
        let pre_refs: Vec<&lattice_ast::core::CoreInstr> = region
            .instrs
            .iter()
            .enumerate()
            .filter(|(ii, _)| *ii < jidx && !exclusive(*ii))
            .map(|(_, ins)| ins)
            .collect();
        let (pre_pair, mut pushes) = fold(self, f, &mut walk_pre, &dm, &pre_refs);
        let mut par_peak = sb_const(0);
        let mut par_net: Option<PolyBound> = Some(PolyBound::constant(0));
        for slice in &slices {
            let mut walk = walk_pre.clone();
            let refs: Vec<&lattice_ast::core::CoreInstr> = slice
                .iter()
                .filter(|&&ii| exclusive(ii))
                .map(|&ii| &region.instrs[ii])
                .collect();
            let (lane_pair, lane_pushes) = fold(self, f, &mut walk, &dm, &refs);
            pushes = merge_push_counts(&pushes, &lane_pushes, true);
            par_peak = sb_add(par_peak, lane_pair.peak);
            par_net = match (par_net, &lane_pair.net) {
                (Some(a), Some(b)) => add_signed(&a, b),
                _ => None,
            };
        }
        let par_pair = MemPair {
            peak: par_peak,
            net: par_net,
        };
        let mut walk_post = walk_pre.clone();
        let post_refs: Vec<&lattice_ast::core::CoreInstr> = region
            .instrs
            .iter()
            .enumerate()
            .filter(|(ii, _)| *ii > jidx && !exclusive(*ii))
            .map(|(_, ins)| ins)
            .collect();
        let (post_pair, post_pushes) = fold(self, f, &mut walk_post, &dm, &post_refs);
        pushes = merge_push_counts(&pushes, &post_pushes, true);
        MemRegion {
            pair: mp_seq(&mp_seq(&pre_pair, &par_pair), &post_pair),
            pushes,
        }
    }

    /// Relative body/guard pairs of one loop SCC: the longest path
    /// inside the component, back-edges excluded as priced trips (the
    /// pair form of `body_bound`'s relative-cost computation, seeded
    /// from zero so no cone subtraction is needed).
    fn scc_mem_rels(
        &self,
        f: &CoreFn,
        graph: &RegionGraph,
        comp: &[usize],
        doms: &[BTreeSet<usize>],
        pairs: &[MemPair],
    ) -> (MemPair, MemPair) {
        let entry_idx = graph.index.get(&f.entry).copied().unwrap_or(usize::MAX);
        let is_back = |u: usize, v: usize| -> bool {
            v == u || (u < doms.len() && doms[u].contains(&v) && v != u)
        };
        let mut val_at: BTreeMap<usize, MemPair> = BTreeMap::new();
        for &v in comp {
            if v == entry_idx || graph.preds[v].iter().any(|&p| !comp.contains(&p)) {
                val_at.insert(v, mp_zero());
            }
        }
        for _ in 0..comp.len() {
            let mut changed = false;
            for &u in comp {
                let Some(vu) = val_at.get(&u).cloned() else {
                    continue;
                };
                let cand = mp_seq(&vu, &pairs[u]);
                for &w in &graph.succs[u] {
                    if !comp.contains(&w) || is_back(u, w) {
                        continue;
                    }
                    let merged = match val_at.get(&w) {
                        Some(old) => mp_max(old, &cand),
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
        let mut body_rel = mp_zero();
        let mut guard_rel = mp_zero();
        for &u in comp {
            let Some(vu) = val_at.get(&u) else {
                continue;
            };
            let rel = mp_seq(vu, &pairs[u]);
            let back = graph.succs[u]
                .iter()
                .any(|&w| comp.contains(&w) && is_back(u, w));
            let exits = graph.succs[u].iter().any(|&w| !comp.contains(&w));
            if back {
                body_rel = mp_max(&body_rel, &rel);
            }
            if back || exits {
                guard_rel = mp_max(&guard_rel, &rel);
            }
        }
        (body_rel, guard_rel)
    }

    /// Worst-path growth-push counts over one trip of a loop SCC, from
    /// the strict walks' records, with the same back-edge discipline
    /// as `scc_mem_rels`.
    fn trip_push_counts(
        &self,
        f: &CoreFn,
        graph: &RegionGraph,
        comp: &[usize],
        doms: &[BTreeSet<usize>],
        regcosts: &[MemRegion],
    ) -> PushCounts {
        let entry_idx = graph.index.get(&f.entry).copied().unwrap_or(usize::MAX);
        let is_back = |u: usize, v: usize| -> bool {
            v == u || (u < doms.len() && doms[u].contains(&v) && v != u)
        };
        let mut prefix: BTreeMap<usize, PushCounts> = BTreeMap::new();
        for &v in comp {
            if v == entry_idx || graph.preds[v].iter().any(|&p| !comp.contains(&p)) {
                prefix.insert(v, PushCounts::new());
            }
        }
        for _ in 0..comp.len() {
            let mut changed = false;
            for &u in comp {
                let Some(pre) = prefix.get(&u).cloned() else {
                    continue;
                };
                let cand = merge_push_counts(&pre, &regcosts[u].pushes, true);
                for &w in &graph.succs[u] {
                    if !comp.contains(&w) || is_back(u, w) {
                        continue;
                    }
                    let merged = match prefix.get(&w) {
                        Some(old) => merge_push_counts(old, &cand, false),
                        None => cand.clone(),
                    };
                    if prefix.get(&w) != Some(&merged) {
                        prefix.insert(w, merged);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut trip = PushCounts::new();
        for &u in comp {
            let Some(pre) = prefix.get(&u) else {
                continue;
            };
            let cand = merge_push_counts(pre, &regcosts[u].pushes, true);
            let back = graph.succs[u]
                .iter()
                .any(|&w| comp.contains(&w) && is_back(u, w));
            let exits = graph.succs[u].iter().any(|&w| !comp.contains(&w));
            if back || exits {
                trip = merge_push_counts(&trip, &cand, false);
            }
        }
        trip
    }

    /// The fold rule of §4.7 for this loop: the invariant's live bound,
    /// read here as the contract's entry-length estimate plus `Iter`
    /// trips of recorded growth (the invariant already priced `Iter`
    /// itself in `iter_for`). Returns the additional live bytes the
    /// trip can accumulate in containers, over and above what the
    /// lenient base walk charged. `None` where any pushed container's
    /// entry facts or element size cannot be read — the strict ⊤ then
    /// stands, honestly.
    fn mem_loop_growth(
        &self,
        f: &CoreFn,
        graph: &RegionGraph,
        comp: &[usize],
        doms: &[BTreeSet<usize>],
        regcosts: &[MemRegion],
        iter: &SBound,
    ) -> Option<PolyBound> {
        // The rescue prices the trip as if only recorded pushes grew
        // containers: refuse it where the trip calls a container
        // builtin the model does not charge (`__lat_str_from_str` of
        // unknown length among them), or another allocating op the
        // strict walk ⊤s for reasons outside its reach.
        for &u in comp {
            for ins in &f.regions[u].instrs {
                let Op::Call {
                    target: CallTarget::Builtin(name),
                    ..
                } = &ins.op
                else {
                    continue;
                };
                if (name.starts_with("__lat_vec_") || name.starts_with("__lat_str_"))
                    && !MEM_BUILTIN_HANDLED.contains(&name.as_str())
                {
                    return None;
                }
            }
        }
        let counts = self.trip_push_counts(f, graph, comp, doms, regcosts);
        let mut total = PolyBound::constant(0);
        for (value, (cnt, delta)) in counts {
            if cnt == 0 {
                continue;
            }
            let delta = delta?;
            let (elem, len_entry) = self.cont_entry_facts(f, graph, comp, value)?;
            let iter = iter.as_ref()?;
            let mut ltot = len_entry;
            let mut term = iter.clone();
            term.scale((cnt as i128).checked_mul(delta as i128)?)?;
            ltot.absorb(&term, 1)?;
            // Block only: the object already lives in the entry live
            // set the relative pair is measured from.
            let mut g = ltot;
            g.scale(2 * elem as i128)?;
            g.absorb(&PolyBound::constant(8 * elem as i128 + 63), 1)?;
            total.absorb(&g, 1)?;
        }
        Some(total)
    }

    /// Entry facts of a pushed container: element size and an upper
    /// bound on its length at loop entry. The pushed SSA value is
    /// threaded back along predecessor edges outside the loop SCC to
    /// its definition: a `__lat_vec_new`/`__lat_str_new` call (length
    /// 0, element size from the `__lat_vec_lane` marking that follows
    /// it — `u64` lanes only, the rest is not visible in Core), or an
    /// entry parameter (length from a `requires` `len(p) <= …` bound).
    fn cont_entry_facts(
        &self,
        f: &CoreFn,
        graph: &RegionGraph,
        comp: &[usize],
        value: ValueId,
    ) -> Option<(u64, PolyBound)> {
        let region_idx = f
            .regions
            .iter()
            .position(|r| r.params.iter().any(|&(v, _)| v == value))
            .or_else(|| {
                f.regions
                    .iter()
                    .position(|r| r.instrs.iter().any(|ins| ins.result == Some(value)))
            })?;
        let entry_idx = graph.index.get(&f.entry).copied()?;
        let mut seen = BTreeSet::new();
        let origin = chase_origin(f, graph, entry_idx, region_idx, value, &mut seen).ok()?;
        match origin {
            Origin::Param(name, entry_value) => {
                // Element size: a lane marking on the entry parameter
                // (rare — it is written at constructors), else the
                // pushing family's own testimony: string pushes mean
                // element = byte. A vector parameter's element size is
                // simply not in the lowered Core, and rescue stops here.
                let elem = self
                    .lane_elem_in(f, entry_idx, entry_value)
                    .or_else(|| self.param_str_elem(f, comp, value))
                    .unwrap_or(0);
                if elem == 0 {
                    return None;
                }
                let decl = self.decls.get(f.name.as_str())?.decl;
                let len = len_bound_of_param(decl, &name)?;
                Some((elem, len))
            }
            Origin::Def(def_region, def_value, is_str_new) => {
                let elem = if is_str_new {
                    1
                } else {
                    self.lane_elem_in(f, def_region, def_value)?
                };
                Some((elem, PolyBound::constant(0)))
            }
        }
    }

    /// Element size marked by a `__lat_vec_lane(value, K)` call in one
    /// region (the front end writes it once, at `Vec::new`).
    fn lane_elem_in(&self, f: &CoreFn, region_idx: usize, value: ValueId) -> Option<u64> {
        let region = &f.regions[region_idx];
        let dm = DefMap::new(f, self.decls.get(f.name.as_str()).map(|s| s.decl));
        for ins in &region.instrs {
            let Op::Call {
                target: CallTarget::Builtin(name),
                ..
            } = &ins.op
            else {
                continue;
            };
            if name == "__lat_vec_lane" && ins.operands.first() == Some(&value) {
                if let Some(&k) = ins.operands.get(1) {
                    return const_int_of(&dm, k);
                }
            }
        }
        None
    }

    /// Whether the pushes recorded for `value` in this component are
    /// string pushes (element = byte). Only consulted for entry
    /// parameters, whose container kind Core does not name.
    fn param_str_elem(&self, f: &CoreFn, comp: &[usize], value: ValueId) -> Option<u64> {
        for &u in comp {
            for ins in &f.regions[u].instrs {
                let Op::Call {
                    target: CallTarget::Builtin(name),
                    ..
                } = &ins.op
                else {
                    continue;
                };
                if ins.operands.first() == Some(&value)
                    && (name.starts_with("__lat_str_push") || name == "__lat_str_free")
                {
                    return Some(1);
                }
            }
        }
        None
    }

    /// Worst-path `mem` bound of one body: the `body_bound` DP with
    /// pairs, loop SCCs priced by `mp_loop` (with the rescue where the
    /// strict trip is ⊤ through container growth alone).
    fn body_bound_mem(&self, f: &CoreFn) -> Option<MemPair> {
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
        let doms = dominators(&graph, entry, &reach);
        let rcost: Vec<MemRegion> = f
            .regions
            .iter()
            .map(|r| self.region_cost_mem(f, r, false))
            .collect();
        let mut rcost_lenient: Option<Vec<MemRegion>> = None;
        let mut dp_in: BTreeMap<usize, MemPair> = BTreeMap::new();
        dp_in.insert(entry_scc, mp_zero());
        let mut answer: Option<MemPair> = None;
        for &si in &order {
            let comp = &sccs[si];
            let Some(entry_cost) = dp_in.get(&si).cloned() else {
                continue;
            };
            let cyclic = comp.len() > 1 || comp.iter().any(|&v| graph.succs[v].contains(&v));
            if !cyclic {
                let v = comp[0];
                let exit_val = mp_seq(&entry_cost, &rcost[v].pair);
                let region = &f.regions[v];
                if matches!(
                    region.term,
                    Terminator::Ret(..) | Terminator::Stop(..) | Terminator::Yield(..)
                ) {
                    answer = Some(match answer {
                        Some(old) => mp_max(&old, &exit_val),
                        None => exit_val.clone(),
                    });
                }
                for &w in &graph.succs[v] {
                    let ws = scc_of[w];
                    if ws == si {
                        continue;
                    }
                    let merged = match dp_in.get(&ws) {
                        Some(old) => mp_max(old, &exit_val),
                        None => exit_val.clone(),
                    };
                    dp_in.insert(ws, merged);
                }
                continue;
            }
            let pairs: Vec<MemPair> = rcost.iter().map(|r| r.pair.clone()).collect();
            let (body_rel, guard_rel) = self.scc_mem_rels(f, &graph, comp, &doms, &pairs);
            let iter = self.iter_for(f, comp);
            let mut loop_rel = mp_loop(&body_rel, &guard_rel, &iter);
            if loop_rel.peak.is_none() || loop_rel.net.is_none() {
                if rcost_lenient.is_none() {
                    rcost_lenient = Some(
                        f.regions
                            .iter()
                            .map(|r| self.region_cost_mem(f, r, true))
                            .collect(),
                    );
                }
                let lenient_pairs: Vec<MemPair> = rcost_lenient
                    .as_ref()
                    .expect("just filled")
                    .iter()
                    .map(|r| r.pair.clone())
                    .collect();
                let (lb, lg) = self.scc_mem_rels(f, &graph, comp, &doms, &lenient_pairs);
                let base_rel = mp_loop(&lb, &lg, &iter);
                if let Some(g) = self.mem_loop_growth(f, &graph, comp, &doms, &rcost, &iter) {
                    let peak = match &base_rel.peak {
                        Some(p) => sb_add(Some(p.clone()), Some(g.clone())),
                        None => None,
                    };
                    let net = match &base_rel.net {
                        Some(n) => add_signed(n, &g),
                        None => None,
                    };
                    loop_rel = MemPair { peak, net };
                }
            }
            let scc_val = mp_seq(&entry_cost, &loop_rel);
            if comp.iter().any(|&u| {
                matches!(
                    f.regions[u].term,
                    Terminator::Ret(..) | Terminator::Stop(..) | Terminator::Yield(..)
                )
            }) {
                answer = Some(match answer {
                    Some(old) => mp_max(&old, &scc_val),
                    None => scc_val.clone(),
                });
            }
            for &u in comp {
                for &w in &graph.succs[u] {
                    let ws = scc_of[w];
                    if ws == si {
                        continue;
                    }
                    let merged = match dp_in.get(&ws) {
                        Some(old) => mp_max(old, &scc_val),
                        None => scc_val.clone(),
                    };
                    dp_in.insert(ws, merged);
                }
            }
        }
        answer
    }
}

/// Where a loop-carried container value was defined: a fresh-object
/// construction in some region, or an entry parameter by name.
#[derive(Clone, PartialEq, Debug)]
enum Origin {
    Param(String, ValueId),
    Def(usize, ValueId, bool),
}

/// The argument a terminator passes to parameter `pos` of its target.
fn edge_arg(term: &Terminator, target: lattice_ast::core::RegionId, pos: usize) -> Option<ValueId> {
    match term {
        Terminator::Jmp { target: t, args } if *t == target => args.get(pos).copied(),
        Terminator::Br {
            cond: _,
            then_args,
            then_region,
            else_args,
            else_region,
        } => {
            if *then_region == target {
                then_args.get(pos).copied()
            } else if *else_region == target {
                else_args.get(pos).copied()
            } else {
                None
            }
        }
        Terminator::Suspend(t, args) if *t == target => args.get(pos).copied(),
        Terminator::Yield(_, t, args) if *t == target => args.get(pos).copied(),
        _ => None,
    }
}

/// Why a threading chase failed: `Cycle` (the value only feeds itself
/// through the loop — every entry path was cut by the seen-set) is
/// tolerable where another predecessor resolves; `Other` (an incoming
/// edge whose value is not priceable) poisons the whole chase.
enum ChaseFail {
    Cycle,
    Other,
}

/// Thread a value back along predecessor edges to its definition —
/// through loop headers and back-edges alike, with cycles cut by the
/// seen-set. All resolving predecessors must agree on the origin; the
/// value at loop entry is what the entry facts price, and a fresh
/// definition inside the loop prices as length 0 at entry (sound: the
/// rescue bound only grows from there).
fn chase_origin(
    f: &CoreFn,
    graph: &RegionGraph,
    entry_idx: usize,
    region_idx: usize,
    value: ValueId,
    seen: &mut BTreeSet<(usize, ValueId)>,
) -> Result<Origin, ChaseFail> {
    if !seen.insert((region_idx, value)) {
        return Err(ChaseFail::Cycle);
    }
    let reg = &f.regions[region_idx];
    if let Some(pos) = reg.params.iter().position(|&(v, _)| v == value) {
        if region_idx == entry_idx {
            return f
                .params
                .get(pos)
                .map(|p| Origin::Param(p.name.clone(), value))
                .ok_or(ChaseFail::Other);
        }
        let mut found: Option<Origin> = None;
        let mut other_failed = false;
        for &p in &graph.preds[region_idx] {
            let Some(arg) = edge_arg(&f.regions[p].term, reg.id, pos) else {
                other_failed = true;
                continue;
            };
            match chase_origin(f, graph, entry_idx, p, arg, seen) {
                Ok(origin) => match &found {
                    None => found = Some(origin),
                    Some(prev) => {
                        if *prev != origin {
                            return Err(ChaseFail::Other);
                        }
                    }
                },
                Err(ChaseFail::Cycle) => {}
                Err(ChaseFail::Other) => other_failed = true,
            }
        }
        if other_failed {
            return Err(ChaseFail::Other);
        }
        return found.ok_or(ChaseFail::Cycle);
    }
    // Defined by an instruction in this region: a container constructor
    // is an origin; anything else is not priceable here.
    let ins = reg
        .instrs
        .iter()
        .find(|ins| ins.result == Some(value))
        .ok_or(ChaseFail::Other)?;
    // Function parameters materialise as `Ghost("param <name>")`
    // instructions in the entry region — the origin of every
    // container that arrives by parameter.
    if region_idx == entry_idx {
        if let Op::Ghost { note } = &ins.op {
            if let Some(name) = note.strip_prefix("param ") {
                return Ok(Origin::Param(name.trim().to_string(), value));
            }
        }
    }
    let Op::Call {
        target: CallTarget::Builtin(name),
        ..
    } = &ins.op
    else {
        return Err(ChaseFail::Other);
    };
    match name.as_str() {
        "__lat_vec_new" => Ok(Origin::Def(region_idx, value, false)),
        "__lat_str_new" => Ok(Origin::Def(region_idx, value, true)),
        _ => Err(ChaseFail::Other),
    }
}

/// Is this expression the bare path `name`?
fn is_path_of(e: &Expr, name: &str) -> bool {
    matches!(&e.kind, ExprKind::Path { path, .. }
        if path.segments.len() == 1 && path.segments[0].name == name)
}

/// Is this expression `len(name)` or `name.len()`?
fn is_len_of(e: &Expr, name: &str) -> bool {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            args.len() == 1
                && is_path_of(&args[0], name)
                && matches!(&callee.kind, ExprKind::Path { path, .. }
                    if path.segments.len() == 1 && path.segments[0].name == "len")
        }
        ExprKind::MethodCall {
            recv,
            name: m,
            call_args,
            ..
        } => m.name == "len" && call_args.is_empty() && is_path_of(recv, name),
        _ => false,
    }
}

/// A `requires` bound on a parameter's length: `len(p) <= E`,
/// `p.len() <= E` (either orientation, `<` included). The first
/// readable conjunct wins — every conjunct holds, so any one bounds.
fn len_bound_of_param(decl: &FnDecl, name: &str) -> Option<PolyBound> {
    let positions = param_positions(&decl.params);
    let mut parts: Vec<&Expr> = Vec::new();
    for clause in &decl.clauses.requires {
        conjuncts(clause, &mut parts);
    }
    for part in parts {
        let ExprKind::Binary { op, lhs, rhs } = &part.kind else {
            continue;
        };
        use lattice_ast::surface::BinOp;
        let bound = match op {
            BinOp::Le | BinOp::Lt | BinOp::Eq => {
                if is_len_of(lhs, name) {
                    poly_bound(rhs, &positions)
                } else {
                    None
                }
            }
            BinOp::Ge | BinOp::Gt => {
                if is_len_of(rhs, name) {
                    poly_bound(lhs, &positions)
                } else {
                    None
                }
            }
            _ => None,
        };
        if let Some(b) = bound {
            if b.constant >= 0 && b.terms.values().all(|c| *c >= 0) {
                return Some(b);
            }
        }
    }
    None
}

/// Record a growth push of one instruction, if it is one of the
/// recorded family (the rest of the container surface does not grow).
fn record_region_push(
    pushes: &mut PushCounts,
    ins: &lattice_ast::core::CoreInstr,
    walk: &MemWalk,
    dm: &DefMap,
) {
    let Op::Call {
        target: CallTarget::Builtin(name),
        ..
    } = &ins.op
    else {
        return;
    };
    let Some(&v) = ins.operands.first() else {
        return;
    };
    let delta = match name.as_str() {
        "__lat_vec_push" | "__lat_vec_insert" => Some(1u64),
        "__lat_str_push_char" => Some(4),
        "__lat_str_push_bool" => Some(5),
        "__lat_str_push" => ins
            .operands
            .get(1)
            .and_then(|&a| str_len_poly(walk, dm, a))
            .and_then(|p| {
                if p.terms.is_empty() && p.constant >= 0 {
                    Some(p.constant as u64)
                } else {
                    None
                }
            }),
        _ => return,
    };
    record_push(pushes, v, delta);
}

pub(crate) fn render_poly(p: &PolyBound, names: &[String]) -> Option<String> {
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

    let mut table: BTreeMap<String, [Cell; 4]> = BTreeMap::new();
    for f in funcs.iter() {
        table.insert(
            f.hash.hex.clone(),
            [Cell::Todo, Cell::Todo, Cell::Todo, Cell::Todo],
        );
    }
    let old_hashes: Vec<String> = funcs.iter().map(|f| f.hash.hex.clone()).collect();

    let mut ctx = SynthCtx {
        funcs,
        decls,
        by_hash,
        by_name,
        by_tail,
        table,
        mem_net: BTreeMap::new(),
        scc_now: BTreeSet::new(),
    };

    // `span` is opt-in (§4.7 grammar): its cells are owed only to a
    // function that wrote a span clause, plus everything such a function
    // calls (a caller resolving span substitutes callee cells), so the
    // wanted set closes under the call edges before the pass runs. With
    // no span written anywhere the pass is skipped entirely and no
    // program's hash changes for the dimension's existence.
    let mut span_wanted: BTreeSet<usize> = BTreeSet::new();
    for i in 0..ctx.funcs.len() {
        if let Some(s) = ctx_surf(&ctx, i) {
            if s.decl.clauses.cost.iter().any(|b| b.dim == CostDim::Span) {
                span_wanted.insert(i);
            }
        }
    }
    // A trait method that declares `span` makes every impl of it a
    // span consumer as well: the trait judge needs the impl's
    // synthesised span cell even though the impl wrote no clause.
    {
        let mut trait_span_methods: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
        for (_, item) in flat {
            if let ItemKind::Trait(t) = &item.kind {
                for ti in &t.items {
                    if let TraitItem::Fn(sig) = ti {
                        if sig.clauses.cost.iter().any(|b| b.dim == CostDim::Span) {
                            trait_span_methods
                                .entry(t.name.name.clone())
                                .or_default()
                                .insert(sig.name.name.clone());
                        }
                    }
                }
            }
        }
        if !trait_span_methods.is_empty() {
            for (_, item) in flat {
                if let ItemKind::Impl(imp) = &item.kind {
                    let Some((path, _, _)) = &imp.trait_ref else {
                        continue;
                    };
                    let tname = path.segments.last().map(|s| s.name.as_str()).unwrap_or("");
                    let Some(methods) = trait_span_methods.get(tname) else {
                        continue;
                    };
                    let owner = crate::types::head_name(&imp.self_ty);
                    for it in &imp.items {
                        if let ImplItem::Fn(decl) = it {
                            if methods.contains(&decl.name.name) {
                                let core_name = format!("{owner}::{}", decl.name.name);
                                if let Some(&i) = ctx.by_name.get(&core_name) {
                                    span_wanted.insert(i);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    loop {
        let add: Vec<usize> = span_wanted
            .iter()
            .flat_map(|&i| edges[i].iter().copied())
            .filter(|c| !span_wanted.contains(c))
            .collect();
        if add.is_empty() {
            break;
        }
        span_wanted.extend(add);
    }
    let mut dims_to_run: Vec<SynthDim> = SYNTH_DIMS.to_vec();
    if !span_wanted.is_empty() {
        dims_to_run.push(SynthDim::Span);
    }

    for dim in dims_to_run {
        for &si in &order {
            let comp = sccs[si].clone();
            if dim == SynthDim::Span && !comp.iter().any(|v| span_wanted.contains(v)) {
                continue;
            }
            let cyclic = comp.len() > 1 || comp.iter().any(|&v| edges[v].contains(&v));
            if !cyclic {
                let v = comp[0];
                let (cell, net) = ctx.synth_cell(v, dim, true);
                let h = ctx.funcs[v].hash.hex.clone();
                if dim == SynthDim::Mem {
                    ctx.mem_net.insert(h.clone(), net);
                }
                ctx.table
                    .entry(h)
                    .or_insert([Cell::Todo, Cell::Todo, Cell::Todo, Cell::Todo])[dim.idx()] = cell;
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
                let (cell, net) = ctx.synth_cell(v, dim, any_declared);
                let h = ctx.funcs[v].hash.hex.clone();
                if dim == SynthDim::Mem {
                    ctx.mem_net.insert(h.clone(), net);
                }
                ctx.table
                    .entry(h)
                    .or_insert([Cell::Todo, Cell::Todo, Cell::Todo, Cell::Todo])[dim.idx()] = cell;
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
            diags.push(underivable_diag(&f.name, dim, span));
        }
        // `span` is opt-in: only a written `span <= auto` asks for a
        // derivation, so only that shape can be refused at a boundary
        // (Phase C). An unwritten span claims nothing; a written
        // explicit one counts as declared, like any dimension.
        let dim = SynthDim::Span;
        let asked = surf
            .map(|s| {
                s.decl
                    .clauses
                    .cost
                    .iter()
                    .any(|b| b.dim == CostDim::Span && is_auto_bound(&b.expr))
            })
            .unwrap_or(false);
        if asked {
            let derived = ctx
                .table
                .get(&old_hashes[i])
                .map(|c| matches!(c[dim.idx()], Cell::Known(_)))
                .unwrap_or(false);
            if !derived {
                let span = surf.map(|s| s.span).unwrap_or(Span::dummy());
                diags.push(underivable_diag(&f.name, dim, span));
            }
        }
    }

    // Materialise derived bounds into `CoreFn.cost` and rehash (§3: the
    // bound is part of the signature callers substitute). Declared entries
    // are never rewritten; a written `auto` is replaced in place; missing
    // dimensions append in time/work/mem order.
    // The body's own bound for the dimensions the author declared, which the
    // table above never stores (a declared cell is the declaration): the
    // declared-vs-derived check needs both numbers. Wildcarded dimensions are
    // not walked twice — their table cell is already the derivation.
    let declared_derived: Vec<[Option<PolyBound>; 4]> = (0..ctx.funcs.len())
        .map(|i| {
            let mut out: [Option<PolyBound>; 4] = [None, None, None, None];
            for dim in SYNTH_DIMS {
                let declared = ctx_declared(ctx_surf(&ctx, i), dim);
                if matches!(declared, Declared::Known(_)) {
                    out[dim.idx()] = ctx.body_bound(&ctx.funcs[i], dim);
                }
            }
            out
        })
        .collect();

    // Which derivations are exact. A body is exact when it runs the same
    // instructions however it is called — no loop SCC (`Iter` multiplies an
    // upper bound), no conditional terminator (`max` of two polynomials is
    // summed, which is sound but loose) — and every callee's bound is exact
    // too. Only exactness makes "declared below derived" a proof: everywhere
    // else the derivation is an over-approximation and a tighter declaration
    // may still be true (measured: the standard library declares `time <= 8`
    // where a loop-carrying derivation says 4101).
    let calls: Vec<Vec<usize>> = (0..ctx.funcs.len())
        .map(|i| {
            let mut out = Vec::new();
            for r in &ctx.funcs[i].regions {
                for ins in &r.instrs {
                    let target = match &ins.op {
                        Op::Call { target, .. } => Some(target),
                        Op::Grad { target } => Some(target),
                        _ => None,
                    };
                    if let Some(c) = target.and_then(|t| ctx.resolve_idx(t)) {
                        out.push(c);
                    }
                }
            }
            out
        })
        .collect();
    let straight: Vec<bool> = (0..ctx.funcs.len())
        .map(|i| {
            let f = &ctx.funcs[i];
            // Spawn/await carry the 1024-step spawn axiom and a join, which an
            // author's own count does not include: an async or parallel body is
            // never "exact" for judging a declaration.
            let conditional = f.regions.iter().any(|r| {
                matches!(
                    r.term,
                    Terminator::Br { .. }
                        | Terminator::FoldBrk(_)
                        | Terminator::ParJoin(_)
                        | Terminator::Suspend(..)
                        | Terminator::Yield(..)
                ) || r.instrs.iter().any(|i| matches!(i.op, Op::Spawn))
            });
            let loops = {
                let graph = RegionGraph::build(f);
                let sccs = tarjan_scc(graph.succs.len(), &graph.succs);
                sccs.iter()
                    .any(|c| c.len() > 1 || c.iter().any(|&v| graph.succs[v].contains(&v)))
            };
            !conditional && !loops
        })
        .collect();
    let mut exact: Vec<[bool; 4]> = (0..ctx.funcs.len()).map(|_| [straight[0]; 4]).collect();
    for i in 0..exact.len() {
        for dim in SYNTH_DIMS {
            exact[i][dim.idx()] = straight[i];
        }
    }
    for _ in 0..8 {
        let mut changed = false;
        for i in 0..exact.len() {
            if !straight[i] {
                continue;
            }
            for dim in SYNTH_DIMS {
                if !exact[i][dim.idx()] {
                    continue;
                }
                let callees_ok = calls[i].iter().all(|&c| {
                    // A callee's contribution is exact when its bound is the one
                    // its own body derives — a declared bound wider than that is
                    // the author's slack, and the caller inherits the slack.
                    let derived_here = declared_derived[i][dim.idx()].clone();
                    let _ = derived_here;
                    match (
                        declared_derived[c][dim.idx()].as_ref(),
                        ctx.table
                            .get(&old_hashes[c])
                            .and_then(|cells| cells[dim.idx()].bound()),
                    ) {
                        (Some(d), Some(b)) => d == &b,
                        (None, _) => exact[c][dim.idx()],
                        _ => false,
                    }
                });
                if !callees_ok {
                    exact[i][dim.idx()] = false;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let funcs: &mut [CoreFn] = &mut *ctx.funcs;
    let mut synthesized: Vec<SynthesizedFn> = Vec::with_capacity(funcs.len());
    for (i, f) in funcs.iter_mut().enumerate() {
        let cells = &ctx.table[&old_hashes[i]];
        let body_only: [Option<PolyBound>; 4] =
            std::array::from_fn(|k| declared_derived[i][k].clone());
        let body_exact: [bool; 4] = std::array::from_fn(|k| exact[i][k]);
        let names: Vec<String> = f.params.iter().map(|p| p.name.clone()).collect();
        let mut bounds: [Option<PolyBound>; 4] = [None, None, None, None];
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
        // `span` materialises only where written: an unwritten span
        // leaves no entry (and no hash change); a written `auto` is
        // replaced in place like any other dimension. The synthesised
        // value still travels in `bounds` for trait judging.
        if let Cell::Known(p) = &cells[SynthDim::Span.idx()] {
            bounds[SynthDim::Span.idx()] = Some(p.clone());
            if !matches!(f.kind, FnKind::Stream | FnKind::Chor) {
                let entry = f.cost.iter_mut().find(|(d, _)| d == SynthDim::Span.name());
                if let Some(e) = entry {
                    if e.1.trim() == "auto" {
                        if let Some(text) = render_poly(p, &names) {
                            e.1 = text;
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
            derived: body_only,
            exact: body_exact,
        });
    }
    (diags, synthesized)
}

/// The `E4008/COST_UNDERIVABLE` refusal for one unresolved dimension at
/// one contract boundary (§4): named, with the reason and the remedy.
fn underivable_diag(name: &str, dim: SynthDim, span: Span) -> Diagnostic {
    let mut d = Diagnostic::new(
        ErrorCode::CostUnderivable,
        span,
        format!(
            "`{name}` has no derivable `{}` bound: it is not declared, and the \
             synthesiser could not certify one from the body (an unreadable \
             loop measure, an opaque callee, or a recursive cycle with no \
             declared bound — COST-AUTO §3). At a contract boundary an \
             underivable dimension is refused rather than guessed \
             (E4008). Declare `cost({} <= …)`, or restructure so the \
             bound derives",
            dim.name(),
            dim.name()
        ),
    )
    .with_subcode("COST_UNDERIVABLE");
    d.goal = Some(format!("`{name}` must resolve a `{}` bound", dim.name()));
    d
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
