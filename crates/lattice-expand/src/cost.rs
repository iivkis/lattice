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
//!   obligation, and substituting it is the next step, not this one.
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
             \x20 fn send(&self, n: u64) -> bool;\n\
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
