//! Cost as a certificate, first step: a declared bound may not ignore an input
//! that bounds a loop (stage B of `docs/AI.md`).
//!
//! `cost(time <= 1)` on a body with a loop over a parameter is false for every
//! large enough argument, no matter what the unit of `time` is — the loop runs as
//! many times as the parameter, and the bound does not grow with it. That is the
//! one case this module decides, and it is the case `docs/AI.md` §2.1 measured as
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

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    Block, CostDim, Expr, ExprKind, FnDecl, Item, ItemKind, Param, ParamKind, Stmt,
};
use std::collections::BTreeSet;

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
    walk_exprs(&decl.body, &mut |e| {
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
    walk_exprs(block, &mut |e| {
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
    walk_exprs_in(e, &mut |e| {
        if let ExprKind::Path { path, .. } = &e.kind {
            if let Some(root) = path.segments.first() {
                out.insert(root.name.clone());
            }
        }
    });
}

/// Pre-order walk over the expressions of a block, including the bodies of
/// block-like forms. Constructs this pass does not model are skipped: a missed
/// loop is a missed refusal, never a false one.
fn walk_exprs(block: &Block, f: &mut impl FnMut(&Expr)) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => walk_exprs_in(value, f),
            Stmt::Assign { value, .. } => walk_exprs_in(value, f),
            Stmt::AssignPlace { value, .. } => walk_exprs_in(value, f),
            Stmt::Assert { cond, .. } => walk_exprs_in(cond, f),
            Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
                for v in values {
                    walk_exprs_in(v, f);
                }
            }
            Stmt::Done { value, .. } | Stmt::Yield { value, .. } | Stmt::Stop { value, .. } => {
                walk_exprs_in(value, f)
            }
            Stmt::Expr(e) | Stmt::Value(e) => walk_exprs_in(e, f),
            Stmt::Continue { .. } | Stmt::Next { .. } | Stmt::SendTag { .. } => {}
        }
    }
    if let Some(tail) = &block.tail {
        walk_exprs_in(tail, f);
    }
}

fn walk_exprs_in(e: &Expr, f: &mut impl FnMut(&Expr)) {
    f(e);
    match &e.kind {
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => walk_exprs(b, f),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            walk_exprs_in(cond, f);
            walk_exprs(then_block, f);
            if let Some(els) = else_block {
                walk_exprs_in(els, f);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_exprs_in(scrutinee, f);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    walk_exprs_in(g, f);
                }
                walk_exprs(&arm.body, f);
            }
        }
        // A loop is both a site to record and a body to walk: a loop inside a
        // loop is two loops, and both trip counts matter.
        ExprKind::For { lo, hi, body, .. } => {
            walk_exprs_in(lo, f);
            walk_exprs_in(hi, f);
            walk_exprs(body, f);
        }
        ExprKind::While {
            cond,
            meas,
            body,
            else_block,
            ..
        } => {
            walk_exprs_in(cond, f);
            if let Some((m, _)) = meas {
                walk_exprs_in(m, f);
            }
            walk_exprs(body, f);
            if let Some(b) = else_block {
                walk_exprs(b, f);
            }
        }
        ExprKind::Fold { meas, body, .. } => {
            if let Some((m, _)) = meas {
                walk_exprs_in(m, f);
            }
            walk_exprs(body, f);
        }
        ExprKind::Par { lanes, .. } => {
            for lane in lanes {
                walk_exprs_in(&lane.value, f);
            }
        }
        ExprKind::Closure { body, .. } => walk_exprs_in(body, f),
        ExprKind::TryElse { expr, handler, .. } => {
            walk_exprs_in(expr, f);
            walk_exprs(handler, f);
        }
        ExprKind::Propagate(inner) | ExprKind::Await(inner) => walk_exprs_in(inner, f),
        ExprKind::Call { callee, args } => {
            walk_exprs_in(callee, f);
            for a in args {
                walk_exprs_in(a, f);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            walk_exprs_in(recv, f);
            for a in call_args {
                walk_exprs_in(a, f);
            }
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            walk_exprs_in(lhs, f);
            walk_exprs_in(rhs, f);
        }
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => walk_exprs_in(expr, f),
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            walk_exprs_in(recv, f);
            walk_exprs_in(index, f);
            if let Some(Some(end)) = range_end {
                walk_exprs_in(end, f);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => walk_exprs_in(recv, f),
        ExprKind::StructLit { fields, base, .. } => {
            for field in fields {
                walk_exprs_in(&field.value, f);
            }
            if let Some(b) = base {
                walk_exprs_in(b, f);
            }
        }
        ExprKind::Tuple(es) | ExprKind::Array { elems: es } => {
            for e in es {
                walk_exprs_in(e, f);
            }
        }
        _ => {}
    }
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
