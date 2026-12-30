//! Effect inference and capability attachment (SPEC §4.4, §6.1 `EffectCert`).
//!
//! `eff(…)` is an upper bound. Private functions may omit it (inferred);
//! `pub` functions, trait methods, stream/chor steps, async fns and binds must
//! declare it. Declaring an effect requires a reachable `&Cap[c]` — a function
//! that claims `eff(c)` without a token is rejected wherever it sits.

use crate::name::ItemEntry;
use crate::types::head_name;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{Expr, ExprKind, FnDecl, Item, ParamKind};
use lattice_ast::surface::{ItemKind, Type, TypeKind};
use lattice_core::{check_effect, EffectCert, EffectSet};
use std::collections::BTreeSet;

/// Capability tokens a signature makes reachable.
///
/// §4.4 lists the places a `&Cap` may come from — parameters, `self`, async/stream
/// state, a field of an `own` parameter. §9 adds one more for choreographies:
/// *"`eff(net)` at chor level is discharged by EPP injection; other caps are
/// per-node parameters"*, so every projection of a `chor fn` is handed a fresh
/// `net` token by the synthesiser.
///
/// The injection is **scoped to `chor fn`** and happens here, at the certificate:
/// a plain function declaring `eff(net)` without a `&Cap[net]` is still
/// `E3005/CAP_MISSING`. Widening the set globally would have made the effect
/// checker unable to reject anything.
pub fn reachable_caps(decl: &FnDecl) -> EffectSet {
    let mut caps = declared_reachable_caps(decl);
    if decl.chor.is_some() {
        caps.caps.insert(CHOR_TRANSPORT_CAP.to_string());
    }
    caps
}

/// The capability EPP injects into a choreography projection (§9).
pub const CHOR_TRANSPORT_CAP: &str = "net";

/// `&Cap` tokens that come from the signature itself (no EPP injection).
fn declared_reachable_caps(decl: &FnDecl) -> EffectSet {
    let mut caps = BTreeSet::new();
    for p in &decl.params {
        if let ParamKind::Named { ty, .. } = &p.kind {
            collect_cap_from_type(ty, &mut caps);
        }
        for a in &p.attrs {
            if a.name() == "cap" {
                if let Some(v) = a.string_arg("cap") {
                    caps.insert(v.to_string());
                }
            }
        }
    }
    for st in state_params(decl) {
        collect_cap_from_type(&st, &mut caps);
    }
    EffectSet { caps }
}

fn state_params(decl: &FnDecl) -> Vec<Type> {
    // Stream capabilities are signature state, not locals in the body.  The
    // old implementation walked `body.stmts` and looked at `let` annotations;
    // that both missed `decl.state` and could accidentally make an unrelated
    // body binding count as a capability.
    decl.state.iter().filter_map(|p| p.ty().cloned()).collect()
}

fn collect_cap_from_type(ty: &Type, caps: &mut BTreeSet<String>) {
    if head_name(ty) == "Cap" {
        if let lattice_ast::surface::TypeArg::Type(inner) = &crate::types::type_args(ty)
            .first()
            .cloned()
            .unwrap_or(lattice_ast::surface::TypeArg::Lifetime(String::new()))
        {
            caps.insert(crate::types::head_name(inner));
        }
    }
    match &ty.kind {
        TypeKind::Tuple(ts) => {
            for t in ts {
                collect_cap_from_type(t, caps);
            }
        }
        TypeKind::Borrow { inner, .. } | TypeKind::Own(inner) => collect_cap_from_type(inner, caps),
        _ => {}
    }
}

/// Effects inferred from a body: callee declarations, binds, closure bodies and
/// awaited futures.
pub fn infer_effects(
    decl: &FnDecl,
    callee_effects: &std::collections::BTreeMap<String, Vec<String>>,
    bind_effects: &std::collections::BTreeMap<String, Vec<String>>,
) -> EffectSet {
    let mut caps = BTreeSet::new();
    walk_body(&decl.body, callee_effects, bind_effects, &mut caps);
    EffectSet { caps }
}

fn walk_body(
    block: &lattice_ast::surface::Block,
    callees: &std::collections::BTreeMap<String, Vec<String>>,
    binds: &std::collections::BTreeMap<String, Vec<String>>,
    caps: &mut BTreeSet<String>,
) {
    for stmt in &block.stmts {
        match stmt {
            lattice_ast::surface::Stmt::Let { value, .. }
            | lattice_ast::surface::Stmt::Assign { value, .. }
            | lattice_ast::surface::Stmt::Expr(value) => walk_expr(value, callees, binds, caps),
            lattice_ast::surface::Stmt::Assert { cond, .. } => {
                walk_expr(cond, callees, binds, caps)
            }
            lattice_ast::surface::Stmt::Return { values, .. } => {
                for v in values {
                    walk_expr(v, callees, binds, caps);
                }
            }
            lattice_ast::surface::Stmt::Done { value, .. }
            | lattice_ast::surface::Stmt::Yield { value, .. }
            | lattice_ast::surface::Stmt::Stop { value, .. } => {
                walk_expr(value, callees, binds, caps)
            }
            lattice_ast::surface::Stmt::Break { values, .. } => {
                for v in values {
                    walk_expr(v, callees, binds, caps);
                }
            }
            lattice_ast::surface::Stmt::Next { assigns, .. } => {
                for a in assigns {
                    walk_expr(&a.value, callees, binds, caps);
                }
            }
            _ => {}
        }
    }
    if let Some(t) = &block.tail {
        walk_expr(t, callees, binds, caps);
    }
}

fn walk_expr(
    e: &Expr,
    callees: &std::collections::BTreeMap<String, Vec<String>>,
    binds: &std::collections::BTreeMap<String, Vec<String>>,
    caps: &mut BTreeSet<String>,
) {
    match &e.kind {
        ExprKind::Call { callee, args } => {
            if let ExprKind::Path { path, .. } = &callee.kind {
                let name = path
                    .segments
                    .last()
                    .map(|i| i.name.clone())
                    .unwrap_or_default();
                if let Some(cs) = callees.get(&name) {
                    caps.extend(cs.iter().cloned());
                }
                if let Some(cs) = binds.get(&name) {
                    caps.extend(cs.iter().cloned());
                }
            }
            for a in args {
                walk_expr(a, callees, binds, caps);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            walk_expr(recv, callees, binds, caps);
            for a in call_args {
                walk_expr(a, callees, binds, caps);
            }
        }
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => walk_body(b, callees, binds, caps),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            walk_expr(cond, callees, binds, caps);
            walk_body(then_block, callees, binds, caps);
            if let Some(e) = else_block {
                walk_expr(e, callees, binds, caps);
            }
        }
        ExprKind::Await(inner) | ExprKind::Propagate(inner) => {
            walk_expr(inner, callees, binds, caps)
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr(scrutinee, callees, binds, caps);
            for a in arms {
                walk_body(&a.body, callees, binds, caps);
            }
        }
        ExprKind::For { lo, hi, body, .. } => {
            walk_expr(lo, callees, binds, caps);
            walk_expr(hi, callees, binds, caps);
            walk_body(body, callees, binds, caps);
        }
        ExprKind::While {
            cond,
            body,
            else_block,
            ..
        } => {
            walk_expr(cond, callees, binds, caps);
            walk_body(body, callees, binds, caps);
            if let Some(eb) = else_block {
                walk_body(eb, callees, binds, caps);
            }
        }
        ExprKind::Fold { body, .. } => walk_body(body, callees, binds, caps),
        ExprKind::Par { lanes, .. } => {
            for l in lanes {
                walk_expr(&l.value, callees, binds, caps);
            }
        }
        ExprKind::Closure { body, .. } => walk_expr(body, callees, binds, caps),
        ExprKind::Tuple(es) => {
            for x in es {
                walk_expr(x, callees, binds, caps);
            }
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            walk_expr(lhs, callees, binds, caps);
            walk_expr(rhs, callees, binds, caps);
        }
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => {
            walk_expr(expr, callees, binds, caps)
        }
        ExprKind::Index { recv, index, .. } => {
            walk_expr(recv, callees, binds, caps);
            walk_expr(index, callees, binds, caps);
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            walk_expr(recv, callees, binds, caps)
        }
        ExprKind::SurfaceCall { name, tokens, .. } => {
            // `print!`/`println!`/`eprint!`/`eprintln!` expand (§12.2) to a
            // `String` assembly — pure — followed by one `stdio` write. The
            // write is the only effectful step, so it is the one that
            // contributes, and it contributes at the call site: a function that
            // prints must declare `eff(stdio)`, and declaring it without a
            // reachable `&Cap[stdio]` is `E3005` (`check_effect` below).
            if matches!(
                name.name.as_str(),
                "print" | "println" | "eprint" | "eprintln"
            ) {
                caps.insert("stdio".to_string());
            }
            // The arguments are captured token trees, not expressions, so the
            // walk cannot see the calls inside them. Every identifier in the
            // invocation therefore contributes the declared effects of a callee
            // with that name — a conservative over-approximation: it can make a
            // function declare an effect it does not use (and so be rejected for
            // a missing cap), but an effectful call inside a hole cannot be
            // hidden from the certificate.
            let mut pending: Vec<&lattice_ast::surface::TokenTree> = tokens.iter().collect();
            while let Some(tt) = pending.pop() {
                match tt {
                    lattice_ast::surface::TokenTree::Leaf(token) => {
                        if let lattice_ast::tok::TokenKind::Ident(name) = &token.kind {
                            if let Some(cs) = callees.get(name) {
                                caps.extend(cs.iter().cloned());
                            }
                            if let Some(cs) = binds.get(name) {
                                caps.extend(cs.iter().cloned());
                            }
                        }
                    }
                    lattice_ast::surface::TokenTree::Delimited { inner, .. } => {
                        pending.extend(inner.iter());
                    }
                }
            }
        }
        _ => {}
    }
}

/// The capability kinds a root provides: `provides(k = P, …)`.
pub fn provided_kinds(decl: &FnDecl) -> EffectSet {
    EffectSet::of(decl.clauses.provides.iter().map(|p| p.kind.name.clone()))
}

/// What `check_provides` needs to know, none of it derivable from the clause
/// alone: whether the function is a root, the resolved trait/impl tables, and
/// the declared effects of everything a call can name.
pub struct ProvideContext<'a> {
    pub is_root: bool,
    pub types: &'a crate::types::TypeTable,
    pub callees: &'a std::collections::BTreeMap<String, Vec<String>>,
    pub binds: &'a std::collections::BTreeMap<String, Vec<String>>,
    /// `[quality] providers = "strict"` (SPEC §1.2): every kind the root
    /// transitively needs must be provided, and a provider trait's methods
    /// must declare `cost` (§4.7). Only roots are judged.
    pub strict: bool,
    /// Every function declaration by bare name, for the transitive walk.
    /// Bare names are the granularity `callee_effects` already uses; a
    /// collision merges two functions' needs, which can only over-approximate
    /// what strict refuses — never under-approximate what it accepts.
    pub decls: &'a std::collections::BTreeMap<String, &'a FnDecl>,
}

/// `provides` (`docs/design/TESTABILITY.md` §2a): the clause is allowed to lift the
/// token requirement of a root, so it must pay for it. Four rejections, all
/// `E3005`:
///
/// - `PROVIDES_SCOPE` — the clause is not on a root. A provider is a fact about
///   the entry, not about a call: a non-root that could name one would be a
///   second way to obtain a capability.
/// - `PROVIDES_UNUSED` — the kind is not in the function's own `eff`. The clause
///   would serve nothing.
/// - `UNPROVIDED` — no trait is marked `#[provider(k)]`, the construction's
///   type does not implement it (checked at lowering, where the type is
///   known), or the trait itself asks for `&Cap[k]` (a provider with the
///   token it provides could reach the real world).
/// - `PROVIDER_VALUE` — the clause names a type instead of carrying the
///   construction expression (Block 8).
/// - `PROVIDER_LEAK` — the root reaches `k` around the provider: it calls
///   something whose declared effects contain `k` and that is not a method of the
///   provider trait. The token is the only door to the world (`effects.rs`
///   measurement in `docs/design/TESTABILITY.md` §2a), so a root that lifts its own
///   token requirement *must* go through the provider, or the clause is a lie.
pub fn check_provides(decl: &FnDecl, ctx: &ProvideContext, out: &mut Vec<Diagnostic>) {
    // Under strict the check also runs on roots with no clause at all: a kind
    // needed transitively and not provided is exactly what strict refuses.
    if decl.clauses.provides.is_empty() && !(ctx.strict && ctx.is_root) {
        return;
    }
    if !ctx.is_root {
        out.push(
            Diagnostic::new(
                ErrorCode::Capability,
                decl.clauses.provides[0].span,
                format!(
                    "`provides` is only allowed on a root (`main`, `#[test]`, `#[export]`); `{}` is not one",
                    decl.name.name
                ),
            )
            .with_subcode("PROVIDES_SCOPE"),
        );
        return;
    }
    let declared: BTreeSet<String> = decl
        .clauses
        .eff
        .as_ref()
        .map(|e| e.caps.iter().map(|c| c.name.clone()).collect())
        .unwrap_or_default();
    let mut served: BTreeSet<String> = BTreeSet::new();
    let mut traits: BTreeSet<String> = BTreeSet::new();
    for entry in &decl.clauses.provides {
        let kind = entry.kind.name.as_str();
        if !declared.contains(kind) {
            out.push(
                Diagnostic::new(
                    ErrorCode::Capability,
                    entry.span,
                    format!(
                        "`provides({kind} = …)` names a kind `{}` does not declare in `eff`; nothing is served",
                        decl.name.name
                    ),
                )
                .with_subcode("PROVIDES_UNUSED"),
            );
            continue;
        }
        if let Some(claims) = ctx.types.provider_claims.get(kind) {
            if claims.len() > 1 {
                out.push(
                    Diagnostic::new(
                        ErrorCode::Capability,
                        entry.span,
                        format!(
                            "`{kind}` is claimed by more than one provider trait ({}); a kind has exactly one provider, so none of them is chosen here",
                            claims.join(", ")
                        ),
                    )
                    .with_subcode("PROVIDER_AMBIGUOUS"),
                );
                continue;
            }
        }
        let Some(trait_name) = ctx.types.provider_traits.get(kind) else {
            out.push(
                Diagnostic::new(
                    ErrorCode::Capability,
                    entry.span,
                    format!(
                        "no trait is marked `#[provider({kind})]`, so no declaration in scope can serve `{kind}`"
                    ),
                )
                .with_subcode("UNPROVIDED"),
            );
            continue;
        };
        // Block 8: the clause carries a construction expression. A bare
        // path naming a type is the pre-Block-8 form — refused here, where
        // the fix is obvious, instead of as an unknown name at lowering.
        // Whether the value's type implements the trait is checked at
        // lowering, where the expression's type is known.
        if let ExprKind::Path { path, args } = &entry.value.kind {
            if args.is_empty() {
                if let Some(last) = path.segments.last().map(|s| s.name.as_str()) {
                    let names_type = [&ctx.types.structs, &ctx.types.qualified_structs]
                        .iter()
                        .any(|map| {
                            map.keys()
                                .any(|k| k == last || k.ends_with(&format!("::{last}")))
                        })
                        || [&ctx.types.enums, &ctx.types.qualified_enums]
                            .iter()
                            .any(|map| {
                                map.keys()
                                    .any(|k| k == last || k.ends_with(&format!("::{last}")))
                            });
                    if names_type {
                        out.push(
                            Diagnostic::new(
                                ErrorCode::Capability,
                                entry.span,
                                format!(
                                    "`provides({kind} = {last})` names a type, not a value:                                      the clause carries the provider construction                                      (`provides({kind} = <expr of a `{trait_name}` type>)`),                                      evaluated in this root's scope at entry"
                                ),
                            )
                            .with_subcode("PROVIDER_VALUE"),
                        );
                        continue;
                    }
                }
            }
        }
        if let Some(methods) = ctx.types.trait_methods.get(trait_name) {
            for (method, sig) in methods {
                if sig
                    .params
                    .iter()
                    .any(|p| p.ty().is_some_and(|ty| mentions_cap_of(ty, kind)))
                {
                    out.push(
                        Diagnostic::new(
                            ErrorCode::Capability,
                            entry.span,
                            format!(
                                "`{trait_name}::{method}` takes `&Cap[{kind}]`, so a provider of `{kind}` could reach the real world; the provider trait may not take the token it provides"
                            ),
                        )
                        .with_subcode("UNPROVIDED"),
                    );
                }
            }
            if ctx.strict {
                for (method, sig) in methods {
                    if sig.clauses.cost.is_empty() {
                        out.push(
                            Diagnostic::new(
                                ErrorCode::Capability,
                                entry.span,
                                format!(
                                    "`{trait_name}::{method}` declares no `cost`; under `[quality] providers = \"strict\"` a provider trait's methods must declare their cost, so the contract callers budget against is validated (§4.7)"
                                ),
                            )
                            .with_subcode("UNPROVIDED"),
                        );
                    }
                }
            }
            traits.insert(trait_name.clone());
        }
        served.insert(kind.to_string());
    }
    let mut effects_by_name: std::collections::BTreeMap<String, Vec<String>> =
        std::collections::BTreeMap::new();
    for (name, effs) in ctx.callees.iter().chain(ctx.binds.iter()) {
        effects_by_name
            .entry(name.clone())
            .or_default()
            .extend(effs.iter().cloned());
    }
    for sig in ctx.types.functions.values() {
        let name = sig.symbol.rsplit("::").next().unwrap_or(&sig.symbol);
        if let Some(eff) = &sig.clauses.eff {
            effects_by_name
                .entry(name.to_string())
                .or_default()
                .extend(eff.caps.iter().map(|c| c.name.clone()));
        }
    }
    if ctx.strict && ctx.is_root {
        strict_unprovided(decl, ctx, &effects_by_name, &served, out);
    }
    if served.is_empty() {
        return;
    }
    // The provider is the only door: every call whose target declares a served
    // kind must be a method of that kind's provider trait.
    let method_of_trait = |name: &str| {
        traits.iter().any(|t| {
            ctx.types
                .trait_methods
                .get(t)
                .is_some_and(|m| m.contains_key(name))
        })
    };
    let body = &decl.body;
    let mut leaks: Vec<(String, String, lattice_ast::Span)> = Vec::new();
    let mut clean_cache: std::collections::HashMap<(String, String), bool> =
        std::collections::HashMap::new();
    crate::walk::visit_block(body, &mut |expr| {
        let (name, span, args): (String, lattice_ast::Span, &[Expr]) = match &expr.kind {
            ExprKind::Call { callee, args } => match &callee.kind {
                ExprKind::Path { path, .. } => match path.segments.last() {
                    Some(last) => (last.name.clone(), expr.span, args),
                    None => return,
                },
                _ => return,
            },
            ExprKind::MethodCall {
                name, call_args, ..
            } => (name.name.clone(), expr.span, call_args),
            _ => return,
        };
        if method_of_trait(&name) {
            return;
        }
        let Some(effs) = effects_by_name.get(&name) else {
            return;
        };
        for kind in &served {
            if effs.iter().any(|e| e == kind)
                && !cap_substitution_clean(&name, args, kind, ctx, &mut clean_cache)
            {
                leaks.push((name.clone(), kind.clone(), span));
            }
        }
    });
    for (name, kind, span) in leaks {
        out.push(
            Diagnostic::new(
                ErrorCode::Capability,
                span,
                format!(
                    "the root provides `{kind}` but calls `{name}`, which needs `{kind}` directly; a provided kind is reachable only through the methods of its provider trait"
                ),
            )
            .with_subcode("PROVIDER_LEAK"),
        );
    }
}

/// The kind of a `&Cap[k]` type, if `ty` is one (D-119 Block 10). A bare
/// `Cap[k]` parameter does not count: filling it would move the provider
/// binding, and tokens are borrow-only (§4.4).
fn cap_borrow_kind(ty: &Type) -> Option<String> {
    let TypeKind::Borrow { inner, .. } = &ty.kind else {
        return None;
    };
    let TypeKind::Path { path, args } = &inner.kind else {
        return None;
    };
    if path.segments.last().map(|s| s.name.as_str()) != Some("Cap") {
        return None;
    }
    let lattice_ast::surface::TypeArg::Type(inner) = args.first()? else {
        return None;
    };
    let TypeKind::Path { path, args } = &inner.kind else {
        return None;
    };
    if !args.is_empty() {
        return None;
    }
    path.segments.last().map(|s| s.name.clone())
}

/// Is `e` exactly `&kind` — the borrow of the materialised provider binding
/// (D-119 Block 10)? `UnOp::Deref` is the borrow spelling (`&e`, §3.3).
fn is_provider_borrow(e: &Expr, kind: &str) -> bool {
    if let ExprKind::Unary { op, expr } = &e.kind {
        if matches!(op, lattice_ast::surface::UnOp::Deref) {
            if let ExprKind::Path { path, args } = &expr.kind {
                return args.is_empty()
                    && path.segments.len() == 1
                    && path.segments[0].name == kind;
            }
        }
    }
    false
}

/// Whether `callee` may be called from a root that provides `kind` with the
/// provider binding standing for its `&Cap[kind]` parameters (D-119 Block
/// 10): every such parameter is filled by `&kind` at this call site, and
/// the callee cannot reach the world through the token — transitively
/// (bare-name call graph, the granularity the strict walk already uses) it
/// calls no `#[bind(cap = "kind")]` primitive and, for `stdio`, no
/// `print!` form. The token is erased at LIR, so substitution changes no
/// execution; it lifts the seventh rule only where nothing behind the
/// token could tell the difference.
fn cap_substitution_clean(
    callee: &str,
    args: &[Expr],
    kind: &str,
    ctx: &ProvideContext,
    cache: &mut std::collections::HashMap<(String, String), bool>,
) -> bool {
    let Some(decl) = ctx.decls.get(callee) else {
        return false;
    };
    let named: Vec<&Type> = decl
        .params
        .iter()
        .filter_map(|p| match &p.kind {
            ParamKind::Named { ty, .. } => Some(ty),
            _ => None,
        })
        .collect();
    if named.len() != args.len() {
        return false;
    }
    let mut any_cap = false;
    for (i, ty) in named.iter().enumerate() {
        if cap_borrow_kind(ty).as_deref() == Some(kind) {
            any_cap = true;
            if !is_provider_borrow(&args[i], kind) {
                return false;
            }
        }
    }
    any_cap && token_clean(callee, kind, ctx, cache)
}

/// Whether `start` cannot reach the world for `kind` through plain calls:
/// no `#[bind(cap = "kind")]` primitive (by bare name, effects `ctx.binds`)
/// and, for `stdio`, no `print!` form is reachable. The token is then
/// phantom in `start` and everything it calls.
fn token_clean(
    start: &str,
    kind: &str,
    ctx: &ProvideContext,
    cache: &mut std::collections::HashMap<(String, String), bool>,
) -> bool {
    let key = (start.to_string(), kind.to_string());
    if let Some(v) = cache.get(&key) {
        return *v;
    }
    let mut clean = true;
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut work: Vec<String> = vec![start.to_string()];
    while let Some(name) = work.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        if ctx
            .binds
            .get(&name)
            .is_some_and(|effs| effs.iter().any(|e| e == kind))
        {
            clean = false;
            break;
        }
        let Some(d) = ctx.decls.get(&name) else {
            continue;
        };
        crate::walk::visit_block(&d.body, &mut |expr| {
            let called = match &expr.kind {
                ExprKind::Call { callee, .. } => match &callee.kind {
                    ExprKind::Path { path, .. } => path.segments.last().map(|s| s.name.clone()),
                    _ => None,
                },
                ExprKind::MethodCall { name, .. } => Some(name.name.clone()),
                // `print!` &c. are macro forms: the name carries no `!`
                // (the parser strips it), and holes are token trees, not
                // expressions — so every identifier in the invocation is
                // queued too, the same conservative scan `infer_effects`
                // makes. A bind hidden in a hole is still a reach.
                ExprKind::SurfaceCall { name, tokens, .. } => {
                    collect_token_idents(tokens, &mut work);
                    Some(name.name.clone())
                }
                _ => None,
            };
            if let Some(called) = called {
                if kind == "stdio"
                    && matches!(called.as_str(), "print" | "println" | "eprint" | "eprintln")
                {
                    clean = false;
                }
                work.push(called);
            }
        });
        if !clean {
            break;
        }
    }
    cache.insert(key, clean);
    clean
}

/// Every identifier inside a macro invocation's token trees, queued as a
/// reach for `token_clean` (the same over-approximation `infer_effects`
/// makes for print forms).
fn collect_token_idents(tokens: &[lattice_ast::surface::TokenTree], out: &mut Vec<String>) {
    let mut pending: Vec<&lattice_ast::surface::TokenTree> = tokens.iter().collect();
    while let Some(tt) = pending.pop() {
        match tt {
            lattice_ast::surface::TokenTree::Leaf(token) => {
                if let lattice_ast::tok::TokenKind::Ident(name) = &token.kind {
                    out.push(name.clone());
                }
            }
            lattice_ast::surface::TokenTree::Delimited { inner, .. } => {
                pending.extend(inner.iter());
            }
        }
    }
}

/// kind the root transitively needs must be provided — or arrive as the
/// root's own `&Cap[k]` parameter, which is the native provider an
/// `#[export]` root names by signature. Needs are the declared effects of
/// the root and of everything reachable from it through calls, at the bare
/// name granularity `callee_effects` uses. A kind reached only through a
/// provider trait's methods needs no entry of its own: those methods declare
/// `eff()` (a provider holds no token, rule 2), so the kind enters the needs
/// only where something declares it — the root that provides it included.
fn strict_unprovided(
    decl: &FnDecl,
    ctx: &ProvideContext,
    effects_by_name: &std::collections::BTreeMap<String, Vec<String>>,
    served: &std::collections::BTreeSet<String>,
    out: &mut Vec<Diagnostic>,
) {
    let mut needed: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut work: Vec<String> = vec![decl.name.name.clone()];
    while let Some(name) = work.pop() {
        if !seen.insert(name.clone()) {
            continue;
        }
        if let Some(effs) = effects_by_name.get(&name) {
            needed.extend(effs.iter().cloned());
        }
        let Some(callee_decl) = ctx.decls.get(&name) else {
            continue;
        };
        if let Some(e) = &callee_decl.clauses.eff {
            needed.extend(e.caps.iter().map(|c| c.name.clone()));
        }
        crate::walk::visit_block(&callee_decl.body, &mut |expr| {
            let called = match &expr.kind {
                ExprKind::Call { callee, .. } => match &callee.kind {
                    ExprKind::Path { path, .. } => path.segments.last().map(|s| s.name.clone()),
                    _ => None,
                },
                ExprKind::MethodCall { name, .. } => Some(name.name.clone()),
                _ => None,
            };
            if let Some(called) = called {
                work.push(called);
            }
        });
    }
    let mut covered: std::collections::BTreeSet<String> = served.clone();
    for p in &decl.params {
        if let Some(ty) = p.ty() {
            cap_kinds_of(ty, &mut covered);
        }
    }
    for kind in needed.difference(&covered) {
        out.push(
            Diagnostic::new(
                ErrorCode::Capability,
                decl.span,
                format!(
                    "`{}` needs `{kind}` (declared or transitively) but provides no provider for it; under `[quality] providers = \"strict\"` every kind a root needs must be provided with `provides({kind} = …)` (TESTABILITY §2 rule 6)",
                    decl.name.name
                ),
            )
            .with_subcode("UNPROVIDED"),
        );
    }
}

/// The capability kinds a type mentions as `Cap[k]` anywhere inside it.
fn cap_kinds_of(ty: &Type, out: &mut std::collections::BTreeSet<String>) {
    match &ty.kind {
        TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } | TypeKind::Slice(inner) => {
            cap_kinds_of(inner, out)
        }
        TypeKind::Tuple(items) => {
            for t in items {
                cap_kinds_of(t, out);
            }
        }
        TypeKind::Path { path, args } => {
            let head = path.segments.last().map(|s| s.name.as_str()).unwrap_or("");
            if head == "Cap" {
                for a in args {
                    if let lattice_ast::surface::TypeArg::Type(t) = a {
                        if let TypeKind::Path { path: p2, args: a2 } = &t.kind {
                            if a2.is_empty() {
                                if let Some(last) = p2.segments.last() {
                                    out.insert(last.name.clone());
                                }
                            }
                        }
                    }
                }
            }
            for a in args {
                if let lattice_ast::surface::TypeArg::Type(t) = a {
                    cap_kinds_of(t, out);
                }
            }
        }
        _ => {}
    }
}

/// Whether the type mentions `Cap[kind]` anywhere (a token for `kind`).
fn mentions_cap_of(ty: &Type, kind: &str) -> bool {
    match &ty.kind {
        TypeKind::Own(inner) => mentions_cap_of(inner, kind),
        TypeKind::Borrow { inner, .. } => mentions_cap_of(inner, kind),
        TypeKind::Slice(inner) => mentions_cap_of(inner, kind),
        TypeKind::Tuple(items) => items.iter().any(|t| mentions_cap_of(t, kind)),
        TypeKind::Path { path, args } => {
            let head = path.segments.last().map(|s| s.name.as_str()).unwrap_or("");
            if head == "Cap" {
                return args.iter().any(|a| match a {
                    lattice_ast::surface::TypeArg::Type(t) => match &t.kind {
                        TypeKind::Path { path, args } => {
                            args.is_empty() && path.segments.last().is_some_and(|s| s.name == kind)
                        }
                        _ => false,
                    },
                    _ => false,
                });
            }
            args.iter().any(|a| match a {
                lattice_ast::surface::TypeArg::Type(t) => mentions_cap_of(t, kind),
                _ => false,
            })
        }
        TypeKind::Some(bound) | TypeKind::Any(bound) => {
            bound.args.iter().any(|a| match a {
                lattice_ast::surface::TypeArg::Type(t) => mentions_cap_of(t, kind),
                _ => false,
            }) || bound.fn_sugar.as_ref().is_some_and(|(args, ret)| {
                args.iter().any(|t| mentions_cap_of(t, kind))
                    || ret.as_ref().is_some_and(|t| mentions_cap_of(t, kind))
            })
        }
        TypeKind::Unit | TypeKind::Never => false,
    }
}

/// Decide whether a declaration must declare `eff`.
pub fn must_declare(entry: &ItemEntry, decl: &FnDecl) -> bool {
    if entry.vis.is_public() {
        return true;
    }
    entry.is_export || decl.is_stream || decl.chor.is_some()
}

/// Check the effect claim of one function, producing an `EffectCert`.
pub fn check_fn_effects(
    decl: &FnDecl,
    inferred: &EffectSet,
    reachable: &EffectSet,
    imports_ceiling: Option<&EffectSet>,
    must_declare_eff: bool,
    span: lattice_ast::Span,
) -> Result<Option<EffectCert>, Diagnostic> {
    let declared = match &decl.clauses.eff {
        Some(e) => EffectSet::of(e.caps.iter().map(|c| c.name.clone())),
        None => {
            if must_declare_eff && !inferred.is_empty() {
                return Err(Diagnostic::new(
                    ErrorCode::Capability,
                    span,
                    format!(
                        "public/async/export function must declare `eff(…)`; inferred {}",
                        inferred
                    ),
                )
                .with_subcode("CAP_MISSING"));
            }
            // private function: the inferred set becomes the internal ceiling
            inferred.clone()
        }
    };
    // The certificate is always re-checked by the TCB.
    let cert = EffectCert {
        declared: declared.clone(),
        used: inferred.clone(),
        reachable_caps: reachable.clone(),
        imports_ceiling: imports_ceiling.cloned(),
    };
    check_effect(&cert).map_err(|e| {
        let missing = declared.difference(reachable);
        Diagnostic::new(
            ErrorCode::Capability,
            span,
            if missing.is_empty() {
                format!("{e}")
            } else {
                format!(
                    "declared effect(s) {} have no reachable `&Cap` ({})",
                    missing.join(", "),
                    e
                )
            },
        )
        .with_subcode(if missing.is_empty() {
            "EFFECT_INCLUSION"
        } else {
            "CAP_MISSING"
        })
    })?;
    Ok(Some(cert))
}

/// Collect the declared effects of every top-level function (for inference).
pub fn callee_effects(items: &[Item]) -> std::collections::BTreeMap<String, Vec<String>> {
    let mut map = std::collections::BTreeMap::new();
    for item in items {
        if let ItemKind::Fn(f) = &item.kind {
            let eff = f
                .clauses
                .eff
                .as_ref()
                .map(|e| e.caps.iter().map(|c| c.name.clone()).collect())
                .unwrap_or_default();
            map.insert(f.name.name.clone(), eff);
        }
    }
    map
}

/// Effects declared by an `extern "C"` block (`cap = "…"` or `eff(…)`).
pub fn bind_effects(items: &[Item]) -> std::collections::BTreeMap<String, Vec<String>> {
    let mut map = std::collections::BTreeMap::new();
    for item in items {
        if let ItemKind::Extern(b) = &item.kind {
            // `#[bind(...)]` is written before `extern`, so it lands on the
            // item; `b.attrs` is the in-block spelling. Read both, as
            // `bind::collect_blocks` does — reading only `b.attrs` made the
            // cap attribution empty and CAP_DISCIPLINE unpassable.
            let caps: Vec<String> = item
                .attrs
                .iter()
                .chain(b.attrs.iter())
                .filter(|a| a.name() == "bind")
                .filter_map(|a| a.string_arg("cap").map(|s| s.to_string()))
                .collect();
            for f in &b.items {
                map.insert(f.name.name.clone(), caps.clone());
            }
        }
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_file;

    fn fn_of(src: &str) -> FnDecl {
        let file = parse_file(src);
        assert!(
            file.diagnostics.is_empty(),
            "{:?}",
            file.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        match file.items.into_iter().next().unwrap().kind {
            ItemKind::Fn(f) => f,
            _ => panic!("not a fn"),
        }
    }

    #[test]
    fn reachable_caps_come_from_parameters() {
        let f = fn_of("fn q(cap: &Cap[sql]) { }");
        let caps = reachable_caps(&f);
        assert!(caps.caps.contains("sql"));
    }

    #[test]
    fn stream_state_capability_is_reachable() {
        let f = fn_of(
            "stream fn q() -> bool state(net_cap: &Cap[net]) inv true eff(net) { yield true; }",
        );
        assert!(reachable_caps(&f).caps.contains("net"));
    }

    #[test]
    fn body_let_annotation_is_not_stream_state() {
        let f = fn_of("fn q() { let not_a_cap: &Cap[net] = x; }");
        assert!(!reachable_caps(&f).caps.contains("net"));
    }

    #[test]
    fn infer_effects_from_calls() {
        let f = fn_of("fn q(cap: &Cap[sql]) { let db = open(cap); use_it(db); }");
        let mut callees = std::collections::BTreeMap::new();
        callees.insert("open".to_string(), vec!["sql".to_string()]);
        let eff = infer_effects(&f, &callees, &std::collections::BTreeMap::new());
        assert!(eff.caps.contains("sql"));
    }

    #[test]
    fn missing_capability_token_is_rejected() {
        let f = fn_of("fn q() eff(sql) { }");
        let cert = check_fn_effects(
            &f,
            &EffectSet::of(["sql"]),
            &EffectSet::empty(),
            None,
            true,
            lattice_ast::Span::dummy(),
        );
        assert!(cert.is_err(), "eff(sql) without &Cap[sql] must reject");
    }

    /// §9: a `chor fn` gets `net` by EPP injection, so `eff(net)` needs no
    /// `&Cap[net]` parameter — while a plain function still does.
    #[test]
    fn a_chor_gets_net_by_epp_injection_only() {
        let chor =
            fn_of("chor fn t @nodes [a, b] (x@a: u64) -> (x: u64 @a) eff(net) { send x @a -> b; }");
        assert!(chor.chor.is_some(), "the fixture must parse as a chor fn");
        assert!(reachable_caps(&chor).caps.contains("net"));
        let cert = check_fn_effects(
            &chor,
            &EffectSet::of(["net"]),
            &reachable_caps(&chor),
            None,
            true,
            lattice_ast::Span::dummy(),
        );
        assert!(cert.is_ok(), "eff(net) at chor level is injected: {cert:?}");

        // The injection is scoped: an ordinary function is unchanged.
        let plain = fn_of("fn q() eff(net) { }");
        assert!(!reachable_caps(&plain).caps.contains("net"));
        let cert = check_fn_effects(
            &plain,
            &EffectSet::of(["net"]),
            &reachable_caps(&plain),
            None,
            true,
            lattice_ast::Span::dummy(),
        );
        assert!(cert.is_err(), "a plain fn still needs &Cap[net]");
    }

    #[test]
    fn declared_upper_bound_is_enforced() {
        let f = fn_of("fn q(cap: &Cap[sql]) eff() { }");
        let cert = check_fn_effects(
            &f,
            &EffectSet::of(["net"]),
            &reachable_caps(&f),
            None,
            true,
            lattice_ast::Span::dummy(),
        );
        assert!(
            cert.is_err(),
            "inferred effects exceed the declared ceiling"
        );
    }
}
