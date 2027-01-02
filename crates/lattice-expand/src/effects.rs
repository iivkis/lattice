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
        ExprKind::Fold { body, .. } | ExprKind::Step { body, .. } => {
            walk_body(body, callees, binds, caps)
        }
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
        ExprKind::MacroCall { name, tokens, .. } => {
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
/// alone: whether the function is a root and the resolved trait/impl tables.
/// (The 3.0.6 leak scan also consulted every callee's declared effects; the
/// elaboration model has no scan — see [`check_bind_elaboration`].)
pub struct ProvideContext<'a> {
    pub is_root: bool,
    pub types: &'a crate::types::TypeTable,
}

/// The `Cap[k]` elaboration of an expansion (`docs/TESTABILITY.md` §2,
/// SPEC §4.4): every root's `provides(k = P)` entries, collected into the
/// one instantiation map the expansion is checked and lowered under —
/// `Cap[k]` *is* `P` here, and the sys token type only where no root
/// provides the kind.
///
/// Collecting one map for the whole expansion is only the single-
/// instantiation path: `expand_module` reads per-root maps first
/// ([`root_elaborations`]) and instantiates once per distinct map when
/// roots genuinely diverge, so this collector's conflict survives only for
/// the within-root case (one clause naming a kind twice differently),
/// where it is `E3005/UNPROVIDED` and the kind elaborates to nothing (the
/// sys meaning) rather than to a winner chosen by declaration order.
fn provider_type(entry: &lattice_ast::surface::Provide) -> Type {
    Type::new(
        TypeKind::Path {
            path: entry.provider.clone(),
            args: Vec::new(),
        },
        entry.span,
    )
}

pub fn cap_elaborations(
    items: &[Item],
) -> (std::collections::BTreeMap<String, Type>, Vec<Diagnostic>) {
    fn walk(
        items: &[Item],
        map: &mut std::collections::BTreeMap<String, Type>,
        conflicted: &mut BTreeSet<String>,
        out: &mut Vec<Diagnostic>,
    ) {
        for item in items {
            match &item.kind {
                ItemKind::Fn(decl) => {
                    let root = decl.name.name == "main"
                        || item.has_attr("test")
                        || item.has_attr("export");
                    if !root {
                        continue;
                    }
                    for entry in &decl.clauses.provides {
                        let kind = entry.kind.name.clone();
                        if conflicted.contains(&kind) {
                            continue;
                        }
                        let provider = provider_type(entry);
                        match map.get(&kind) {
                            None => {
                                map.insert(kind, provider);
                            }
                            Some(existing) => {
                                if crate::types::type_key(existing)
                                    != crate::types::type_key(&provider)
                                {
                                    out.push(
                                        Diagnostic::new(
                                            ErrorCode::Capability,
                                            entry.span,
                                            format!(
                                                "roots elaborate `Cap[{kind}]` to both `{}` and `{}` within one expansion; one expansion is one instantiation, so the kind has no elaboration here",
                                                crate::types::type_key(existing),
                                                crate::types::type_key(&provider)
                                            ),
                                        )
                                        .with_subcode("UNPROVIDED"),
                                    );
                                    map.remove(&kind);
                                    conflicted.insert(kind);
                                }
                            }
                        }
                    }
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        walk(inner, map, conflicted, out);
                    }
                }
                _ => {}
            }
        }
    }
    let mut map = std::collections::BTreeMap::new();
    let mut conflicted = BTreeSet::new();
    let mut out = Vec::new();
    walk(items, &mut map, &mut conflicted, &mut out);
    (map, out)
}

/// One root's own elaboration (`docs/TESTABILITY.md` §2 rule 4, SPEC §4.4):
/// the qualified name of the root (`mod::name`, the name its Core function
/// is lowered under) and the map its `provides` clause selects. A root with
/// no clause elaborates to the empty map — the sys instantiation.
pub struct RootElaboration {
    pub root: String,
    pub map: std::collections::BTreeMap<String, Type>,
}

/// The per-root elaborations of an item list. Roots that elaborate the same
/// kind to different types are *not* a conflict here — each root keeps its
/// own map, and the caller instantiates the expansion once per distinct map
/// (`check.rs`). What is separated out is the within-root conflict (one
/// clause naming a kind twice with different providers): such a root has no
/// map of its own, and the caller falls back to [`cap_elaborations`], which
/// reports it and elaborates the kind to nothing.
pub fn root_elaborations(items: &[Item]) -> (Vec<RootElaboration>, Vec<Diagnostic>) {
    fn walk(
        items: &[Item],
        module: &mut Vec<String>,
        out: &mut Vec<RootElaboration>,
        conflicts: &mut Vec<Diagnostic>,
    ) {
        for item in items {
            match &item.kind {
                ItemKind::Fn(decl) => {
                    let root = decl.name.name == "main"
                        || item.has_attr("test")
                        || item.has_attr("export");
                    if !root {
                        continue;
                    }
                    let mut map = std::collections::BTreeMap::new();
                    for entry in &decl.clauses.provides {
                        let kind = entry.kind.name.clone();
                        let provider = provider_type(entry);
                        match map.get(&kind) {
                            Some(existing)
                                if crate::types::type_key(existing)
                                    != crate::types::type_key(&provider) =>
                            {
                                conflicts.push(
                                    Diagnostic::new(
                                        ErrorCode::Capability,
                                        entry.span,
                                        format!(
                                            "the root elaborates `Cap[{kind}]` twice, to `{}` and \
                                             `{}`; a clause names each kind once",
                                            crate::types::type_key(existing),
                                            crate::types::type_key(&provider)
                                        ),
                                    )
                                    .with_subcode("UNPROVIDED"),
                                );
                            }
                            _ => {
                                map.insert(kind, provider);
                            }
                        }
                    }
                    let name = if module.is_empty() {
                        decl.name.name.clone()
                    } else {
                        format!("{}::{}", module.join("::"), decl.name.name)
                    };
                    out.push(RootElaboration { root: name, map });
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        module.push(m.name.name.clone());
                        walk(inner, module, out, conflicts);
                        module.pop();
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    let mut conflicts = Vec::new();
    walk(items, &mut Vec::new(), &mut out, &mut conflicts);
    (out, conflicts)
}

/// A stable rendering of one instantiation map, for grouping and ordering
/// roots by the map they select: `kind=type;kind=type`, kinds sorted (the
/// map is a `BTreeMap`). The empty map renders empty — the sys instantiation.
pub fn elaboration_key(map: &std::collections::BTreeMap<String, Type>) -> String {
    map.iter()
        .map(|(kind, provider)| format!("{kind}={}", crate::types::type_key(provider)))
        .collect::<Vec<_>>()
        .join(";")
}

/// A `#[bind(cap = "k")]` primitive needs a reachable `&Cap[k]` in
/// **sys-elaboration** (SPEC §7.2): in an expansion that elaborates
/// `Cap[k]` to a provider type there is no sys borrowing of the kind
/// anywhere — the provider value is the only `&Cap[k]` there is — so
/// calling the primitive is `E3005/CAP_MISSING` at the call site. This
/// check is what makes "reach the world around the provider"
/// unrepresentable (`docs/TESTABILITY.md` §2 rule 2): the old syntactic
/// leak scan over the root body is gone, and the door is closed where
/// the primitive is touched, in whatever function touches it.
pub fn check_bind_elaboration(
    decl: &FnDecl,
    elaborated: &std::collections::BTreeMap<String, Type>,
    binds: &std::collections::BTreeMap<String, Vec<String>>,
    out: &mut Vec<Diagnostic>,
) {
    if elaborated.is_empty() {
        return;
    }
    crate::walk::visit_block(&decl.body, &mut |expr| {
        let ExprKind::Call { callee, .. } = &expr.kind else {
            return;
        };
        let ExprKind::Path { path, .. } = &callee.kind else {
            return;
        };
        let Some(name) = path.segments.last() else {
            return;
        };
        let Some(caps) = binds.get(&name.name) else {
            return;
        };
        for cap in caps {
            if let Some(provider) = elaborated.get(cap) {
                out.push(
                    Diagnostic::new(
                        ErrorCode::Capability,
                        expr.span,
                        format!(
                            "`{}` is a #[bind(cap = \"{cap}\")] primitive and needs `&Cap[{cap}]` in sys-elaboration, but this expansion elaborates `Cap[{cap}]` to `{}`; a bind cannot be reached through a provider value",
                            name.name,
                            crate::types::type_key(provider)
                        ),
                    )
                    .with_subcode("CAP_MISSING"),
                );
            }
        }
    });
}

/// `provides` (`docs/TESTABILITY.md` §2): the clause is a *type selector*
/// for the root's instantiation — `Cap[k]` elaborates to the named
/// provider type for the whole expansion (see [`cap_elaborations`]) — so
/// it no longer lifts a token requirement and needs no policing scan:
/// the provider value satisfies `&Cap[k]`-shaped parameters by
/// elaboration, the bind door is closed by
/// [`check_bind_elaboration`], and a root that also takes `&Cap[k]` is
/// refused below because entry injection supplies only the sys value.
/// Four rejections, all `E3005`:
///
/// - `PROVIDES_SCOPE` — the clause is not on a root. A provider is a fact about
///   the entry, not about a call: a non-root that could name one would be a
///   second way to obtain a capability.
/// - `PROVIDES_UNUSED` — the kind is not in the function's own `eff`. The clause
///   would serve nothing.
/// - `UNPROVIDED` — no trait is marked `#[provider(k)]`, the named type does not
///   implement it, the trait itself asks for `&Cap[k]` (a provider with the
///   token it provides could reach the real world), or the root takes
///   `&Cap[k]` itself (the provider value is built by the root, not
///   injected).
pub fn check_provides(decl: &FnDecl, ctx: &ProvideContext, out: &mut Vec<Diagnostic>) {
    if decl.clauses.provides.is_empty() {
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
        let provider = entry
            .provider
            .segments
            .last()
            .map(|s| s.name.clone())
            .unwrap_or_default();
        if !ctx
            .types
            .trait_impls
            .contains(&(trait_name.clone(), provider.clone()))
        {
            out.push(
                Diagnostic::new(
                    ErrorCode::Capability,
                    entry.span,
                    format!(
                        "`{provider}` does not implement `{trait_name}`, the provider trait of `{kind}`"
                    ),
                )
                .with_subcode("UNPROVIDED"),
            );
            continue;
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
        }
        // The provider value is built by the root and passed explicitly;
        // entry injection supplies only the sys-elaborated token, so a
        // root that provides `kind` may not also take `&Cap[kind]` — in
        // this instantiation that parameter would elaborate to the
        // provider type, which nothing at entry can construct.
        for p in &decl.params {
            if let ParamKind::Named { ty, .. } = &p.kind {
                if mentions_cap_of(ty, kind) {
                    out.push(
                        Diagnostic::new(
                            ErrorCode::Capability,
                            entry.span,
                            format!(
                                "`{}` provides `{kind}` but also takes `&Cap[{kind}]`; the provider value is built by the root and passed explicitly, and entry supplies only the sys-elaborated token",
                                decl.name.name
                            ),
                        )
                        .with_subcode("UNPROVIDED"),
                    );
                }
            }
        }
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
        TypeKind::Impl(bounds) => bounds.iter().any(|b| {
            b.args.iter().any(|a| match a {
                lattice_ast::surface::TypeArg::Type(t) => mentions_cap_of(t, kind),
                _ => false,
            })
        }),
        TypeKind::Exists { ty, body, .. } => {
            mentions_cap_of(ty, kind) || mentions_cap_of(body, kind)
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

/// Path-call edges between top-level functions, resolved exactly as
/// [`infer_effects`] resolves callees (last segment of a `Path` callee, bare
/// names), by running the inference walk with an identity callee map
/// (`name ↦ [name]`) and reading the collected names back as edges. The
/// traversal is therefore the certificate walker's own — conservative
/// macro-token scan included — and the kind strings the walk inserts by
/// itself (`stdio` for `print!`) drop out against the function-name filter.
pub fn call_edges(
    items: &[Item],
) -> std::collections::BTreeMap<String, std::collections::BTreeSet<String>> {
    use std::collections::{BTreeMap, BTreeSet};
    let mut identity: BTreeMap<String, Vec<String>> = BTreeMap::new();
    for item in items {
        if let ItemKind::Fn(f) = &item.kind {
            identity.insert(f.name.name.clone(), vec![f.name.name.clone()]);
        }
    }
    let binds: BTreeMap<String, Vec<String>> = BTreeMap::new();
    let mut edges: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for item in items {
        if let ItemKind::Fn(f) = &item.kind {
            let got = infer_effects(f, &identity, &binds);
            edges
                .entry(f.name.name.clone())
                .or_default()
                .extend(got.caps.into_iter().filter(|c| identity.contains_key(c)));
        }
    }
    edges
}

/// `profile = strict` for test roots (`docs/TESTABILITY.md` §2 rule 6): a
/// `#[test]` root whose reachable effect set — its own effects and those of
/// everything it calls, transitively — contains a kind its `provides` clause
/// does not name is rejected with `E3005/UNPROVIDED`, the elaboration's own
/// refusal. `effects` is the per-function declared-or-inferred set the
/// effects loop stored on the expansion; reachability follows [`call_edges`],
/// the certificate walker's bare-name path-call model. Under `standard` the
/// sys instantiation of a test is an announced choice (an integration test),
/// so the caller runs this only for `strict`.
pub fn strict_test_diagnostics(
    flat: &[(Vec<String>, Item)],
    effects: &std::collections::BTreeMap<String, Vec<String>>,
    edges: &std::collections::BTreeMap<String, std::collections::BTreeSet<String>>,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    for (module, item) in flat {
        let ItemKind::Fn(decl) = &item.kind else {
            continue;
        };
        if !item.has_attr("test") {
            continue;
        }
        let bare = decl.name.name.clone();
        let mut seen: std::collections::BTreeSet<String> = [bare.clone()].into_iter().collect();
        let mut kinds: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let mut worklist = vec![bare.clone()];
        while let Some(name) = worklist.pop() {
            if let Some(cs) = effects.get(&name) {
                kinds.extend(cs.iter().cloned());
            }
            if let Some(next) = edges.get(&name) {
                for n in next {
                    if seen.insert(n.clone()) {
                        worklist.push(n.clone());
                    }
                }
            }
        }
        let provided = provided_kinds(decl);
        let qualified = if module.is_empty() {
            bare.clone()
        } else {
            format!("{}::{bare}", module.join("::"))
        };
        for kind in kinds.difference(&provided.caps) {
            out.push(
                Diagnostic::new(
                    ErrorCode::Capability,
                    decl.span,
                    format!(
                        "test `{qualified}` reaches effect `{kind}` without a provider: \
                         the strict profile requires the test root to provide every kind \
                         it reaches (`provides({kind} = …)`)"
                    ),
                )
                .with_subcode("UNPROVIDED"),
            );
        }
    }
    out
}

/// Effects declared by an `extern "C"` block (`cap = "…"` or `eff(…)`).
pub fn bind_effects(items: &[Item]) -> std::collections::BTreeMap<String, Vec<String>> {
    fn walk(items: &[Item], map: &mut std::collections::BTreeMap<String, Vec<String>>) {
        for item in items {
            match &item.kind {
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        walk(inner, map);
                    }
                }
                ItemKind::Extern(_) => collect(item, map),
                _ => {}
            }
        }
    }
    fn collect(item: &Item, map: &mut std::collections::BTreeMap<String, Vec<String>>) {
        if let ItemKind::Extern(b) = &item.kind {
            // `#[bind]` may sit on the item or on the block; read both attr
            // sources, the same chain `bind::block_of` validates (D-105).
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
    let mut map = std::collections::BTreeMap::new();
    walk(items, &mut map);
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
