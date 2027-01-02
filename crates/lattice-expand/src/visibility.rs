//! The package boundary is a visibility boundary (SPEC §1.3.1, §3.2).
//!
//! §1.3.1 calls a module boundary the trust boundary: "visibility is
//! `pub`/`pub(crate)`/`pub(mod)`; module boundaries are the trust boundary". A
//! dependency is a package the root did not write, so the only surface it offers
//! is its `pub` items — an item that is `pub(crate)` inside a dependency is
//! visible to that dependency's own modules and to nothing else, and a private
//! item is visible to its own module. That is the rule enforced here.
//!
//! **Why this pass exists in this shape.** The general §3.2 rule is not enforced
//! anywhere (`DEVIATIONS.md` D-103): `lattice_core::check_visibility` is computed
//! and called by no gate, so a private item of a neighbour `mod` is already
//! reachable by its qualified path. Turning that on everywhere is a separate
//! decision — it needs a real crate identity (`pub(crate)` in a `mod` written in
//! the same file belongs to the same crate, while "first path segment" says
//! otherwise) and an audit of the spliced `stdlib` items. What is *not* ambiguous
//! is the package boundary: the root and a dependency are different packages by
//! construction, and there `pub` is the whole surface. So this pass is scoped to
//! the modules that came from packages (`ExpandConfig::externs`), and it says so
//! in its diagnostic, instead of claiming §3.2 as a whole.
//!
//! **What it checks.** Every path expression whose first segment is one of the
//! external modules, and that resolves to an item of that package, must resolve
//! to a `pub` item. A path that does not resolve is left alone: this pass is not
//! a name resolver, and a stronger claim would need one.

use crate::name::{self, ModuleTree};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    Block, Bound, Clauses, ExprKind, ImplItem, Item, ItemKind, Param, ParamKind, Path, RetTy,
    TraitItem, TypeArg, TypeKind, Vis,
};

/// `externs` are the module paths that came from packages (`[["h"]]` for
/// `use "github.com/acme/httpie" as h;` at the root, `[["a", "b"]]` for one
/// inside a module `a`). Each entry is a full module path, so a nested import is
/// matched by its own prefix.
pub fn check(
    items: &[(Vec<String>, Item)],
    tree: &ModuleTree,
    externs: &[Vec<String>],
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    if externs.is_empty() {
        return out;
    }
    for (module, item) in items {
        let mut visit = |sight: Sight| {
            match sight {
                Sight::Path(path, span) => report(path, span, module, tree, externs, &mut out),
                Sight::Expr(e) => match &e.kind {
                    ExprKind::Path { path, .. } => {
                        report(path, e.span, module, tree, externs, &mut out)
                    }
                    // `h::Hidden { x: 1 }` names a type of the dependency the
                    // same way a call names a function.
                    ExprKind::StructLit { path, .. } => {
                        report(path, e.span, module, tree, externs, &mut out)
                    }
                    _ => {}
                },
            }
        };
        walk_item(item, &mut visit);
    }
    out
}

/// Report `path`, named from inside `module`, if it crosses into a package and
/// ends on something that is not `pub` there.
fn report(
    path: &Path,
    span: lattice_ast::span::Span,
    module: &[String],
    tree: &ModuleTree,
    externs: &[Vec<String>],
    out: &mut Vec<Diagnostic>,
) {
    let segs: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
    if segs.len() < 2 {
        return;
    }
    // The external module this path starts with, if any: the root's `h::f`
    // starts with `h`; `a::b::f` inside module `a` starts with `b`, which is
    // `["a", "b"]` once qualified.
    let Some(owner) = extern_of(&segs, module, externs) else {
        return;
    };
    // Code written inside the package is not this pass's business: the
    // package's own modules see each other by §3.2 `pub(mod)` rules, and the
    // dependency certifies its own code (D-103 keeps that open in general; it is
    // not a boundary *crossing*).
    if module.starts_with(&owner) {
        return;
    }
    let Some((item_module, entry)) = resolve(tree, &segs, module, &owner) else {
        return; // not an item this pass can speak about
    };
    if entry.vis == Vis::Pub {
        return;
    }
    let vis = match entry.vis {
        Vis::Private => "private",
        Vis::PubCrate => "`pub(crate)`",
        Vis::PubMod => "`pub(mod)`",
        Vis::Pub => "`pub`",
    };
    let at = if item_module.is_empty() {
        entry.name.clone()
    } else {
        format!("{}::{}", item_module.join("::"), entry.name)
    };
    out.push(
        Diagnostic::new(
            ErrorCode::Name,
            span,
            format!(
                "`{at}` is {vis} in a dependency and is not part of its public surface: \
                 a package is reachable only through its `pub` items (SPEC §1.3.1, §3.2)"
            ),
        )
        .with_subcode("NOT_VISIBLE"),
    );
}

/// The external module path a path expression starts with, qualified against the
/// module the expression is written in.
fn extern_of(segs: &[String], module: &[String], externs: &[Vec<String>]) -> Option<Vec<String>> {
    let absolute: Vec<String> = segs[..segs.len() - 1].to_vec();
    let mut relative = module.to_vec();
    relative.extend(absolute.iter().cloned());
    for candidate in [absolute, relative] {
        if let Some(e) = externs
            .iter()
            .find(|e| candidate.len() >= e.len() && candidate.starts_with(e))
        {
            return Some(e.clone());
        }
    }
    None
}

/// The item `segs` names, as `(its module, its entry)`: relative to `module`
/// first (a call from inside a module), then absolute (a call from the root).
fn resolve<'a>(
    tree: &'a ModuleTree,
    segs: &[String],
    module: &[String],
    owner: &[String],
) -> Option<(Vec<String>, &'a name::ItemEntry)> {
    let (name, mods) = segs.split_last()?;
    let mut relative = module.to_vec();
    relative.extend(mods.iter().cloned());
    for prefix in [relative, mods.to_vec()] {
        if !prefix.starts_with(owner) {
            continue;
        }
        if let Some(entry) = tree.find(&prefix, name) {
            return Some((prefix, entry));
        }
    }
    None
}

/// One thing worth looking at: a path written in a type position, or an
/// expression. Both can cross the package boundary, and they are reported by the
/// same rule, so the walker hands out one kind of sighting.
pub(crate) enum Sight<'a> {
    Path(&'a Path, lattice_ast::span::Span),
    Expr(&'a lattice_ast::surface::Expr),
}

/// Walk an item: every place a name can be written — signatures, field and
/// variant types, alias targets, `impl` headers, bounds, clause expressions and
/// bodies. The forms that carry no name (`Lemma` bodies, associated types) are
/// skipped by kind, and a new `ItemKind` is a compile error here rather than a
/// silent skip.
fn walk_item(item: &Item, f: &mut dyn FnMut(Sight)) {
    match &item.kind {
        ItemKind::Use(_) | ItemKind::Syntax(_) | ItemKind::Macro(_) => {}
        ItemKind::MacroInvoke { .. } => {}
        ItemKind::Mod(m) => {
            if let Some(inner) = &m.items {
                for member in inner {
                    walk_item(member, f);
                }
            }
        }
        ItemKind::Fn(func) => {
            walk_params(&func.params, f);
            walk_params(&func.state, f);
            walk_ret(&func.ret, f);
            walk_clauses(&func.clauses, f);
            walk_block(&func.body, f);
        }
        ItemKind::Const(c) => {
            walk_type(&c.ty, f);
            f(Sight::Expr(&c.value));
        }
        ItemKind::TypeAlias(a) => walk_type(&a.ty, f),
        ItemKind::Struct(s) => {
            for field in &s.fields {
                walk_type(&field.ty, f);
            }
        }
        ItemKind::Field(fd) => {
            for column in &fd.columns {
                walk_type(&column.ty, f);
            }
            if let lattice_ast::surface::FieldEdge::Fixed(v) = &fd.edge {
                f(Sight::Expr(v));
            }
        }
        ItemKind::Enum(e) => {
            for variant in &e.variants {
                for ty in &variant.payload {
                    walk_type(ty, f);
                }
                for field in &variant.fields {
                    walk_type(&field.ty, f);
                }
            }
        }
        ItemKind::Opaque(o) => {
            if let Some(repr) = &o.repr {
                walk_type(repr, f);
            }
        }
        ItemKind::Trait(t) => {
            for bound in &t.supertraits {
                walk_bound(bound, f);
            }
            for member in &t.items {
                match member {
                    TraitItem::Fn(sig) => {
                        walk_params(&sig.params, f);
                        walk_ret(&sig.ret, f);
                        walk_clauses(&sig.clauses, f);
                        if let Some(body) = &sig.body {
                            walk_block(body, f);
                        }
                    }
                    TraitItem::Const(c) => {
                        walk_type(&c.ty, f);
                        f(Sight::Expr(&c.value));
                    }
                    TraitItem::AssocType { default, .. } => {
                        if let Some(ty) = default {
                            walk_type(ty, f);
                        }
                    }
                    TraitItem::Lemma(_) => {}
                }
            }
        }
        ItemKind::Impl(imp) => {
            walk_type(&imp.self_ty, f);
            if let Some((path, args, span)) = &imp.trait_ref {
                f(Sight::Path(path, *span));
                walk_args(args, f);
            }
            for member in &imp.items {
                match member {
                    ImplItem::Fn(method) => {
                        walk_params(&method.params, f);
                        walk_ret(&method.ret, f);
                        walk_clauses(&method.clauses, f);
                        walk_block(&method.body, f);
                    }
                    ImplItem::Const(c) => {
                        walk_type(&c.ty, f);
                        f(Sight::Expr(&c.value));
                    }
                    ImplItem::AssocTypeDef { ty, .. } => walk_type(ty, f),
                }
            }
        }
        ItemKind::Lemma(l) => {
            walk_params(&l.params, f);
            for e in l.requires.iter().chain(l.ensures.iter()) {
                f(Sight::Expr(e));
            }
        }
        ItemKind::Extern(block) => {
            for func in &block.items {
                walk_params(&func.params, f);
                walk_ret(&func.ret, f);
                walk_clauses(&func.clauses, f);
            }
        }
    }
}

fn walk_params(params: &[Param], f: &mut dyn FnMut(Sight)) {
    for p in params {
        if let ParamKind::Named { ty, .. } = &p.kind {
            walk_type(ty, f);
        }
    }
}

fn walk_ret(ret: &Option<RetTy>, f: &mut dyn FnMut(Sight)) {
    if let Some(ret) = ret {
        for named in &ret.components {
            walk_type(&named.ty, f);
        }
    }
}

fn walk_clauses(c: &Clauses, f: &mut dyn FnMut(Sight)) {
    for e in c.requires.iter().chain(c.ensures.iter()) {
        f(Sight::Expr(e));
    }
    for bound in &c.cost {
        f(Sight::Expr(&bound.expr));
    }
    if let Some((expr, _)) = &c.meas {
        f(Sight::Expr(expr));
    }
}

fn walk_bound(bound: &Bound, f: &mut dyn FnMut(Sight)) {
    f(Sight::Path(&bound.path, lattice_ast::span::Span::dummy()));
    walk_args(&bound.args, f);
    if let Some((params, ret)) = &bound.fn_sugar {
        for ty in params {
            walk_type(ty, f);
        }
        if let Some(ret) = ret {
            walk_type(ret, f);
        }
    }
}

fn walk_type(t: &lattice_ast::surface::Type, f: &mut dyn FnMut(Sight)) {
    match &t.kind {
        TypeKind::Own(inner) | TypeKind::Slice(inner) => walk_type(inner, f),
        TypeKind::Borrow { inner, .. } => walk_type(inner, f),
        TypeKind::Path { path, args } => {
            f(Sight::Path(path, t.span));
            walk_args(args, f);
        }
        TypeKind::Tuple(ts) => {
            for ty in ts {
                walk_type(ty, f);
            }
        }
        TypeKind::Impl(bounds) => {
            for bound in bounds {
                walk_bound(bound, f);
            }
        }
        TypeKind::Exists { ty, body, .. } => {
            walk_type(ty, f);
            walk_type(body, f);
        }
        TypeKind::Unit | TypeKind::Never => {}
    }
}

fn walk_args(args: &[TypeArg], f: &mut dyn FnMut(Sight)) {
    for arg in args {
        match arg {
            TypeArg::Type(t) => walk_type(t, f),
            TypeArg::Const(e) => f(Sight::Expr(e)),
            TypeArg::Lifetime(_) => {}
            TypeArg::Range(lo, hi) => {
                f(Sight::Expr(lo));
                if let Some(hi) = hi {
                    f(Sight::Expr(hi));
                }
            }
        }
    }
}

/// `gates::walk_block` is the crate's expression walker; it is reused rather
/// than copied so a new expression form is visited here by construction.
fn walk_block(b: &Block, f: &mut dyn FnMut(Sight)) {
    let mut visit = |e: &lattice_ast::surface::Expr| f(Sight::Expr(e));
    crate::gates::walk_block(b, &mut visit);
}
