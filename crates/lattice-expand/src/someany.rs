//! `some`/`any` in type position (`docs/design/TYPES.md` §A, D-118):
//! abstraction without `dyn`.
//!
//! * `some T` in an argument is a *hidden type parameter* bounded by
//!   `T`: syntax over the monomorphisation the language already has
//!   (`[S: Reader]` written out). This pass runs right after alias
//!   expansion and before the type table (step 2b′ in `check.rs`), so
//!   everything downstream — signatures, lowering, monomorphisation,
//!   cost and effect checking — sees the explicit generic it always
//!   understood, and `some` costs exactly what the explicit parameter
//!   costs.
//! * `some T` in result position is the same hidden parameter solved
//!   from the body during lowering (return-position opaque): the
//!   concrete type is the one every return path produces, checked
//!   against the bound there, and substituted by monomorphisation
//!   (`Lowerer::solve_some_return`).
//! * `any T` is the closed existential over the program's
//!   implementations of `T` (D-118 step 4); until it lands, every
//!   remaining position refuses with the step named.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    FnDecl, GenericParam, Ident, ImplItem, Item, ItemKind, Param, ParamKind, Path, RetTy,
    TraitItem, Type, TypeKind,
};
use lattice_ast::Span;
use std::collections::BTreeSet;

/// Desugar `some` arguments and results and refuse the positions that
/// do not have semantics yet. Runs on the expanded items, recursively
/// into modules. Hidden names are unique across the whole program
/// (`__some0`, `__some1`, … in declaration order): monomorphisation
/// substitutes a solved result name wherever it occurs, and two
/// functions' hidden parameters must never share a key.
pub fn desugar(items: &mut [Item], diags: &mut Vec<Diagnostic>) {
    let mut counter = 0usize;
    for item in items {
        walk_item(item, &mut counter, diags);
    }
}

fn fresh_name(taken: &mut BTreeSet<String>, counter: &mut usize, span: Span) -> Ident {
    loop {
        let candidate = format!("__some{counter}");
        *counter += 1;
        if taken.insert(candidate.clone()) {
            return Ident::new(&candidate, span);
        }
    }
}

fn walk_item(item: &mut Item, counter: &mut usize, diags: &mut Vec<Diagnostic>) {
    match &mut item.kind {
        ItemKind::Mod(m) => {
            if let Some(inner) = &mut m.items {
                for item in inner {
                    walk_item(item, counter, diags);
                }
            }
        }
        ItemKind::Fn(f) => desugar_fn(f, counter, diags),
        ItemKind::Trait(t) => {
            for it in &mut t.items {
                match it {
                    TraitItem::Fn(sig) => {
                        scan_sig(Some(&sig.params), sig.ret.as_ref(), "a trait method", diags);
                    }
                    TraitItem::AssocType { default, .. } => {
                        if let Some(ty) = default {
                            scan_type(ty, "an associated-type default", diags);
                        }
                    }
                    TraitItem::Const(c) => scan_type(&c.ty, "a trait constant", diags),
                    TraitItem::Lemma(l) => {
                        for p in &l.params {
                            if let Some(ty) = p.ty() {
                                scan_type(ty, "a lemma parameter", diags);
                            }
                        }
                    }
                }
            }
        }
        ItemKind::Impl(imp) => {
            for it in &mut imp.items {
                match it {
                    ImplItem::Fn(f) => desugar_fn(f, counter, diags),
                    ImplItem::Const(c) => scan_type(&c.ty, "an impl constant", diags),
                    ImplItem::AssocTypeDef { ty, .. } => {
                        scan_type(ty, "an associated-type definition", diags);
                    }
                }
            }
        }
        ItemKind::Lemma(l) => {
            for p in &l.params {
                if let Some(ty) = p.ty() {
                    scan_type(ty, "a lemma parameter", diags);
                }
            }
        }
        ItemKind::Extern(blk) => {
            for f in &mut blk.items {
                scan_sig(Some(&f.params), f.ret.as_ref(), "a `bind` signature", diags);
            }
        }
        ItemKind::Const(c) => scan_type(&c.ty, "a constant", diags),
        ItemKind::TypeAlias(a) => scan_type(&a.ty, "a `type` alias", diags),
        ItemKind::Struct(s) => {
            for field in &mut s.fields {
                scan_type(&field.ty, "a struct field", diags);
            }
        }
        ItemKind::Enum(e) => {
            for v in &mut e.variants {
                for ty in &mut v.payload {
                    scan_type(ty, "an enum payload", diags);
                }
                for field in &mut v.fields {
                    scan_type(&field.ty, "an enum field", diags);
                }
            }
        }
        _ => {}
    }
}

/// One free (or impl) function: desugar `some` arguments, refuse the rest.
fn desugar_fn(f: &mut FnDecl, counter: &mut usize, diags: &mut Vec<Diagnostic>) {
    let stream_or_chor = f.is_stream || f.chor.is_some();
    if stream_or_chor {
        let where_ = if f.is_stream {
            "a `stream fn`"
        } else {
            "a `chor fn`"
        };
        scan_sig(Some(&f.params), f.ret.as_ref(), where_, diags);
        for p in &f.state {
            if let Some(ty) = p.ty() {
                scan_type(ty, "stream state", diags);
            }
        }
        return;
    }
    let mut taken: BTreeSet<String> = f.generics.params.iter().map(|g| g.name()).collect();
    for p in &f.params {
        if let ParamKind::Named { name, .. } = &p.kind {
            taken.insert(name.name.clone());
        }
    }
    let mut hidden: Vec<GenericParam> = Vec::new();
    for p in &mut f.params {
        if let Some(g) = desugar_param(p, &mut taken, counter, diags) {
            hidden.push(g);
        }
    }
    // Result position: a single-component `some T` result desugars to
    // the same hidden parameter, solved from the body during lowering
    // (`Lowerer::solve_some_return`, D-118 step 3). Anything wider —
    // several components, or `some` nested inside one — still refuses.
    let mut ret_done = false;
    if let Some(ret) = &mut f.ret {
        if ret.components.len() == 1 {
            let core = peel_core_mut(&mut ret.components[0].ty);
            if let TypeKind::Some(bound) = &core.kind {
                let bound = bound.clone();
                let span = core.span;
                let name = fresh_name(&mut taken, counter, span);
                hidden.push(GenericParam::Type(name.clone(), vec![bound]));
                *core = Type::new(
                    TypeKind::Path {
                        path: Path::new(vec![name], span),
                        args: vec![],
                    },
                    span,
                );
                ret_done = true;
            }
        }
    }
    f.generics.params.extend(hidden);
    if !ret_done {
        if let Some(ret) = &f.ret {
            scan_ret(ret, diags);
        }
    }
}

/// Rewrite one `some` argument in place and hand back the hidden
/// generic parameter it stands for (`None` when the parameter was
/// already explicit, or refused).
fn desugar_param(
    p: &mut Param,
    taken: &mut BTreeSet<String>,
    counter: &mut usize,
    diags: &mut Vec<Diagnostic>,
) -> Option<GenericParam> {
    let ParamKind::Named { ty, .. } = &mut p.kind else {
        return None;
    };
    let core = peel_core_mut(ty);
    match &core.kind {
        TypeKind::Some(bound) => {
            let bound = bound.clone();
            let span = core.span;
            let name = fresh_name(taken, counter, span).name;
            *core = Type::new(
                TypeKind::Path {
                    path: Path::new(vec![Ident::new(&name, span)], span),
                    args: vec![],
                },
                span,
            );
            return Some(GenericParam::Type(Ident::new(&name, span), vec![bound]));
        }
        TypeKind::Any(_) => {
            diags.push(interim_diag(core.span, "`any`", "an argument"));
        }
        _ => {
            if let Some((word, span)) = find_some_any(ty) {
                diags.push(
                    Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!(
                            "`{word}` nested inside a larger type is not a hidden parameter \
                         (D-118): only a whole parameter type — under `own`, `&` or \
                         `&mut` — carries the hidden parameter; name it with an \
                         explicit generic instead"
                        ),
                    )
                    .with_subcode("TYPE_MISMATCH"),
                );
            }
        }
    }
    None
}

fn scan_ret(ret: &RetTy, diags: &mut Vec<Diagnostic>) {
    for c in &ret.components {
        scan_type(&c.ty, "a result", diags);
    }
}

fn scan_sig(
    params: Option<&[Param]>,
    ret: Option<&RetTy>,
    where_: &str,
    diags: &mut Vec<Diagnostic>,
) {
    if let Some(params) = params {
        for p in params {
            if let Some(ty) = p.ty() {
                scan_type(ty, &format!("a {where_} parameter"), diags);
            }
        }
    }
    if let Some(ret) = ret {
        scan_ret(ret, diags);
    }
}

/// Refuse a `some`/`any` that has no semantics in this position yet.
/// The message names the landing step so the refusal reads as a debt
/// with an owner, not as a mystery.
fn scan_type(ty: &Type, where_: &str, diags: &mut Vec<Diagnostic>) {
    if let Some((word, span)) = find_some_any(ty) {
        diags.push(interim_diag_at(span, word, where_));
    }
}

fn interim_diag(span: Span, word: &str, where_: &str) -> Diagnostic {
    interim_diag_at(span, word.trim_matches('`'), where_)
}

fn interim_diag_at(span: Span, word: &str, where_: &str) -> Diagnostic {
    let what = if word == "any" {
        "the closed existential over the program's implementations of the trait \
         (`OPEN_SET` on an open set) lands in D-118 step 4 (`docs/design/TYPES.md` §A)"
    } else {
        "the body-solved hidden result parameter lands in D-118 step 3 \
         (`docs/design/TYPES.md` §A)"
    };
    Diagnostic::new(
        ErrorCode::Type,
        span,
        format!(
            "`{word}` in {where_} has no semantics in this build yet (D-118): {what}; \
             use an explicit generic parameter, which is what `some` desugars to"
        ),
    )
    .with_subcode("TYPE_MISMATCH")
}

/// The outermost `some`/`any` inside `ty`, under modes, tuples and
/// generic arguments — the first one a reader would point at.
fn find_some_any(ty: &Type) -> Option<(&'static str, Span)> {
    match &ty.kind {
        TypeKind::Some(_) => Some(("some", ty.span)),
        TypeKind::Any(_) => Some(("any", ty.span)),
        TypeKind::Own(inner) | TypeKind::Slice(inner) => find_some_any(inner),
        TypeKind::Borrow { inner, .. } => find_some_any(inner),
        TypeKind::Tuple(ts) => ts.iter().find_map(find_some_any),
        TypeKind::Path { args, .. } => args.iter().find_map(|a| match a {
            lattice_ast::surface::TypeArg::Type(t) => find_some_any(t),
            _ => None,
        }),
        _ => None,
    }
}

/// Strip `own`/`&`/`&mut` wrappers to the type they carry: `&some T`
/// hides the same parameter as `some T`, borrowed.
fn peel_core_mut(ty: &mut Type) -> &mut Type {
    if matches!(ty.kind, TypeKind::Own(_) | TypeKind::Borrow { .. }) {
        let inner = match &mut ty.kind {
            TypeKind::Own(inner) => inner,
            TypeKind::Borrow { inner, .. } => inner,
            _ => unreachable!("the matches! above"),
        };
        return peel_core_mut(inner);
    }
    ty
}
