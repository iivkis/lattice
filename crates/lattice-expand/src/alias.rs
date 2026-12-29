//! `type` aliases: a name for a type, expanded before anything looks at types.
//!
//! `docs/TYPES.md` §3 B states the promise this module implements: an alias
//! *names* a type rather than hiding it, so `` — the program that writes
//! `OptionU64` and the program that writes `Option[u64]` are one program, with
//! one Core and one `#H`. That is what makes `lat format --types` allowed to
//! introduce a name at all, and it is only true if the expansion happens before
//! the type table, the lowering and the content hash — not inside one of them.
//!
//! The pass is deliberately literal:
//!
//! * only aliases **declared in scope** are expanded: an imported alias would
//!   need the import resolved, and resolving the wrong one would silently change
//!   a program;
//! * only aliases **without parameters** and uses **without arguments** are
//!   expanded: a generic alias needs substitution, and this pass does not guess;
//! * the use keeps its own span, so a diagnostic still points at the text the
//!   programmer wrote.

use lattice_ast::surface::{
    Bound, Item, ItemKind, NamedType, Param, ParamKind, RetTy, TraitItem, Type, TypeArg, TypeKind,
};
use std::collections::BTreeMap;

/// Expand every in-scope `type` alias use in `items`, recursively into modules.
pub fn expand(items: &mut [Item]) {
    let inherited = BTreeMap::new();
    expand_scope(items, &inherited);
}

fn expand_scope(items: &mut [Item], inherited: &BTreeMap<String, Type>) {
    let mut aliases = inherited.clone();
    collect_aliases(items, &mut aliases);
    resolve_aliases(&mut aliases);
    for item in items.iter_mut() {
        match &mut item.kind {
            ItemKind::Fn(f) => fn_types(f, &aliases),
            ItemKind::Const(c) => dealias(&mut c.ty, &aliases),
            ItemKind::TypeAlias(a) => dealias(&mut a.ty, &aliases),
            ItemKind::Struct(s) => {
                for field in &mut s.fields {
                    dealias(&mut field.ty, &aliases);
                }
            }
            ItemKind::Enum(e) => {
                for variant in &mut e.variants {
                    for ty in &mut variant.payload {
                        dealias(ty, &aliases);
                    }
                    for field in &mut variant.fields {
                        dealias(&mut field.ty, &aliases);
                    }
                }
            }
            ItemKind::Trait(t) => {
                for it in &mut t.items {
                    match it {
                        TraitItem::Fn(f) => {
                            for p in &mut f.params {
                                if let ParamKind::Named { ty, .. } = &mut p.kind {
                                    dealias(ty, &aliases);
                                }
                            }
                            if let Some(ret) = &mut f.ret {
                                for c in &mut ret.components {
                                    dealias(&mut c.ty, &aliases);
                                }
                            }
                        }
                        TraitItem::Const(c) => dealias(&mut c.ty, &aliases),
                        TraitItem::AssocType { default, .. } => {
                            if let Some(d) = default {
                                dealias(d, &aliases);
                            }
                        }
                        TraitItem::Lemma(_) => {}
                    }
                }
            }
            ItemKind::Impl(im) => {
                dealias(&mut im.self_ty, &aliases);
                if let Some((_, args, _)) = &mut im.trait_ref {
                    args_dealias(args, &aliases);
                }
                for it in &mut im.items {
                    match it {
                        lattice_ast::surface::ImplItem::Fn(f) => fn_types(f, &aliases),
                        lattice_ast::surface::ImplItem::Const(c) => dealias(&mut c.ty, &aliases),
                        _ => {}
                    }
                }
            }
            ItemKind::Extern(blk) => {
                for f in &mut blk.items {
                    params(Some(&mut f.params), None, &mut f.ret, &aliases);
                }
            }
            ItemKind::Mod(m) => {
                if let Some(inner) = &mut m.items {
                    expand_scope(inner, &aliases);
                }
            }
            _ => {}
        }
    }
}

fn collect_aliases(items: &[Item], out: &mut BTreeMap<String, Type>) {
    for item in items {
        if let ItemKind::TypeAlias(a) = &item.kind {
            if a.generics.params.is_empty() {
                out.insert(a.name.name.clone(), a.ty.clone());
            }
        }
    }
}

/// An alias may name another alias: resolve the table itself to a fixpoint, so
/// the use site needs one substitution and not a loop (`type A = B; type B = u64`
/// is `A` naming `u64`).
fn resolve_aliases(aliases: &mut BTreeMap<String, Type>) {
    for _ in 0..8 {
        let snapshot = aliases.clone();
        let mut changed = false;
        for ty in aliases.values_mut() {
            let before = ty.clone();
            dealias(ty, &snapshot);
            changed |= *ty != before;
        }
        if !changed {
            return;
        }
    }
}

fn fn_types(f: &mut lattice_ast::surface::FnDecl, aliases: &BTreeMap<String, Type>) {
    for p in &mut f.params {
        if let ParamKind::Named { ty, .. } = &mut p.kind {
            dealias(ty, aliases);
        }
    }
    for p in &mut f.state {
        if let ParamKind::Named { ty, .. } = &mut p.kind {
            dealias(ty, aliases);
        }
    }
    if let Some(ret) = &mut f.ret {
        for c in &mut ret.components {
            dealias(&mut c.ty, aliases);
        }
    }
}

/// A bind block's signatures (§7.2) are ordinary types too.
fn params(
    params: Option<&mut Vec<Param>>,
    _unused: Option<&mut Vec<NamedType>>,
    ret: &mut Option<RetTy>,
    aliases: &BTreeMap<String, Type>,
) {
    if let Some(ps) = params {
        for p in ps {
            if let ParamKind::Named { ty, .. } = &mut p.kind {
                dealias(ty, aliases);
            }
        }
    }
    if let Some(ret) = ret {
        for c in &mut ret.components {
            dealias(&mut c.ty, aliases);
        }
    }
}

fn args_dealias(args: &mut [TypeArg], aliases: &BTreeMap<String, Type>) {
    for arg in args {
        if let TypeArg::Type(t) = arg {
            dealias(t, aliases);
        }
    }
}

fn bounds_dealias(bounds: &mut [Bound], aliases: &BTreeMap<String, Type>) {
    for b in bounds {
        args_dealias(&mut b.args, aliases);
        if let Some((args, ret)) = &mut b.fn_sugar {
            for t in args {
                dealias(t, aliases);
            }
            if let Some(t) = ret {
                dealias(t, aliases);
            }
        }
    }
}

/// Replace the type with what its name stands for, if the name is an alias in
/// scope and the use has no arguments. The children are visited first, so
/// `Vec[OptionU64]` becomes `Vec[Option[u64]]`.
fn dealias(ty: &mut Type, aliases: &BTreeMap<String, Type>) {
    match &mut ty.kind {
        TypeKind::Own(inner) => dealias(inner, aliases),
        TypeKind::Slice(inner) => dealias(inner, aliases),
        TypeKind::Borrow { inner, .. } => dealias(inner, aliases),
        TypeKind::Tuple(ts) => {
            for t in ts {
                dealias(t, aliases);
            }
        }
        TypeKind::Path { args, .. } => args_dealias(args, aliases),
        TypeKind::Impl(bounds) => bounds_dealias(bounds, aliases),
        TypeKind::Exists { ty, body, .. } => {
            dealias(ty, aliases);
            dealias(body, aliases);
        }
        TypeKind::Unit | TypeKind::Never => {}
    }
    let TypeKind::Path { path, args } = &ty.kind else {
        return;
    };
    if !args.is_empty() || path.segments.len() != 1 {
        return;
    }
    let Some(target) = aliases.get(&path.segments[0].name) else {
        return;
    };
    let span = ty.span;
    let mut target = target.clone();
    target.span = span;
    *ty = target;
}

#[cfg(test)]
mod tests {
    use super::*;

    fn expand_src(src: &str) -> Vec<Item> {
        let mut items = lattice_parser::parse_program(0, src).program.items;
        expand(&mut items);
        items
    }

    fn spell(ty: &Type) -> String {
        match &ty.kind {
            TypeKind::Path { path, args } if args.is_empty() => path.segments[0].name.clone(),
            TypeKind::Path { path, args } => {
                let inner: Vec<String> = args
                    .iter()
                    .map(|a| match a {
                        TypeArg::Type(t) => spell(t),
                        _ => "?".to_string(),
                    })
                    .collect();
                format!("{}[{}]", path.segments[0].name, inner.join(", "))
            }
            _ => "?".to_string(),
        }
    }

    fn fn_ret(items: &[Item], name: &str) -> String {
        for item in items {
            if let ItemKind::Fn(f) = &item.kind {
                if f.name.name == name {
                    let ret = f.ret.as_ref().expect("a result type");
                    return spell(&ret.components[0].ty);
                }
            }
        }
        panic!("`{name}` not found");
    }

    #[test]
    fn a_signature_is_the_type_the_name_stands_for() {
        let items = expand_src(
            "pub type Opt = Option[u64];\n\npub fn f(v: Opt) -> Opt\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  v\n}\n",
        );
        assert_eq!(fn_ret(&items, "f"), "Option[u64]");
    }

    #[test]
    fn a_chain_of_aliases_resolves_to_the_type_at_the_end() {
        let items = expand_src(
            "pub type A = B;\n\npub type B = u64;\n\npub fn f(v: A) -> A\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  v\n}\n",
        );
        assert_eq!(fn_ret(&items, "f"), "u64");
    }

    #[test]
    fn a_parameterised_alias_is_not_expanded() {
        // No substitution is attempted: the name stays, and the checker treats
        // it the way it treated it before this pass existed.
        let items = expand_src(
            "pub type Pair[T] = Option[T];\n\npub fn f(v: Pair[u64]) -> Pair[u64]\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  v\n}\n",
        );
        assert_eq!(fn_ret(&items, "f"), "Pair[u64]");
    }
}
