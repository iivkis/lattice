//! `type` aliases: a name for a type, expanded before anything looks at types.
//!
//! `docs/design/TYPES.md` §3 B states the promise this module implements: an alias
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
//! * a parameterised alias (`type Res[E] = Result[(), E]`) is expanded when the
//!   use supplies one argument per parameter and every argument is a type; the
//!   substitution is the only inference this pass does, and it is the definition
//!   of the alias, not a guess about one;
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

/// One alias: the names of its parameters and the type they stand in.
#[derive(Clone, Debug)]
struct Alias {
    params: Vec<String>,
    ty: Type,
}

fn expand_scope(items: &mut [Item], inherited: &BTreeMap<String, Alias>) {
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

fn collect_aliases(items: &[Item], out: &mut BTreeMap<String, Alias>) {
    for item in items {
        if let ItemKind::TypeAlias(a) = &item.kind {
            out.insert(
                a.name.name.clone(),
                Alias {
                    params: a.generics.params.iter().map(|p| p.name()).collect(),
                    ty: a.ty.clone(),
                },
            );
        }
    }
}

/// An alias may name another alias: resolve the table itself to a fixpoint, so
/// the use site needs one substitution and not a loop (`type A = B; type B = u64`
/// is `A` naming `u64`).
fn resolve_aliases(aliases: &mut BTreeMap<String, Alias>) {
    for _ in 0..8 {
        let snapshot = aliases.clone();
        let mut changed = false;
        for alias in aliases.values_mut() {
            let before = alias.ty.clone();
            dealias(&mut alias.ty, &snapshot);
            changed |= alias.ty != before;
        }
        if !changed {
            return;
        }
    }
}

fn fn_types(f: &mut lattice_ast::surface::FnDecl, aliases: &BTreeMap<String, Alias>) {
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
    aliases: &BTreeMap<String, Alias>,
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

fn args_dealias(args: &mut [TypeArg], aliases: &BTreeMap<String, Alias>) {
    for arg in args {
        if let TypeArg::Type(t) = arg {
            dealias(t, aliases);
        }
    }
}

fn bounds_dealias(bounds: &mut [Bound], aliases: &BTreeMap<String, Alias>) {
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

/// Replace the type with what its name stands for. The children are visited
/// first, so `Vec[OptionU64]` becomes `Vec[Option[u64]]`.
///
/// A parameterised alias is substituted only when the arity matches and every
/// argument is a type: a constant or lifetime argument would need a substitution
/// this pass does not model, and expanding half of one would be worse than
/// leaving the name alone.
fn dealias(ty: &mut Type, aliases: &BTreeMap<String, Alias>) {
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
        TypeKind::Some(bound) | TypeKind::Any(bound) => {
            bounds_dealias(std::slice::from_mut(bound), aliases)
        }
        TypeKind::Unit | TypeKind::Never => {}
    }
    let TypeKind::Path { path, args } = &ty.kind else {
        return;
    };
    if path.segments.len() != 1 {
        return;
    }
    let Some(alias) = aliases.get(&path.segments[0].name) else {
        return;
    };
    if alias.params.len() != args.len() {
        return;
    }
    let mut values: Vec<Type> = Vec::with_capacity(args.len());
    for arg in args {
        match arg {
            TypeArg::Type(t) => values.push(t.clone()),
            _ => return,
        }
    }
    let span = ty.span;
    let mut target = substitute(&alias.ty, &alias.params, &values);
    target.span = span;
    *ty = target;
}

/// Replace the alias's parameters by the arguments of the use.
fn substitute(ty: &Type, params: &[String], values: &[Type]) -> Type {
    let mut out = ty.clone();
    substitute_in(&mut out, params, values);
    out
}

fn substitute_in(ty: &mut Type, params: &[String], values: &[Type]) {
    match &mut ty.kind {
        TypeKind::Own(inner) | TypeKind::Slice(inner) => substitute_in(inner, params, values),
        TypeKind::Borrow { inner, .. } => substitute_in(inner, params, values),
        TypeKind::Tuple(ts) => ts.iter_mut().for_each(|t| substitute_in(t, params, values)),
        TypeKind::Path { args, .. } => {
            for arg in args.iter_mut() {
                if let TypeArg::Type(t) = arg {
                    substitute_in(t, params, values);
                }
            }
        }
        TypeKind::Some(bound) | TypeKind::Any(bound) => {
            for arg in bound.args.iter_mut() {
                if let TypeArg::Type(t) = arg {
                    substitute_in(t, params, values);
                }
            }
            if let Some((args, ret)) = &mut bound.fn_sugar {
                for t in args {
                    substitute_in(t, params, values);
                }
                if let Some(t) = ret {
                    substitute_in(t, params, values);
                }
            }
        }
        TypeKind::Unit | TypeKind::Never => {}
    }
    let TypeKind::Path { path, args } = &ty.kind else {
        return;
    };
    if !args.is_empty() || path.segments.len() != 1 {
        return;
    }
    let name = &path.segments[0].name;
    if let Some(i) = params.iter().position(|p| p == name) {
        let span = ty.span;
        let mut value = values[i].clone();
        value.span = span;
        *ty = value;
    }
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
            TypeKind::Unit => "()".to_string(),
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
    fn a_parameterised_alias_is_substituted() {
        let items = expand_src(
            "pub type Res[E] = Result[(), E];\n\npub fn f(v: Res[FmtErr]) -> Res[FmtErr]\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  v\n}\n",
        );
        assert_eq!(fn_ret(&items, "f"), "Result[(), FmtErr]");
    }

    #[test]
    fn a_use_with_the_wrong_arity_is_left_alone() {
        // `Pair` wants one argument; `Pair[u64, u64]` is not a use this pass can
        // substitute, so the name stays and the checker treats it as before.
        let items = expand_src(
            "pub type Pair[T] = Option[T];\n\npub fn f(v: Pair[u64]) -> Pair[u64, u64]\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  v\n}\n",
        );
        assert_eq!(fn_ret(&items, "f"), "Pair[u64, u64]");
    }
}
