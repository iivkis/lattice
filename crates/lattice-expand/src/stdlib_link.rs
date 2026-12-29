//! Linking `core`/`std` bodies into the program that names them (§12.4).
//!
//! The standard library ships as a signature table (`types.rs::
//! standard_signatures`): a called `core::numeric::is_even` gets a type, a cost
//! and an effect set, and lowers to a call of `core::numeric::is_even`. Nothing
//! ever *emitted* that function, so the call type checked and the executors
//! answered `no such function` (VM) or called a symbol that does not exist
//! (native). A library nobody can run is not a library, and a checker that
//! accepts a program the executors reject is a silent hole.
//!
//! So the bodies are linked: expansion records every standard key it consulted
//! (`TypeTable::resolved_standard`), this module splices the item that key names
//! into the program as a `pub mod` tree, and expansion runs again — which brings
//! the bodies those bodies name, until the set stops growing.
//!
//! What is linked is the *function*, not the module. Splicing whole modules
//! would drag in generic templates nothing instantiates (`core::option::
//! unwrap_or` is one), and an uninstantiated template that constructs an enum is
//! refused by the layout check (`E5006`) — a program that names one function
//! must not be failed by a neighbour it never calls. Function granularity is
//! also what makes the link exact: the program gains the code path it names and
//! nothing else.
//!
//! The spliced items keep their own spans, so a diagnostic inside a library body
//! points into the library file it came from, not into the program.

use crate::walk::{visit_block, visit_blocks};
use lattice_ast::span::Span;
use lattice_ast::surface::{ExprKind, Ident, Item, ItemKind, ModDecl, Stmt, Vis};
use std::collections::BTreeSet;

/// The library sources, by module path. `lat check stdlib/…` and this table
/// both read the same files: the shipped library *is* the linked library.
pub const MODULES: &[(&str, &str)] = &[
    ("core::fmt", include_str!("../../../stdlib/core/fmt.lat")),
    ("core::hash", include_str!("../../../stdlib/core/hash.lat")),
    (
        "core::numeric",
        include_str!("../../../stdlib/core/numeric.lat"),
    ),
    (
        "core::option",
        include_str!("../../../stdlib/core/option.lat"),
    ),
    (
        "core::result",
        include_str!("../../../stdlib/core/result.lat"),
    ),
    ("core::ser", include_str!("../../../stdlib/core/ser.lat")),
    (
        "core::traits",
        include_str!("../../../stdlib/core/traits.lat"),
    ),
    ("std::fmt", include_str!("../../../stdlib/std/fmt.lat")),
    (
        "std::numeric",
        include_str!("../../../stdlib/std/numeric.lat"),
    ),
    (
        "std::search",
        include_str!("../../../stdlib/std/search.lat"),
    ),
    ("std::ser", include_str!("../../../stdlib/std/ser.lat")),
    ("std::sort", include_str!("../../../stdlib/std/sort.lat")),
];

fn source(module: &str) -> Option<&'static str> {
    MODULES
        .iter()
        .find(|(path, _)| *path == module)
        .map(|(_, src)| *src)
}

/// The module a standard key belongs to and the item path inside that file.
///
/// The longest module prefix wins, so `std::ser::json::to_json` links the
/// `to_json` item nested in the inline `mod json` of `stdlib/std/ser.lat`, not a
/// module named `std::ser::json` (there is no such file: nested modules are
/// written inline).
pub fn locate(key: &str) -> Option<(&'static str, Vec<String>)> {
    let mut best: Option<&'static str> = None;
    for (module, _) in MODULES {
        let is_prefix = key == *module
            || (key.starts_with(module) && key.as_bytes().get(module.len()) == Some(&b':'));
        if is_prefix && best.is_none_or(|b| module.len() > b.len()) {
            best = Some(module);
        }
    }
    let module = best?;
    let rest = key
        .strip_prefix(module)?
        .trim_start_matches(':')
        .split("::")
        .filter(|s| !s.is_empty())
        .map(str::to_string)
        .collect::<Vec<_>>();
    (!rest.is_empty()).then_some((module, rest))
}

/// The item at `path` inside `items`, following inline `mod` blocks.
fn find_item(items: &[Item], path: &[String]) -> Option<Item> {
    let (last, modules) = path.split_last()?;
    let mut scope = items;
    for step in modules {
        scope = scope.iter().find_map(|item| match &item.kind {
            ItemKind::Mod(m) if m.name.name == *step => m.items.as_deref(),
            _ => None,
        })?;
    }
    scope
        .iter()
        .find(|item| item.name().as_deref() == Some(last.as_str()))
        .cloned()
}

/// Whether `path` names a trait method of this module (`Display::fmt`).
fn declares_trait(items: &[Item], path: &[String]) -> bool {
    let Some(first) = path.first() else {
        return false;
    };
    items.iter().any(|item| match &item.kind {
        ItemKind::Trait(t) => t.name.name == *first,
        _ => false,
    })
}

/// Insert `item` at `path`, creating the `pub mod` blocks it needs.
///
/// Returns `false` when the program already owns a name on the way: a `mod
/// core;` of the program's own is its namespace, and linking into it would put
/// library items where the program said its items live. Nothing is spliced in
/// that case, and the call keeps failing with the executor's own message.
fn insert(items: &mut Vec<Item>, path: &[String], item: Item) -> bool {
    let Some((first, rest)) = path.split_first() else {
        items.push(item);
        return true;
    };
    if rest.is_empty() {
        if items
            .iter()
            .any(|existing| existing.name().as_deref() == Some(first.as_str()))
        {
            return true; // already linked: splicing twice is not an error
        }
        items.push(item);
        return true;
    }
    if let Some(existing) = items
        .iter_mut()
        .find(|existing| existing.name().as_deref() == Some(first.as_str()))
    {
        let ItemKind::Mod(module) = &mut existing.kind else {
            return false;
        };
        let Some(inner) = &mut module.items else {
            return false;
        };
        return insert(inner, rest, item);
    }
    let mut created = Item {
        attrs: Vec::new(),
        vis: Vis::Pub,
        kind: ItemKind::Mod(ModDecl {
            name: Ident::new(first.clone(), Span::dummy()),
            items: Some(Vec::new()),
            span: Span::dummy(),
        }),
        span: Span::dummy(),
    };
    let ItemKind::Mod(module) = &mut created.kind else {
        unreachable!()
    };
    let inner = module.items.as_mut().expect("just built with items");
    let ok = insert(inner, rest, item);
    items.push(created);
    ok
}

/// Splice the bodies named by `keys` into `items`; returns the keys that have
/// no body to splice.
///
/// A returned key is a library declaration without an item in its file — the
/// caller reports it (a signature with no body is exactly the hole this module
/// exists to close), and the linking loop must not retry it.
pub fn splice(items: &mut Vec<Item>, keys: &BTreeSet<String>) -> Vec<String> {
    let mut missing = Vec::new();
    let mut parsed: std::collections::BTreeMap<&'static str, Vec<Item>> =
        std::collections::BTreeMap::new();
    for key in keys {
        let Some((module, path)) = locate(key) else {
            missing.push(key.clone());
            continue;
        };
        let Some(src) = source(module) else {
            missing.push(key.clone());
            continue;
        };
        let file = parsed
            .entry(module)
            .or_insert_with(|| lattice_parser::parse_program(0, src).program.items);
        let Some(item) = find_item(file, &path) else {
            // A trait method is a declaration the implementing type supplies
            // (`core::fmt::Display::fmt`): there is no library body to link, and
            // its symbol is not a function this pass can emit.
            if declares_trait(file, &path) {
                continue;
            }
            missing.push(key.clone());
            continue;
        };
        if !splice_with_siblings(items, module, file, path, item) {
            missing.push(key.clone());
        }
    }
    missing
}

/// Module segments of a file, as the `pub mod` prefix every spliced item gets.
fn module_segments(module: &str) -> Vec<String> {
    module.split("::").map(str::to_string).collect()
}

/// Splice `item` and, transitively, the same-file functions its body calls.
///
/// A library body that calls a sibling (`std::numeric::bitlen` calls `clz`) used
/// to be spliced alone, and the round then failed with `E1004/UNKNOWN_NAME`:
/// expansion records the standard keys the *program* consults, and a call inside
/// a spliced body is not one of them, so the fixed point never asked for the
/// sibling. The closure is computed here, over the file the item came from, and
/// it stays function-granular: nothing of the module is pulled in that the body
/// does not name.
/// Returns `false` when the program already owns the name the item must land
/// under (its own `mod core;`), which is the caller's `missing` case.
fn splice_with_siblings(
    items: &mut Vec<Item>,
    module: &str,
    file: &[Item],
    path: Vec<String>,
    item: Item,
) -> bool {
    let prefix = module_segments(module);
    let mut spliced: BTreeSet<Vec<String>> = BTreeSet::new();
    let mut pending: Vec<(Vec<String>, Item)> = vec![(path, item)];
    let mut root_landed = true;
    let mut first = true;
    while let Some((at, next)) = pending.pop() {
        if !spliced.insert(at.clone()) {
            first = false;
            continue;
        }
        let mut segments = prefix.clone();
        segments.extend(at.iter().cloned());
        let landed = insert(items, &segments, next.clone());
        if first {
            root_landed = landed;
            first = false;
        }
        // A sibling that could not land is not the caller's `missing`: the key
        // the program named did land, and an unlinked callee would have been
        // reported by the round that spliced it.
        for callee in called_paths(&next) {
            if let Some(sibling) = find_item(file, &callee) {
                pending.push((callee, sibling));
            }
        }
        // A `type` alias named by the item's types is a dependency of the same
        // kind: `-> OptionU64` cannot be typed without the declaration that says
        // what `OptionU64` is. An alias has no body and no layout, so bringing it
        // adds a name and nothing else — unlike a struct or an enum, which would
        // drag in a representation the program never asked for.
        for named in named_type_paths(&next) {
            if let Some(decl) = find_item(file, &named) {
                if matches!(decl.kind, ItemKind::TypeAlias(_)) {
                    pending.push((named, decl));
                }
            }
        }
    }
    root_landed
}

/// Single-segment type names the item's types mention, in source order.
///
/// Only names the item itself spells: a signature, a field, a `let` annotation
/// and the right-hand side of an alias. A qualified path (`mod::T`) names
/// another module's declaration, and resolving one here would be guessing which
/// module the spliced item now lives in.
fn named_type_paths(item: &Item) -> Vec<Vec<String>> {
    use lattice_ast::surface::{ImplItem, ParamKind, TraitItem, Type, TypeArg, TypeKind};

    fn walk(ty: &Type, out: &mut Vec<Vec<String>>) {
        match &ty.kind {
            TypeKind::Own(inner) | TypeKind::Slice(inner) => walk(inner, out),
            TypeKind::Borrow { inner, .. } => walk(inner, out),
            TypeKind::Tuple(ts) => ts.iter().for_each(|t| walk(t, out)),
            TypeKind::Impl(bounds) => {
                for b in bounds {
                    for arg in &b.args {
                        if let TypeArg::Type(t) = arg {
                            walk(t, out);
                        }
                    }
                }
            }
            TypeKind::Exists { ty, body, .. } => {
                walk(ty, out);
                walk(body, out);
            }
            TypeKind::Path { path, args } => {
                if args.is_empty() && path.segments.len() == 1 {
                    let name = vec![path.segments[0].name.clone()];
                    if !out.contains(&name) {
                        out.push(name);
                    }
                }
                for arg in args {
                    if let TypeArg::Type(t) = arg {
                        walk(t, out);
                    }
                }
            }
            TypeKind::Unit | TypeKind::Never => {}
        }
    }

    fn walk_params(params: &[lattice_ast::surface::Param], out: &mut Vec<Vec<String>>) {
        for p in params {
            if let ParamKind::Named { ty, .. } = &p.kind {
                walk(ty, out);
            }
        }
    }

    fn walk_sig(
        params: &[lattice_ast::surface::Param],
        ret: &Option<lattice_ast::surface::RetTy>,
        out: &mut Vec<Vec<String>>,
    ) {
        walk_params(params, out);
        if let Some(ret) = ret {
            for c in &ret.components {
                walk(&c.ty, out);
            }
        }
    }

    let mut out = Vec::new();
    match &item.kind {
        ItemKind::Fn(f) => {
            walk_sig(&f.params, &f.ret, &mut out);
            walk_params(&f.state, &mut out);
            visit_blocks(&f.body, &mut |b| {
                for stmt in &b.stmts {
                    if let Stmt::Let { ty: Some(ty), .. } = stmt {
                        walk(ty, &mut out);
                    }
                }
            });
        }
        ItemKind::TypeAlias(a) => walk(&a.ty, &mut out),
        ItemKind::Const(c) => walk(&c.ty, &mut out),
        ItemKind::Struct(s) => s.fields.iter().for_each(|f| walk(&f.ty, &mut out)),
        ItemKind::Enum(e) => {
            for v in &e.variants {
                for t in &v.payload {
                    walk(t, &mut out);
                }
                for f in &v.fields {
                    walk(&f.ty, &mut out);
                }
            }
        }
        ItemKind::Trait(t) => {
            for it in &t.items {
                match it {
                    TraitItem::Fn(f) => walk_sig(&f.params, &f.ret, &mut out),
                    TraitItem::Const(c) => walk(&c.ty, &mut out),
                    _ => {}
                }
            }
        }
        ItemKind::Impl(im) => {
            walk(&im.self_ty, &mut out);
            for it in &im.items {
                match it {
                    ImplItem::Fn(f) => walk_sig(&f.params, &f.ret, &mut out),
                    ImplItem::Const(c) => walk(&c.ty, &mut out),
                    _ => {}
                }
            }
        }
        ItemKind::Extern(blk) => {
            for f in &blk.items {
                walk_sig(&f.params, &f.ret, &mut out);
            }
        }
        _ => {}
    }
    out
}

/// The paths a function body calls directly (`clz(…)`, `json::to_json(…)`).
///
/// Method calls are not paths and are left out: their receiver names the module,
/// which is what `find_item` would have to resolve, and no library body calls a
/// sibling that way today.
fn called_paths(item: &Item) -> Vec<Vec<String>> {
    let mut out = Vec::new();
    let ItemKind::Fn(f) = &item.kind else {
        return out;
    };
    visit_block(&f.body, &mut |e| {
        let ExprKind::Call { callee, .. } = &e.kind else {
            return;
        };
        let ExprKind::Path { path, .. } = &callee.kind else {
            return;
        };
        let segments: Vec<String> = path.segments.iter().map(|s| s.name.clone()).collect();
        if !segments.is_empty() && !out.contains(&segments) {
            out.push(segments);
        }
    });
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Every module the signature table draws from is a file this table links,
    /// and that file parses: the shipped library and the linked library cannot
    /// drift apart.
    ///
    /// The sweep is over *symbols*, not keys: the table also answers under bare
    /// names (`is_even`) and trait paths (`Display::fmt_display`), and a trait
    /// method is a declaration the impl supplies rather than a body to link.
    /// A signature that names a `type` alias links the alias with the function:
    /// `-> OptionU64` cannot be typed without the declaration of the name, and an
    /// alias brings no body and no layout (unlike a struct, which would drag a
    /// representation the program never asked for).
    #[test]
    fn a_signature_that_names_an_alias_links_the_alias() {
        let items = lattice_parser::parse_program(
            0,
            "pub type OptionU64 = Option[u64];\n\npub fn f() -> OptionU64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  None\n}\n",
        )
        .program
        .items;
        let named = named_type_paths(&items[1]);
        assert!(named.contains(&vec!["OptionU64".to_string()]), "{named:?}");
        let decl = find_item(&items, &named[0]).expect("the alias is in the file");
        assert!(matches!(decl.kind, ItemKind::TypeAlias(_)));
    }

    #[test]
    fn every_standard_symbol_names_a_body() {
        let mut missing = Vec::new();
        let mut symbols: BTreeSet<String> = BTreeSet::new();
        for key in crate::types::TypeTable::standard_keys() {
            let Some((_, path)) = locate(&key) else {
                // A bare alias: its symbol is the qualified key of the same
                // declaration, which the sweep visits on its own.
                continue;
            };
            symbols.insert(key);
            let _ = path;
        }
        for symbol in &symbols {
            let Some((module, path)) = locate(symbol) else {
                continue;
            };
            let src = source(module).unwrap_or_else(|| panic!("{module}: no source"));
            let file = lattice_parser::parse_program(0, src);
            assert!(
                file.diagnostics.is_empty(),
                "{module} does not parse: {:?}",
                file.diagnostics
            );
            if find_item(&file.program.items, &path).is_none()
                && !declares_trait(&file.program.items, &path)
            {
                missing.push(symbol.clone());
            }
        }
        assert!(!symbols.is_empty(), "the signature table is empty");
        assert!(
            missing.is_empty(),
            "standard symbols with no body to link: {missing:?}"
        );
    }

    /// Linking is a tree, not a namespace of its own: the spliced item lands
    /// where its path says, and splicing it twice leaves one copy.
    #[test]
    fn a_linked_function_lands_under_its_module_path() {
        let mut items = Vec::new();
        let keys: BTreeSet<String> = ["core::numeric::is_even".to_string()].into();
        assert!(splice(&mut items, &keys).is_empty());
        assert!(splice(&mut items, &keys).is_empty());
        let core = items
            .iter()
            .find(|i| i.name().as_deref() == Some("core"))
            .expect("core module");
        let ItemKind::Mod(core_mod) = &core.kind else {
            panic!("not a module")
        };
        let numeric = core_mod
            .items
            .as_ref()
            .unwrap()
            .iter()
            .find(|i| i.name().as_deref() == Some("numeric"))
            .expect("numeric module");
        let ItemKind::Mod(numeric_mod) = &numeric.kind else {
            panic!("not a module")
        };
        let linked: Vec<&str> = numeric_mod
            .items
            .as_ref()
            .unwrap()
            .iter()
            .filter_map(|i| i.name())
            .map(|n| Box::leak(n.into_boxed_str()) as &str)
            .collect();
        assert_eq!(linked, ["is_even"]);
    }

    /// A spliced body that calls a sibling brings the sibling with it: the
    /// program names `bitlen`, whose body calls `clz`, and only that pair is
    /// linked — the rest of `std::numeric` stays out (D-110).
    #[test]
    fn a_linked_body_brings_the_sibling_it_calls() {
        let mut items = Vec::new();
        let keys: BTreeSet<String> = ["std::numeric::bitlen".to_string()].into();
        assert!(splice(&mut items, &keys).is_empty());
        let linked = linked_names(&items, "numeric");
        let has = |name: &str| linked.iter().any(|n| n == name);
        assert!(has("bitlen"), "{linked:?}");
        assert!(has("clz"), "the callee must be spliced: {linked:?}");
        assert!(
            !has("factorial") && !has("sum_to"),
            "the rest of the module must stay out: {linked:?}"
        );
        assert!(
            !has("popcount"),
            "an unused bit function must stay out: {linked:?}"
        );
    }

    /// The names spliced under the module called `module`.
    fn linked_names(items: &[Item], module: &str) -> Vec<String> {
        fn walk(items: &[Item], module: &str, out: &mut Vec<String>) {
            for item in items {
                if let ItemKind::Mod(m) = &item.kind {
                    if let Some(inner) = &m.items {
                        if m.name.name == module {
                            out.extend(inner.iter().filter_map(|i| i.name()));
                        }
                        walk(inner, module, out);
                    }
                }
            }
        }
        let mut out = Vec::new();
        walk(items, module, &mut out);
        out
    }

    /// A program that declares `mod core;` owns that name; linking does not
    /// reach into a file the program loaded itself.
    #[test]
    fn a_program_module_of_the_same_name_is_left_alone() {
        let mut items = lattice_parser::parse_program(0, "mod core;\n")
            .program
            .items;
        let keys: BTreeSet<String> = ["core::numeric::is_even".to_string()].into();
        assert_eq!(splice(&mut items, &keys), ["core::numeric::is_even"]);
        assert_eq!(items.len(), 1);
    }
}
