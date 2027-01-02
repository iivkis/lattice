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
use lattice_ast::surface::{ExprKind, Ident, Item, ItemKind, ModDecl, Stmt, TypeKind, Vis};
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
    ("std::sim", include_str!("../../../stdlib/std/sim.lat")),
    ("std::sort", include_str!("../../../stdlib/std/sort.lat")),
    ("std::sys", include_str!("../../../stdlib/std/sys.lat")),
    ("std::time", include_str!("../../../stdlib/std/time.lat")),
    ("std::fs", include_str!("../../../stdlib/std/fs.lat")),
    ("std::rand", include_str!("../../../stdlib/std/rand.lat")),
    ("std::io", include_str!("../../../stdlib/std/io.lat")),
    ("std::net", include_str!("../../../stdlib/std/net.lat")),
    ("std::text", include_str!("../../../stdlib/std/text.lat")),
];

fn source(module: &str) -> Option<&'static str> {
    MODULES
        .iter()
        .find(|(path, _)| *path == module)
        .map(|(_, src)| *src)
}

/// Parsed stdlib module items, parsed once per process: `splice` runs per
/// linking round and `nominal` per constructor lookup, and both re-parsed
/// the whole file on every call. Every module `source` answers for is in
/// `MODULES`, so the cache built from the same table cannot miss one.
fn parsed_module(module: &'static str) -> &'static Vec<Item> {
    static PARSED: std::sync::OnceLock<std::collections::BTreeMap<&'static str, Vec<Item>>> =
        std::sync::OnceLock::new();
    let all = PARSED.get_or_init(|| {
        MODULES
            .iter()
            .map(|(path, src)| (*path, lattice_parser::parse_program(0, src).program.items))
            .collect()
    });
    all.get(module)
        .expect("`MODULES` holds every module `source` answers for")
}

/// The key of a `core`/`std` struct, enum or alias that `key` names, when the
/// standard files declare one.
///
/// A nominal type is linked the way a body is: a program that names it gets the
/// declaration and nothing else, so the next expansion round can lay it out and
/// check its fields. Before this, a program could call `core::numeric::is_even`
/// but could not name `std::fmt::Pair` — the function path was linked and the
/// type path was not, so every library type a program used had to be written in
/// the program itself. `find_item` is the same resolver the body splice uses, so
/// a nested module (`std::ser::json`) asks no new question.
pub fn nominal(key: &str) -> Option<String> {
    let (module, path) = locate(key)?;
    source(module)?;
    let items = parsed_module(module);
    let item = find_item(items, &path)?;
    matches!(
        item.kind,
        ItemKind::Struct(_) | ItemKind::Enum(_) | ItemKind::TypeAlias(_)
    )
    .then(|| key.to_string())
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
    if let Some(item) = scope
        .iter()
        .find(|item| item.name().as_deref() == Some(last.as_str()))
    {
        return Some(item.clone());
    }
    // A bind function has no item of its own to name: the `extern "C"` block
    // that declares it is anonymous (`Item::name` is `None`), so the name
    // lookup above cannot reach it. The block is the item — splicing it is
    // what makes the body's call resolvable, and `collect_blocks` then
    // registers every function it declares. This is how a `std::sys` body
    // reaches the world: the declaration stays in the library file, the
    // program gains exactly the block its called bodies name.
    scope
        .iter()
        .find(|item| match &item.kind {
            ItemKind::Extern(block) => block.items.iter().any(|f| f.name.name == *last),
            _ => false,
        })
        .cloned()
}

/// Whether `path` names a trait method of this module (`Display::fmt`,
/// `clock::Clock::now_nanos`).
///
/// A trait method is a declaration the implementing type supplies: there is no
/// library body to link and its symbol is not a function this pass can emit. The
/// trait may sit in a nested `mod`, so the name before the method is looked up at
/// the depth the path names rather than at the file's top level.
fn declares_trait(items: &[Item], path: &[String]) -> bool {
    let Some((_, owner)) = path.split_last() else {
        return false;
    };
    let Some((trait_name, modules)) = owner.split_last() else {
        return false;
    };
    let mut scope = items;
    for step in modules {
        let Some(next) = scope.iter().find_map(|item| match &item.kind {
            ItemKind::Mod(m) if m.name.name == *step => m.items.as_deref(),
            _ => None,
        }) else {
            return false;
        };
        scope = next;
    }
    scope
        .iter()
        .any(|item| matches!(&item.kind, ItemKind::Trait(t) if t.name.name == *trait_name))
}

/// `(path of the type's module, impl item)` for a key that names an inherent
/// method (`std::time::Duration::from_millis` → the `impl Duration` block).
///
/// The type and its impl live in the same module — the same rule `impls_for`
/// follows — so the search starts at the scope the path names and walks down
/// through nested inline modules. A trait impl is not a hit in the inherent
/// search: its methods are the trait's declarations, handled by
/// `declares_trait` when the key names the trait itself. With `want_trait`
/// the search is the mirror image — a key that names a *concrete* owner
/// (`std::sys::clock::Cap::now_nanos`, the sys handler on the token;
/// `std::sim::clock::Fixed::now_nanos`, a provider) finds the trait impl
/// that supplies the method, and lands it whole on the same terms.
fn find_impl_method(
    items: &[Item],
    path: &[String],
    want_trait: bool,
) -> Option<(Vec<String>, Item)> {
    use lattice_ast::surface::ImplItem;
    let (method, owner_path) = path.split_last()?;
    // A trait method's demand key is its qualified symbol, which carries
    // the `@Trait` suffix since trait and inherent methods of one name
    // must not share a symbol (`Stdin::read` vs `Read::read` for
    // `Stdin`); the source method name never contains `@`, so the
    // suffix is stripped before matching impl items.
    let method = method.split('@').next().unwrap_or(method.as_str());
    let (type_name, dirs) = owner_path.split_last()?;
    let mut scope = items;
    for step in dirs {
        scope = scope.iter().find_map(|item| match &item.kind {
            ItemKind::Mod(m) if m.name.name == *step => m.items.as_deref(),
            _ => None,
        })?;
    }
    fn walk(
        items: &[Item],
        at: &mut Vec<String>,
        type_name: &str,
        method: &str,
        want_trait: bool,
    ) -> Option<(Vec<String>, Item)> {
        for item in items {
            match &item.kind {
                ItemKind::Impl(im) => {
                    if im.trait_ref.is_some() == want_trait
                        && impl_self_name(item).as_deref() == Some(type_name)
                        && im.items.iter().any(|it| {
                            matches!(
                                it,
                                ImplItem::Fn(f) if f.name.name == method
                            )
                        })
                    {
                        let mut found = at.clone();
                        found.push(type_name.to_string());
                        return Some((found, item.clone()));
                    }
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        at.push(m.name.name.clone());
                        let hit = walk(inner, at, type_name, method, want_trait);
                        at.pop();
                        if hit.is_some() {
                            return hit;
                        }
                    }
                }
                _ => {}
            }
        }
        None
    }
    let mut at: Vec<String> = dirs.to_vec();
    walk(scope, &mut at, type_name, method, want_trait)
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
        // «Already linked» is the same declaration twice, not the same name
        // twice. An `impl`'s name is its self type (`PathBuf` for
        // `impl PathBuf`), so an impl landed whole by the inherent-method
        // branch occupied the type's name before the named-type chase
        // reached the declaration — the declaration was then silently
        // never spliced, downstream code typed the type from the library
        // table alone, and a derived impl (`#[derive(Free)]` on the
        // declaration) had no declaration to generate from: `p.free()` was
        // `E1004` downstream while the inherent methods worked (D-127).
        if items.iter().any(|existing| {
            existing.name().as_deref() == Some(first.as_str())
                && std::mem::discriminant(&existing.kind) == std::mem::discriminant(&item.kind)
        }) {
            return true; // already linked: splicing twice is not an error
        }
        // An anonymous bind block is keyed by the functions it declares, not
        // by a name: two spliced bodies in one module that call into the same
        // block (`std::sys::clock::now_nanos` and `now_sec` both read
        // `clock_gettime`) must land it once, or the program holds two
        // anonymous extern blocks and expansion refuses the duplicate.
        if matches!(item.kind, ItemKind::Extern(_))
            && items
                .iter()
                .any(|existing| same_bind_block(existing, &item))
        {
            return true;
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
    for key in keys {
        let Some((module, path)) = locate(key) else {
            missing.push(key.clone());
            continue;
        };
        if source(module).is_none() {
            missing.push(key.clone());
            continue;
        }
        let file = parsed_module(module);
        let Some(item) = find_item(file, &path) else {
            // A trait method is a declaration the implementing type supplies
            // (`core::fmt::Display::fmt`): there is no library body to link, and
            // its symbol is not a function this pass can emit.
            if declares_trait(file, &path) {
                continue;
            }
            // An inherent method key (`std::time::Duration::from_millis`): the
            // body lives in an impl block, which has no name `find_item` can
            // reach. The impl is landed whole — its methods call each other
            // through values, so a method-at-a-time splice would strand the
            // siblings — and the closure over its own calls is chased the
            // same way as for any spliced body. A key naming a concrete owner
            // of a trait impl (`std::sys::clock::Cap::now_nanos` — the sys
            // handler the expansion synthesises handler keys for) lands the
            // same way: by owner and method, whole.
            let inherent = find_impl_method(file, &path, false);
            let trait_impl = if inherent.is_none() {
                find_impl_method(file, &path, true)
            } else {
                None
            };
            if let Some((type_at, impl_item)) = inherent.or(trait_impl) {
                let prefix = module_segments(module);
                let mut segments = prefix.clone();
                // An impl lands in the module that declares it — the scope
                // the owner's name was found at, without the owner: its
                // bodies call that module's siblings by bare name (the sys
                // handler's `now_nanos(self)` is the sealed read beside it),
                // which a nesting under the owner would strand. Keeping the
                // owner segment (the old inherent branch) created a phantom
                // `mod Duration` beside `struct Duration` — duplicate-name
                // and coherence rejections whenever the struct landed first
                // (a narrow `use std::time::Instant;`), and a silently
                // missing struct when the phantom landed first.
                let land_scope: &[String] = &type_at[..type_at.len().saturating_sub(1)];
                segments.extend(land_scope.iter().cloned());
                land_anonymous(items, &segments, impl_item.clone());
                let scope = type_at[..type_at.len().saturating_sub(1)].to_vec();
                let mut pending: Vec<(Vec<String>, Item)> = Vec::new();
                for callee in called_paths(&impl_item) {
                    if let Some(found) = find_scoped(file, &scope, &callee) {
                        pending.push(found);
                    }
                }
                for named in named_type_paths(&impl_item) {
                    if let Some((found, decl)) = find_scoped(file, &scope, &named) {
                        if matches!(
                            decl.kind,
                            ItemKind::TypeAlias(_) | ItemKind::Struct(_) | ItemKind::Enum(_)
                        ) {
                            pending.push((found, decl));
                        }
                    }
                }
                // The owner's own declaration is a dependency of the same
                // kind: `named_type_paths` walks method signatures, which
                // spell `Self`, never the owner by name, so a type reached
                // only through a method key (`BufReader::new`) never chased
                // its declaration — and with it the `impls_for` chase in
                // `splice_pending` never landed the owner's *trait* impls.
                // A trait-dispatch call on the type (`br.read(..)`) then
                // named a function no spliced body supplied, the generic
                // inherent bodies that called it were never instantiated,
                // and erasure met them uninstantiated (E5006 in `fill`).
                // Landing the declaration next to its impl puts method-key
                // and type-name arrivals on the same footing.
                if let Some(type_name) = type_at.last() {
                    if let Some((found, decl)) =
                        find_scoped(file, &scope, std::slice::from_ref(type_name))
                    {
                        if matches!(decl.kind, ItemKind::Struct(_) | ItemKind::Enum(_)) {
                            pending.push((found, decl));
                        }
                    }
                }
                let mut spliced = BTreeSet::new();
                splice_pending(items, &prefix, file, &mut pending, &mut spliced);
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

/// The name of a struct or enum item — what an `impl` spells as its self type.
fn nominal_name(item: &Item) -> Option<String> {
    match &item.kind {
        ItemKind::Struct(s) => Some(s.name.name.clone()),
        ItemKind::Enum(e) => Some(e.name.name.clone()),
        _ => None,
    }
}

/// The item a name refers to from `scope`, and the path it was found at.
///
/// `scope` is the module path *inside the file* (`["clock"]` for
/// `std::sim::clock::fixed`). The scoped lookup comes first and the top-level one
/// second, so a module that names a neighbour means its neighbour.
fn find_scoped(file: &[Item], scope: &[String], name: &[String]) -> Option<(Vec<String>, Item)> {
    let mut at = scope.to_vec();
    at.extend(name.iter().cloned());
    if let Some(item) = find_item(file, &at) {
        return Some((at, item));
    }
    find_item(file, name).map(|item| (name.to_vec(), item))
}

/// Every `impl` in the file whose self type is `name`, through nested modules.
///
/// The declaration and its impls live in the same module, and `find_item`
/// navigated to that module to find the declaration; the search here is the same
/// depth rather than a second rule. An `impl` for a neighbour the program never
/// named is not returned and stays in the library.
fn impls_for(items: &[Item], name: &str) -> Vec<Item> {
    fn walk(items: &[Item], name: &str, out: &mut Vec<Item>) {
        for item in items {
            match &item.kind {
                ItemKind::Impl(_) => {
                    if impl_self_name(item).as_deref() == Some(name) {
                        out.push(item.clone());
                    }
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        walk(inner, name, out);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    walk(items, name, &mut out);
    out
}

/// The trait declarations the `impl`s for `name` name, with their paths.
///
/// An `impl Trait for T` cannot be read without `Trait`: the method signatures
/// live there, and so does `#[provider(k)]` (§4.4) — the attribute table a
/// root's `provides(k = …)` is resolved against. Landing the impl alone used to
/// leave the trait in the library, so a clause naming a *library* provider was
/// `E3005/UNPROVIDED` even though the very same program declared the impl.
fn impl_traits(items: &[Item], name: &str) -> Vec<(Vec<String>, Item)> {
    fn walk(items: &[Item], at: &[String], name: &str, out: &mut Vec<(Vec<String>, Item)>) {
        for item in items {
            match &item.kind {
                ItemKind::Impl(im) => {
                    if impl_self_name(item).as_deref() != Some(name) {
                        continue;
                    }
                    let Some((path, _, _)) = &im.trait_ref else {
                        continue;
                    };
                    if path.segments.len() != 1 {
                        continue;
                    }
                    let want = path.segments[0].name.clone();
                    // The declaration and its impls live in the same module (the
                    // same rule `impls_for` follows), so the trait is looked up in
                    // the module body the impl was found in — not through
                    // `find_scoped`, whose fallback to the file's top level would
                    // land the trait at the wrong path and take its own
                    // dependencies down with it.
                    let Some(decl) = items.iter().find_map(|i| match &i.kind {
                        ItemKind::Trait(t) if t.name.name == want => Some(i.clone()),
                        _ => None,
                    }) else {
                        continue;
                    };
                    let mut found = at.to_vec();
                    found.push(want);
                    if !out.iter().any(|(p, _)| *p == found) {
                        out.push((found, decl));
                    }
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        let mut next = at.to_vec();
                        next.push(m.name.name.clone());
                        walk(inner, &next, name, out);
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = Vec::new();
    walk(items, &[], name, &mut out);
    out
}

/// The head name of an `impl`'s self type (`Fixed` for `impl Clock for Fixed`,
/// `&Fixed` and `own Fixed` included).
fn impl_self_name(item: &Item) -> Option<String> {
    let ItemKind::Impl(im) = &item.kind else {
        return None;
    };
    let ty = match &im.self_ty.kind {
        TypeKind::Own(inner) => &**inner,
        TypeKind::Borrow { inner, .. } => &**inner,
        _ => &im.self_ty,
    };
    match &ty.kind {
        TypeKind::Path { path, .. } => path.segments.last().map(|i| i.name.clone()),
        _ => None,
    }
}

/// Land an item that has no name of its own (`impl`) inside the module tree a
/// spliced declaration lives in, creating the `pub mod` blocks as needed.
///
/// `insert` cannot be used: it keys on `Item::name()`, and an `impl`'s name is
/// its self type, which the declaration already occupies.
fn land_anonymous(items: &mut Vec<Item>, prefix: &[String], item: Item) {
    let Some((first, rest)) = prefix.split_first() else {
        if !items.iter().any(|existing| same_impl(existing, &item)) {
            items.push(item);
        }
        return;
    };
    let index = match items
        .iter()
        .position(|existing| matches!(&existing.kind, ItemKind::Mod(m) if m.name.name == *first))
    {
        Some(index) => index,
        None => {
            items.push(Item {
                attrs: Vec::new(),
                vis: Vis::Pub,
                kind: ItemKind::Mod(ModDecl {
                    name: Ident::new(first.clone(), Span::dummy()),
                    items: Some(Vec::new()),
                    span: Span::dummy(),
                }),
                span: Span::dummy(),
            });
            items.len() - 1
        }
    };
    let ItemKind::Mod(module) = &mut items[index].kind else {
        return;
    };
    let Some(inner) = &mut module.items else {
        return;
    };
    land_anonymous(inner, rest, item);
}

/// Whether two items are the same bind block: the same library and the same
/// declared functions. The library is read off the block's own `#[bind(...)]`
/// attributes (the block may carry the attribute, its functions may, or both —
/// `bind::block_of` chains them at analysis time; here the union of spelled
/// names is identity enough, because the same source block spliced twice
/// spells identically).
fn same_bind_block(a: &Item, b: &Item) -> bool {
    fn declared(item: &Item) -> Option<Vec<String>> {
        let ItemKind::Extern(block) = &item.kind else {
            return None;
        };
        let mut names: Vec<String> = block.items.iter().map(|f| f.name.name.clone()).collect();
        names.sort();
        Some(names)
    }
    matches!((declared(a), declared(b)), (Some(x), Some(y)) if x == y)
}

/// Whether two items are the same `impl`: the trait it implements and the type
/// it implements it for. Splicing is idempotent — the same `impl` reached from
/// two keys is one declaration, not `E1004` twice.
fn same_impl(a: &Item, b: &Item) -> bool {
    match (&a.kind, &b.kind) {
        (ItemKind::Impl(x), ItemKind::Impl(y)) => {
            // The generics are part of the identity: `impl[W: Write]
            // BufWriter[W]` and `impl[W: Write + Free] BufWriter[W]` share
            // self type and (absent) trait, but they are different blocks
            // carrying different methods (`close`/`free` live in the
            // bounded one) — collapsing them stranded those methods
            // downstream (`BufWriter::close` unknown, `BufReader::free`
            // likewise).
            x.self_ty.describe() == y.self_ty.describe()
                && x.generics == y.generics
                && x.trait_ref.as_ref().map(|(p, _, _)| p.text())
                    == y.trait_ref.as_ref().map(|(p, _, _)| p.text())
        }
        _ => false,
    }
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
    splice_pending(items, &prefix, file, &mut pending, &mut spliced)
}

/// The pending loop of `splice_with_siblings`, shared with the inherent-method
/// landing in `splice`: both splice an item and then chase, transitively, the
/// same-file siblings its body names. Returns whether the first pending item
/// landed (the caller's `missing` case when it did not).
fn splice_pending(
    items: &mut Vec<Item>,
    prefix: &[String],
    file: &[Item],
    pending: &mut Vec<(Vec<String>, Item)>,
    spliced: &mut BTreeSet<Vec<String>>,
) -> bool {
    let mut root_landed = true;
    let mut first = true;
    while let Some((at, next)) = pending.pop() {
        if !spliced.insert(at.clone()) {
            first = false;
            continue;
        }
        let mut segments: Vec<String> = prefix.to_vec();
        segments.extend(at.iter().cloned());
        let landed = insert(items, &segments, next.clone());
        if first {
            root_landed = landed;
            first = false;
        }
        // A sibling that could not land is not the caller's `missing`: the key
        // the program named did land, and an unlinked callee would have been
        // reported by the round that spliced it.
        //
        // A dependency is resolved at the *depth the naming item sits at*, not at
        // the file's top level: `std::sim::clock::fixed` returns `Fixed`, which is
        // declared next to it inside `mod clock`. Looking the name up at the top
        // level would miss it and splice a body whose type is unknown — that is
        // how a module written with inline `mod` blocks lost its own neighbours.
        let scope = at[..at.len().saturating_sub(1)].to_vec();
        for callee in called_paths(&next) {
            if let Some((found, sibling)) = find_scoped(file, &scope, &callee) {
                pending.push((found, sibling));
            }
        }
        // A `type` alias named by the item's types is a dependency of the same
        // kind: `-> OptionU64` cannot be typed without the declaration that says
        // what `OptionU64` is.
        //
        // A struct or an enum named by a spliced item's signature is the same
        // dependency with a representation: a body that *returns* `Fixed`
        // cannot be typed, laid out or executed unless the program has the
        // declaration. It used to be excluded on the argument that a nominal
        // type drags in a representation the program never asked for — but a
        // body the program called asked for it by naming it, and a program that
        // names a library type (`std::sim::clock::Fixed`) asks for it directly
        // (`TypeTable::constructor`). What is *not* pulled in is the rest of the
        // module: the closure is still item-granular.
        for named in named_type_paths(&next) {
            if let Some((found, decl)) = find_scoped(file, &scope, &named) {
                if matches!(
                    decl.kind,
                    ItemKind::TypeAlias(_) | ItemKind::Struct(_) | ItemKind::Enum(_)
                ) {
                    pending.push((found, decl));
                }
            }
        }
        // A struct or enum carries its behaviour in `impl` blocks, which have no
        // name to look up: `Tape` without `impl Draw for Tape` is a bag of fields
        // and every method call on it is `E1004`. They are landed next to the
        // declaration they belong to, and only the ones whose self type is this
        // item — an `impl` for a neighbour the program never named stays in the
        // library.
        if let Some(name) = nominal_name(&next) {
            // The impls belong where the declaration lives, which is the item's
            // own module — not the module the key was spelled from.
            let scope = &segments[..segments.len().saturating_sub(1)];
            // An impl landed beside its declaration is landed *whole*, exactly
            // as one landed through `find_impl_method`: its methods' bodies
            // call siblings and their signatures name the module's aliases, so
            // both chases apply here too. Without them, a program that reaches
            // the type through a constructor (`io::stdout()`, naming `Stdout`
            // only as a return type) got the impl but neither the private
            // helper its methods call nor the `Result…` aliases its signatures
            // spell — the signatures then checked against the library table
            // alone, where the alias never expands, and every match on the
            // result was a type mismatch against the unexpanded name.
            let file_scope = at[..at.len().saturating_sub(1)].to_vec();
            for im in impls_for(file, &name) {
                for callee in called_paths(&im) {
                    if let Some(found) = find_scoped(file, &file_scope, &callee) {
                        pending.push(found);
                    }
                }
                for named in named_type_paths(&im) {
                    if let Some((found, decl)) = find_scoped(file, &file_scope, &named) {
                        if matches!(
                            decl.kind,
                            ItemKind::TypeAlias(_) | ItemKind::Struct(_) | ItemKind::Enum(_)
                        ) {
                            pending.push((found, decl));
                        }
                    }
                }
                land_anonymous(items, scope, im);
            }
            for trait_decl in impl_traits(file, &name) {
                pending.push(trait_decl);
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
    use lattice_ast::surface::{Block, ImplItem};
    fn in_block(body: &Block, out: &mut Vec<Vec<String>>) {
        visit_block(body, &mut |e| {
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
    }
    let mut out = Vec::new();
    match &item.kind {
        ItemKind::Fn(f) => in_block(&f.body, &mut out),
        // An impl landed whole (an inherent-method key) calls siblings from
        // its methods' bodies exactly as a spliced function does.
        ItemKind::Impl(im) => {
            for it in &im.items {
                if let ImplItem::Fn(f) = it {
                    in_block(&f.body, &mut out);
                }
            }
        }
        _ => {}
    }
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
    /// An inherent method's body is its impl block, landed whole by the same
    /// fallback `splice` applies to its symbol (`find_impl_method`).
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
                && find_impl_method(&file.program.items, &path, false).is_none()
                && find_impl_method(&file.program.items, &path, true).is_none()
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

    /// The inherent-method splice lands the impl whole *and* the type
    /// declaration it belongs to (D-127). The impl's name is its self type,
    /// so an insert keyed on the name alone mistook the landed impl for
    /// the declaration and silently never spliced it — downstream code
    /// then typed `PathBuf` from the library table alone, a derived
    /// `Free` had no declaration to generate from, and a downstream
    /// `Vec[own PathBuf]` could not be freed by its holder.
    #[test]
    fn an_inherent_key_lands_the_declaration_beside_its_impl() {
        let mut items = Vec::new();
        let keys: BTreeSet<String> = ["std::fs::PathBuf::from_str".to_string()].into();
        assert!(splice(&mut items, &keys).is_empty());
        let names = linked_names(&items, "fs");
        let has = |name: &str| names.iter().any(|n| n == name);
        assert!(has("PathBuf"), "the declaration must land: {names:?}");
        // `linked_names` reads `Item::name`, and an impl's name is its self
        // type — so one `PathBuf` is ambiguous in that list. Walk the kinds:
        // both the struct and its impl must be present.
        fn collect_kinds(items: &[Item], module: &str, out: &mut Vec<String>) {
            for item in items {
                match &item.kind {
                    ItemKind::Mod(m) if m.name.name == module => {
                        if let Some(inner) = &m.items {
                            for inner_item in inner {
                                out.push(match &inner_item.kind {
                                    ItemKind::Struct(_) => "struct".to_string(),
                                    ItemKind::Impl(_) => "impl".to_string(),
                                    ItemKind::Fn(_) => "fn".to_string(),
                                    _ => "other".to_string(),
                                });
                            }
                        }
                    }
                    ItemKind::Mod(m) => {
                        if let Some(inner) = &m.items {
                            collect_kinds(inner, module, out);
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut kinds = Vec::new();
        collect_kinds(&items, "fs", &mut kinds);
        assert!(kinds.iter().any(|k| k == "struct"), "kinds: {kinds:?}");
        assert!(kinds.iter().any(|k| k == "impl"), "kinds: {kinds:?}");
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
