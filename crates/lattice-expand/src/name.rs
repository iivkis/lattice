//! Names, modules, visibility and coherence (SPEC §3.2).
//!
//! Visibility is a property of the declaration site; every resolved use gets a
//! `VisibilityCert` that the TCB re-checks (§6.1). Coherence: an
//! `impl Trait for Type` is legal only where `Trait` or `Type` is defined;
//! overlapping impls and duplicate definitions are `E1004`.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{Item, ItemKind, Path, UseDecl, Vis};
use lattice_ast::Span;
/// The visibility certificate for a use of `entry` from `use_site`.
#[cfg(test)]
fn visibility_cert(entry: &ItemEntry, use_site: &[String]) -> VisibilityCert {
    VisibilityCert {
        module: entry.module.clone(),
        item: entry.name.clone(),
        visibility: entry.vis_kind(),
        use_site: use_site.to_vec(),
    }
}

#[cfg(test)]
use lattice_core::{VisKind, VisibilityCert};
use std::collections::{BTreeMap, BTreeSet};

pub type ModulePath = Vec<String>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ItemClass {
    Fn,
    Struct,
    Enum,
    Trait,
    Impl,
    Opaque,
    TypeAlias,
    Const,
    Lemma,
    Macro,
    Syntax,
    ExternBlock,
    Use,
}

impl ItemClass {
    fn is_type_like(self) -> bool {
        matches!(
            self,
            ItemClass::Struct | ItemClass::Enum | ItemClass::Opaque | ItemClass::TypeAlias
        )
    }
}

#[derive(Clone, Debug)]
pub struct ItemEntry {
    pub module: ModulePath,
    pub name: String,
    pub vis: Vis,
    pub class: ItemClass,
    pub span: Span,
    /// Functions in an `extern "C"` block or `#[export]` items are honest roots.
    pub is_export: bool,
}

impl ItemEntry {
    pub fn path(&self) -> String {
        if self.module.is_empty() {
            self.name.clone()
        } else {
            format!("{}::{}", self.module.join("::"), self.name)
        }
    }
    #[cfg(test)]
    fn vis_kind(&self) -> VisKind {
        match self.vis {
            Vis::Pub => VisKind::Pub,
            Vis::PubCrate => VisKind::PubCrate,
            Vis::PubMod => VisKind::PubMod,
            Vis::Private => VisKind::Private,
        }
    }
}

#[derive(Clone, Debug)]
pub struct UseEntry {
    pub module: ModulePath,
    /// Segments of the imported path, e.g. `["std", "collections", "*"]`.
    pub path: Vec<String>,
    pub alias: Option<String>,
    pub glob: bool,
    /// content import (`use "#<hash>" as sql`)
    pub content_hash: Option<String>,
    pub eff: Vec<String>,
    pub span: Span,
}

/// Collected modules, items and imports of one compilation unit.
#[derive(Clone, Debug, Default)]
pub struct ModuleTree {
    /// Every module path that exists, including the root (`[]`).
    pub modules: BTreeSet<ModulePath>,
    pub items: Vec<ItemEntry>,
    pub uses: Vec<UseEntry>,
    /// trait name → canonical trait path, and impls per trait
    pub impls: Vec<ImplEntry>,
    /// How many extern blocks have been named so far (the `extern#N`
    /// counter — a running count like `impl#N`'s, never a block's own
    /// size: two one-function blocks in a module must not collide).
    pub extern_blocks: usize,
}

#[derive(Clone, Debug)]
pub struct ImplEntry {
    pub module: ModulePath,
    pub trait_path: Option<Path>,
    pub self_ty_name: Option<String>,
    pub span: Span,
    pub is_inherent: bool,
    /// Head of the trait's first type argument (`From[E]` → `E`).
    pub trait_arg: Option<String>,
    /// Head of the self type's first type argument (`Cap[clock]` → `clock`):
    /// the kind, when the self type is a kind-indexed family.
    pub self_kind: Option<String>,
}

impl ModuleTree {
    pub fn new() -> ModuleTree {
        let mut modules = BTreeSet::new();
        modules.insert(Vec::new());
        ModuleTree {
            modules,
            items: Vec::new(),
            uses: Vec::new(),
            impls: Vec::new(),
            extern_blocks: 0,
        }
    }

    pub fn find(&self, module: &[String], name: &str) -> Option<&ItemEntry> {
        self.items
            .iter()
            .find(|i| i.module == module && i.name == name)
    }

    pub fn functions(&self) -> impl Iterator<Item = &ItemEntry> {
        self.items.iter().filter(|i| i.class == ItemClass::Fn)
    }
}

/// Collect items (recursing through `mod` declarations) into a `ModuleTree`.
///
/// Duplicate definitions in the same module are `E1004/DUPLICATE_ITEM`.
pub fn collect(items: &[Item], module: &[String], out: &mut Vec<Diagnostic>) -> ModuleTree {
    let mut tree = ModuleTree::new();
    collect_into(items, module, &mut tree, out);
    tree
}

fn collect_into(
    items: &[Item],
    module: &[String],
    tree: &mut ModuleTree,
    out: &mut Vec<Diagnostic>,
) {
    for item in items {
        match &item.kind {
            ItemKind::Fn(f) => add(
                tree,
                out,
                module,
                &f.name.name,
                item.vis,
                ItemClass::Fn,
                item.span,
                has_export(&item.attrs),
            ),
            ItemKind::Struct(s) => add(
                tree,
                out,
                module,
                &s.name.name,
                item.vis,
                ItemClass::Struct,
                item.span,
                false,
            ),
            ItemKind::Field(f) => add(
                tree,
                out,
                module,
                &f.name.name,
                item.vis,
                ItemClass::Struct,
                item.span,
                false,
            ),
            ItemKind::Enum(e) => add(
                tree,
                out,
                module,
                &e.name.name,
                item.vis,
                ItemClass::Enum,
                item.span,
                false,
            ),
            ItemKind::Trait(t) => add(
                tree,
                out,
                module,
                &t.name.name,
                item.vis,
                ItemClass::Trait,
                item.span,
                false,
            ),
            ItemKind::Opaque(o) => add(
                tree,
                out,
                module,
                &o.name.name,
                item.vis,
                ItemClass::Opaque,
                item.span,
                false,
            ),
            ItemKind::TypeAlias(a) => add(
                tree,
                out,
                module,
                &a.name.name,
                item.vis,
                ItemClass::TypeAlias,
                item.span,
                false,
            ),
            ItemKind::Const(c) => add(
                tree,
                out,
                module,
                &c.name.name,
                item.vis,
                ItemClass::Const,
                item.span,
                false,
            ),
            ItemKind::Lemma(l) => add(
                tree,
                out,
                module,
                &l.name.name,
                item.vis,
                ItemClass::Lemma,
                item.span,
                false,
            ),
            ItemKind::Macro(m) => add(
                tree,
                out,
                module,
                &m.name.name,
                item.vis,
                ItemClass::Macro,
                item.span,
                false,
            ),
            ItemKind::Syntax(s) => add(
                tree,
                out,
                module,
                &s.name.name,
                item.vis,
                ItemClass::Syntax,
                item.span,
                false,
            ),
            ItemKind::Impl(i) => {
                let entry = ImplEntry {
                    module: module.to_vec(),
                    trait_path: i.trait_ref.as_ref().map(|(p, _, _)| p.clone()),
                    self_ty_name: Some(crate::types::head_name(&i.self_ty)),
                    span: i.span,
                    is_inherent: i.trait_ref.is_none(),
                    trait_arg: i.trait_ref.as_ref().and_then(|(_, args, _)| {
                        args.first().and_then(|a| match a {
                            lattice_ast::surface::TypeArg::Type(t) => {
                                Some(crate::types::head_name(t))
                            }
                            _ => None,
                        })
                    }),
                    self_kind: match &i.self_ty.kind {
                        lattice_ast::surface::TypeKind::Path { args, .. } => {
                            args.first().and_then(|a| match a {
                                lattice_ast::surface::TypeArg::Type(t) => {
                                    Some(crate::types::head_name(t))
                                }
                                _ => None,
                            })
                        }
                        _ => None,
                    },
                };
                tree.impls.push(entry);
                add(
                    tree,
                    out,
                    module,
                    &format!("impl#{}", tree.impls.len()),
                    Vis::Private,
                    ItemClass::Impl,
                    item.span,
                    false,
                );
            }
            ItemKind::Extern(b) => {
                // Numbered by a running count (like `impl#N` above), NOT
                // by the block's own item count: two blocks with the same
                // number of functions in one module (a one-function
                // `fcntl.h` block and a one-function `stdio.h` block)
                // used to collide as `extern#1` (DUPLICATE_ITEM, found by
                // the `std::sys::fs` path surface).
                tree.extern_blocks += 1;
                let sym = format!("extern#{}", tree.extern_blocks);
                add(
                    tree,
                    out,
                    module,
                    &sym,
                    Vis::Private,
                    ItemClass::ExternBlock,
                    item.span,
                    true,
                );
                for f in &b.items {
                    let export = f.attrs.iter().any(|a| a.name() == "export");
                    add(
                        tree,
                        out,
                        module,
                        &f.name.name,
                        Vis::Private,
                        ItemClass::Fn,
                        f.span,
                        export,
                    );
                }
            }
            ItemKind::Use(u) => {
                tree.uses.push(use_entry(module, u));
            }
            ItemKind::MacroInvoke { name, span, .. } => {
                out.push(
                    Diagnostic::new(
                        ErrorCode::Macro,
                        *span,
                        format!(
                            "macro invocation `{}!` must be expanded before item collection",
                            name.name
                        ),
                    )
                    .with_subcode("UNEXPANDED"),
                );
            }
            ItemKind::Mod(m) => {
                let mut child = module.to_vec();
                child.push(m.name.name.clone());
                tree.modules.insert(child.clone());
                add(
                    tree,
                    out,
                    module,
                    &m.name.name,
                    item.vis,
                    ItemClass::Use,
                    item.span,
                    false,
                );
                match &m.items {
                    Some(inner) => collect_into(inner, &child, tree, out),
                    // `mod x;` needs a module file. Loading one is the rest of
                    // D-06; treating it as an empty module would let a call
                    // through it resolve to nothing and still check.
                    None => out.push(
                        Diagnostic::new(
                            ErrorCode::Parse,
                            item.span,
                            format!(
                                "`mod {};` needs a module file: external modules are not loaded (D-06)",
                                m.name.name
                            ),
                        )
                        .with_subcode("MODULE_FILE"),
                    ),
                }
            }
        }
    }
}

fn has_export(attrs: &[lattice_ast::surface::Attr]) -> bool {
    attrs.iter().any(|a| a.name() == "export")
}

#[allow(clippy::too_many_arguments)] // the lowering context is passed explicitly
fn add(
    tree: &mut ModuleTree,
    out: &mut Vec<Diagnostic>,
    module: &[String],
    name: &str,
    vis: Vis,
    class: ItemClass,
    span: Span,
    is_export: bool,
) {
    if tree.find(module, name).is_some() && class != ItemClass::Impl {
        out.push(
            Diagnostic::new(
                ErrorCode::Name,
                span,
                format!("duplicate definition of `{name}` in this module"),
            )
            .with_subcode("DUPLICATE_ITEM"),
        );
        return;
    }
    tree.items.push(ItemEntry {
        module: module.to_vec(),
        name: name.to_string(),
        vis,
        class,
        span,
        is_export,
    });
}

fn use_entry(module: &[String], u: &UseDecl) -> UseEntry {
    let segs: Vec<String> = u
        .path
        .as_ref()
        .map(|p| p.segments.iter().map(|i| i.name.clone()).collect())
        .unwrap_or_default();
    let glob = segs.last().map(|s| s == "*").unwrap_or(false);
    UseEntry {
        module: module.to_vec(),
        path: segs,
        alias: u.alias.as_ref().map(|i| i.name.clone()),
        glob,
        content_hash: u.hash.clone(),
        eff: u
            .eff
            .as_ref()
            .map(|e| e.caps.iter().map(|c| c.name.clone()).collect())
            .unwrap_or_default(),
        span: u.span,
    }
}

/// Resolve a bare name visible from `module`: the module itself, then its
/// ancestors (Rust-like lexical scoping is not claimed; LATTICE uses
/// module-local + explicit `use`, §3.2).
pub fn resolve<'a>(tree: &'a ModuleTree, module: &[String], name: &str) -> Option<&'a ItemEntry> {
    if let Some(e) = tree.find(module, name) {
        return Some(e);
    }
    for u in tree.uses.iter().filter(|u| u.module == module) {
        let last = u.path.last().map(|s| s.as_str()).unwrap_or("");
        let bound = u.alias.clone().unwrap_or_else(|| last.to_string());
        if bound == name && !u.content_hash.is_some() {
            let mut target = u.path.clone();
            if let Some(t) = target.last_mut() {
                if *t == "*" {
                    // glob: resolved lazily through `resolve_glob`
                    continue;
                }
            }
            let mut prefix = u.module.clone();
            prefix.extend(u.path.iter().take(u.path.len().saturating_sub(1)).cloned());
            let target_name = u.path.last().cloned().unwrap_or_default();
            if let Some(e) = tree.find(&prefix, &target_name) {
                return Some(e);
            }
            if let Some(e) = tree.find(&[], &target_name) {
                return Some(e);
            }
        }
    }
    // glob imports of traits/types
    for u in tree.uses.iter().filter(|u| u.module == module && u.glob) {
        let mut prefix = u.path.clone();
        prefix.pop();
        let mut p = u.module.clone();
        p.extend(prefix);
        if let Some(e) = tree.find(&p, name) {
            if e.class.is_type_like() || e.class == ItemClass::Trait {
                return Some(e);
            }
        }
    }
    None
}

/// Coherence for `impl` blocks (§3.2): the impl must live where the trait or the
/// type is defined, and no two impls may overlap for the same `(trait, type)`.
pub fn check_coherence(tree: &ModuleTree, out: &mut Vec<Diagnostic>) {
    let mut seen: BTreeMap<(String, String), Span> = BTreeMap::new();
    for imp in &tree.impls {
        let trait_name = imp.trait_path.as_ref().map(|p| {
            p.segments
                .last()
                .map(|i| i.name.clone())
                .unwrap_or_default()
        });
        let self_ty = imp.self_ty_name.clone().unwrap_or_default();
        // The sys handler types are sealed to `std::sys` (`docs/TESTABILITY.md`
        // §2 rule 2): an `impl` on `Cap[k]` *is* the system instantiation of
        // the kind, and a program that writes one in its own module shadows
        // the handler a facade's `&Cap[k]` resolves to — the token would
        // answer to a second, user-written implementation of the world. The
        // sealed module is `std::sys` once linked; checked standalone (the
        // library audit checks each `std` file as its own program) the same
        // items sit under the kind's own module name, which is the same
        // declaration seen without the link prefix — both are the handler's
        // home, and a program module spelled exactly like it is mimicry the
        // resolution order already answers (the spliced handler registers
        // after the program's own items).
        let sealed_home = (imp.module.len() >= 2
            && imp.module[0] == "std"
            && imp.module[1] == "sys")
            || (imp.module.len() == 1 && imp.self_kind.as_deref() == Some(imp.module[0].as_str()));
        if self_ty == "Cap" && !sealed_home {
            out.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    imp.span,
                    "an `impl` on `Cap[k]` is the sealed sys handler of the kind \
                     (`std::sys`); a program may not implement on the capability token",
                )
                .with_subcode("COHERENCE"),
            );
            continue;
        }
        if let Some(tn) = &trait_name {
            let trait_def = tree
                .items
                .iter()
                .find(|i| i.class == ItemClass::Trait && i.name == *tn);
            let type_def = tree
                .items
                .iter()
                .filter(|i| i.class.is_type_like() && i.name == self_ty)
                .min_by_key(|i| i.module != imp.module);
            let here_ok = [trait_def, type_def]
                .into_iter()
                .flatten()
                .any(|d| d.module == imp.module);
            if trait_def.is_some() && type_def.is_some() && !here_ok {
                out.push(
                    Diagnostic::new(
                        ErrorCode::Name,
                        imp.span,
                        format!(
                            "impl of `{tn}` for `{self_ty}` must appear in the module defining the trait or the type"
                        ),
                    )
                    .with_subcode("COHERENCE"),
                );
            }
            let qualified_self = if imp.module.is_empty() {
                self_ty.clone()
            } else {
                format!("{}::{self_ty}", imp.module.join("::"))
            };
            let key = (
                match &imp.trait_arg {
                    Some(a) => format!("{tn}[{a}]"),
                    None => tn.clone(),
                },
                qualified_self,
            );
            if let Some(prev) = seen.get(&key) {
                if *prev != imp.span {
                    out.push(
                        Diagnostic::new(
                            ErrorCode::Name,
                            imp.span,
                            format!("overlapping impl of `{tn}` for `{self_ty}`"),
                        )
                        .with_subcode("OVERLAP"),
                    );
                }
            } else {
                seen.insert(key, imp.span);
            }
        } else if let Some(td) = tree
            .items
            .iter()
            .filter(|i| i.class.is_type_like() && i.name == self_ty)
            .min_by_key(|i| i.module != imp.module)
        {
            // The namesake defined beside the impl is the impl's type (the
            // D-119 shadow: a user's `Mem` in a submodule beside the
            // standard one, whose inherent impls splice in beside it);
            // only when no namesake lives here is the impl misplaced.
            if td.module != imp.module {
                out.push(
                    Diagnostic::new(
                        ErrorCode::Name,
                        imp.span,
                        format!(
                            "inherent impl of `{self_ty}` must appear where the type is defined"
                        ),
                    )
                    .with_subcode("COHERENCE"),
                );
            }
        }
    }
}

/// Glob imports may only bring traits and types into scope (§3.2, `E1004`).
pub fn check_glob_imports(tree: &ModuleTree, out: &mut Vec<Diagnostic>) {
    for u in tree.uses.iter().filter(|u| u.glob) {
        if u.content_hash.is_some() {
            out.push(
                Diagnostic::new(ErrorCode::Name, u.span, "content imports cannot be globbed")
                    .with_subcode("GLOB"),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_file;

    fn parse(src: &str) -> Vec<Item> {
        let file = parse_file(src);
        assert!(
            file.diagnostics.is_empty(),
            "parse diagnostics: {:?}",
            file.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        file.items
    }

    #[test]
    fn collects_modules_and_items() {
        let items = parse("fn a() {} mod inner { pub fn b() {} }\npub struct S { x: u64 }\n");
        let mut diags = Vec::new();
        let tree = collect(&items, &[], &mut diags);
        assert!(diags.is_empty());
        assert!(tree.find(&[], "a").is_some());
        assert!(tree.find(&["inner".to_string()], "b").is_some());
        assert_eq!(
            tree.find(&["inner".to_string()], "b").unwrap().vis,
            Vis::Pub
        );
        assert_eq!(tree.find(&[], "S").unwrap().vis, Vis::Pub);
    }

    #[test]
    fn duplicate_item_is_rejected() {
        let items = parse("fn a() {} fn a() {}\n");
        let mut diags = Vec::new();
        let _ = collect(&items, &[], &mut diags);
        assert_eq!(diags.len(), 1);
        assert_eq!(diags[0].subcode, Some("DUPLICATE_ITEM"));
    }

    #[test]
    fn impl_coherence_is_enforced() {
        let items = parse("trait T { }\nstruct S { x: u64 }\nmod other { impl T for S { } }\n");
        let mut diags = Vec::new();
        let tree = collect(&items, &[], &mut diags);
        check_coherence(&tree, &mut diags);
        assert!(
            diags.iter().any(|d| d.subcode == Some("COHERENCE")),
            "expected coherence diagnostic, got {diags:?}"
        );
    }

    #[test]
    fn inherent_impl_matches_its_own_namesake() {
        // Two types share a short name in different modules (the D-119
        // shadow: a user's `Mem` beside the standard one). The inherent
        // impl belongs to the namesake defined in its own module, not to
        // whichever type registered first.
        let items = parse(
            "mod inner { struct S { x: u64 } }\nmod home { struct S { y: u64 } impl S { fn m(&self) -> u64 { 0u64 } } }\n",
        );
        let mut diags = Vec::new();
        let tree = collect(&items, &[], &mut diags);
        check_coherence(&tree, &mut diags);
        assert!(
            !diags.iter().any(|d| d.subcode == Some("COHERENCE")),
            "expected no coherence diagnostic, got {diags:?}"
        );
    }

    #[test]
    fn inherent_impl_away_from_every_namesake_is_refused() {
        let items =
            parse("struct S { x: u64 }\nmod other { impl S { fn m(&self) -> u64 { 0u64 } } }\n");
        let mut diags = Vec::new();
        let tree = collect(&items, &[], &mut diags);
        check_coherence(&tree, &mut diags);
        assert!(
            diags.iter().any(|d| d.subcode == Some("COHERENCE")),
            "expected coherence diagnostic, got {diags:?}"
        );
    }

    #[test]
    fn visibility_certs_track_declaration_site() {
        let items = parse("mod m { fn private_fn() {} pub(crate) fn shared() {} }\n");
        let mut diags = Vec::new();
        let tree = collect(&items, &[], &mut diags);
        // Use sites are crate-qualified paths, so `m::other` is in `m`'s crate.
        let p = tree.find(&["m".to_string()], "private_fn").unwrap();
        let cert = visibility_cert(p, &["m".to_string(), "other".to_string()]);
        assert!(lattice_core::check_visibility(&cert).is_err());
        let s = tree.find(&["m".to_string()], "shared").unwrap();
        let cert = visibility_cert(s, &["m".to_string(), "other".to_string()]);
        assert!(lattice_core::check_visibility(&cert).is_ok());
        // `pub(crate)` is not visible from another crate.
        let cert = visibility_cert(s, &["elsewhere".to_string()]);
        assert!(lattice_core::check_visibility(&cert).is_err());
        let cert = visibility_cert(p, &["elsewhere".to_string()]);
        assert!(lattice_core::check_visibility(&cert).is_err());
    }
}
