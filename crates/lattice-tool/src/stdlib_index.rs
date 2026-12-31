//! The `core`/`std` index behind the §13 queries `LIST_STDLIB`, `LIST_TRAITS`,
//! `GET_SIGNATURE` and `GET_EXAMPLE`.
//!
//! Everything is read from the sources under the stdlib root with the real
//! parser. A signature is the source text of the item from its first token up
//! to its body (`{`) or terminator (`;`), with whitespace collapsed. Nothing is
//! typed in by hand, so the index cannot drift from the code it describes.
//!
//! §13 asks that *every* public item be discoverable, which includes the items
//! that do not live at file scope: nested `mod` blocks add their path to the
//! module, and the methods of a trait or of an `impl` block get an entry whose
//! `container` is the trait or the type. A method is therefore reachable as
//! `module::Container::method` as well as by the shorter `Container::method`
//! spelling, and a type is never shadowed by one of its own methods.

use lattice_ast::surface::{ImplItem, Item, ItemKind, TraitItem, Type, TypeKind};
use std::path::{Path, PathBuf};

/// One `.lat` file, or one nested `mod` inside such a file, of the stdlib tree.
#[derive(Clone, Debug)]
pub struct ModuleInfo {
    /// `core`, `std` or `stdx`: the first path component under the root.
    pub layer: String,
    /// The module path without extension, e.g. `core/traits`.
    pub module: String,
    /// Number of public items this module itself declares (nested modules count
    /// their own declarations, not their children's).
    pub items: usize,
}

/// One public item of the stdlib.
#[derive(Clone, Debug)]
pub struct Entry {
    pub module: String,
    /// The trait or type a method belongs to; `None` for an item at module scope.
    pub container: Option<String>,
    pub kind: &'static str,
    pub name: String,
    pub signature: String,
    /// Method names of a trait, in declaration order (empty otherwise).
    pub methods: Vec<String>,
    /// The string of an `#[example("…")]` attribute, when present.
    pub example: Option<String>,
    /// The caps of the declared `eff(...)` clause; `None` when the item has no
    /// `eff` clause at all (which is different from `eff()`: no effects).
    pub eff: Option<Vec<String>>,
    /// The declared `cost(...)` bounds as `(dimension, source text)`, in source
    /// order, e.g. `("time", "2")`. Empty when the item declares no cost.
    pub cost: Vec<(String, String)>,
}

impl Entry {
    /// The full `module::Container::name` path §13 answers with.
    pub fn path(&self) -> String {
        let mut out = self.module.replace('/', "::");
        if let Some(container) = &self.container {
            out.push_str("::");
            out.push_str(container);
        }
        out.push_str("::");
        out.push_str(&self.name);
        out
    }
}

#[derive(Clone, Debug, Default)]
pub struct Index {
    pub modules: Vec<ModuleInfo>,
    pub entries: Vec<Entry>,
}

/// Walk `root` (sorted, deterministic), parse every `.lat` file and index its
/// public items. A parse error in any stdlib file is an error, not a skip.
pub fn build(root: &Path) -> Result<Index, String> {
    let mut files = Vec::new();
    collect(root, &mut files)
        .map_err(|e| format!("cannot read stdlib `{}`: {e}", root.display()))?;
    files.sort();
    let mut index = Index::default();
    for file in files {
        let rel = file.strip_prefix(root).unwrap_or(&file);
        let module = rel.with_extension("").to_string_lossy().replace('\\', "/");
        let layer = module.split('/').next().unwrap_or("").to_string();
        let src = std::fs::read_to_string(&file)
            .map_err(|e| format!("cannot read `{}`: {e}", file.display()))?;
        let out = lattice_parser::parse_program(0, &src);
        if let Some(d) = out.diagnostics.first() {
            return Err(format!(
                "stdlib file `{}` does not parse: {}",
                file.display(),
                d.message
            ));
        }
        index_items(&src, &module, &layer, &out.program.items, &mut index);
    }
    // D-131 Ф1: examples live as files under `<workspace>/examples/<mirror>.lat`
    // (a sibling of `stdlib`, so the index of stdlib modules stays clean).
    // Inline `#[example]` attributes still take precedence during the
    // transition, so the index can be built from either form.
    if let Some(examples) = root.parent().map(|p| p.join("examples")) {
        for entry in &mut index.entries {
            if entry.example.is_none() {
                entry.example = crate::examples::load(&examples, &entry.path());
            }
        }
    }
    Ok(index)
}

fn collect(dir: &Path, out: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            collect(&path, out)?;
        } else if path.extension().is_some_and(|e| e == "lat") {
            out.push(path);
        }
    }
    Ok(())
}

/// Index one scope's items. A nested `mod` becomes its own module whose path
/// extends this one; it is indexed after this scope so that a module's own item
/// count never includes its children's.
fn index_items(src: &str, module: &str, layer: &str, items: &[Item], index: &mut Index) {
    let before = index.entries.len();
    let mut nested = Vec::new();
    for item in items {
        if let ItemKind::Mod(m) = &item.kind {
            if let Some(inner) = &m.items {
                nested.push((m.name.name.clone(), inner.clone()));
            }
            continue;
        }
        index_item(src, module, item, index);
    }
    index.modules.push(ModuleInfo {
        layer: layer.to_string(),
        module: module.to_string(),
        items: index.entries.len() - before,
    });
    for (name, inner) in nested {
        let path = format!("{module}/{name}");
        index_items(src, &path, layer, &inner, index);
    }
}

fn index_item(src: &str, module: &str, item: &Item, index: &mut Index) {
    let (eff, cost) = clauses_of(src, item);
    let entry = |container: Option<String>,
                 kind: &'static str,
                 name: String,
                 signature: String,
                 methods: Vec<String>,
                 example: Option<String>| Entry {
        module: module.to_string(),
        container,
        kind,
        name,
        signature,
        methods,
        example,
        eff: eff.clone(),
        cost: cost.clone(),
    };
    match &item.kind {
        // The header starts at the item, not at the `fn` keyword: `pub` is part
        // of what a reader has to see.
        ItemKind::Fn(f) => index.entries.push(entry(
            None,
            "fn",
            f.name.name.clone(),
            signature_at(src, item.span),
            Vec::new(),
            example_of(item),
        )),
        ItemKind::Struct(s) => index.entries.push(entry(
            None,
            "struct",
            s.name.name.clone(),
            signature_at(src, item.span),
            Vec::new(),
            example_of(item),
        )),
        ItemKind::Enum(e) => index.entries.push(entry(
            None,
            "enum",
            e.name.name.clone(),
            signature_at(src, item.span),
            Vec::new(),
            example_of(item),
        )),
        ItemKind::Opaque(o) => index.entries.push(entry(
            None,
            "opaque",
            o.name.name.clone(),
            signature_at(src, item.span),
            Vec::new(),
            example_of(item),
        )),
        ItemKind::TypeAlias(t) => index.entries.push(entry(
            None,
            "type",
            t.name.name.clone(),
            signature_at(src, item.span),
            Vec::new(),
            example_of(item),
        )),
        ItemKind::Const(c) => index.entries.push(entry(
            None,
            "const",
            c.name.name.clone(),
            signature_at(src, item.span),
            Vec::new(),
            example_of(item),
        )),
        ItemKind::Trait(t) => {
            if !item.vis.is_public() {
                return;
            }
            let container = t.name.name.clone();
            let methods: Vec<String> = t
                .items
                .iter()
                .filter_map(|i| match i {
                    TraitItem::Fn(f) => Some(f.name.name.clone()),
                    _ => None,
                })
                .collect();
            index.entries.push(entry(
                None,
                "trait",
                container.clone(),
                signature_at(src, item.span),
                methods,
                example_of(item),
            ));
            // A trait's methods are public elements of their own: they are what
            // an implementor has to provide, so `GET_SIGNATURE` must reach them
            // without the reader parsing the trait header.
            for inner in &t.items {
                let (kind, name, span) = match inner {
                    TraitItem::Fn(f) => ("method", f.name.name.clone(), f.span),
                    TraitItem::Const(c) => ("const", c.name.name.clone(), c.span),
                    TraitItem::AssocType { name, span, .. } => ("type", name.name.clone(), *span),
                    TraitItem::Lemma(l) => ("lemma", l.name.name.clone(), l.span),
                };
                index.entries.push(entry(
                    Some(container.clone()),
                    kind,
                    name,
                    signature_at(src, span),
                    Vec::new(),
                    None,
                ));
            }
        }
        ItemKind::Impl(i) => {
            let Some(container) = type_head(&i.self_ty) else {
                return;
            };
            for inner in &i.items {
                let (kind, name, span) = match inner {
                    ImplItem::Fn(f) => ("method", f.name.name.clone(), f.span),
                    ImplItem::Const(c) => ("const", c.name.name.clone(), c.span),
                    ImplItem::AssocTypeDef { name, span, .. } => ("type", name.name.clone(), *span),
                };
                index.entries.push(entry(
                    Some(container.clone()),
                    kind,
                    name,
                    signature_at(src, span),
                    Vec::new(),
                    None,
                ));
            }
        }
        _ => {}
    }
}

/// The head name of a type: the last segment of its path, through `own`/`&`.
fn type_head(ty: &Type) -> Option<String> {
    match &ty.kind {
        TypeKind::Path { path, .. } => path.segments.last().map(|s| s.name.clone()),
        TypeKind::Own(inner) | TypeKind::Slice(inner) => type_head(inner),
        TypeKind::Borrow { inner, .. } => type_head(inner),
        _ => None,
    }
}

/// The item's header text: from its first byte to the first `{` or `;`.
fn signature_at(src: &str, span: lattice_ast::Span) -> String {
    let start = (span.start as usize).min(src.len());
    let rest = &src[start..];
    let end = rest.find(['{', ';']).unwrap_or(rest.len());
    rest[..end].split_whitespace().collect::<Vec<_>>().join(" ")
}

/// The declared `eff`/`cost` clauses of an item, as `(eff, cost)`.
///
/// Only a function has them: a type, a const or a trait header may not declare
/// a cost, so the answer for those is `(None, [])` rather than an error. The
/// cost expressions are sliced out of the source by span, so the index reports
/// what the file says instead of a re-rendering of it.
fn clauses_of(src: &str, item: &Item) -> (Option<Vec<String>>, Vec<(String, String)>) {
    let clauses = match &item.kind {
        ItemKind::Fn(f) => &f.clauses,
        ItemKind::Impl(i) => {
            return (None, {
                let mut out = Vec::new();
                for inner in &i.items {
                    if let ImplItem::Fn(f) = inner {
                        for b in &f.clauses.cost {
                            out.push((cost_dim(&b.dim), text_at(src, b.expr.span)));
                        }
                    }
                }
                out
            })
        }
        _ => return (None, Vec::new()),
    };
    let eff = clauses
        .eff
        .as_ref()
        .map(|e| e.caps.iter().map(|c| c.name.clone()).collect::<Vec<_>>());
    let cost = clauses
        .cost
        .iter()
        .map(|b| (cost_dim(&b.dim), text_at(src, b.expr.span)))
        .collect();
    (eff, cost)
}

/// The §4.7 dimension spelled the way the clause writes it.
fn cost_dim(dim: &lattice_ast::surface::CostDim) -> String {
    match dim {
        lattice_ast::surface::CostDim::Time => "time",
        lattice_ast::surface::CostDim::Work => "work",
        lattice_ast::surface::CostDim::Mem => "mem",
        lattice_ast::surface::CostDim::Span => "span",
        lattice_ast::surface::CostDim::Model => "model",
    }
    .to_string()
}

/// The source text of a span, whitespace-collapsed.
fn text_at(src: &str, span: lattice_ast::Span) -> String {
    let start = (span.start as usize).min(src.len());
    let end = (span.end as usize).min(src.len()).max(start);
    src[start..end]
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ")
}

/// `#[example("…)]`: the first string argument of the attribute.
fn example_of(item: &Item) -> Option<String> {
    item.attrs.iter().find_map(|a| {
        if a.name() != "example" {
            return None;
        }
        match a {
            lattice_ast::surface::Attr::Plain { args, .. } => args.iter().find_map(|x| match x {
                lattice_ast::surface::AttrArg::Lit(lattice_ast::surface::AttrValue::Str(s)) => {
                    Some(s.clone())
                }
                _ => None,
            }),
            _ => None,
        }
    })
}

impl Index {
    /// Find a public item by its §13 path.
    ///
    /// Accepted spellings, longest module first: `module::Container::name`
    /// (`core::traits::Clone::clone`), `Container::name` (`Clone::clone`), and
    /// `module::name` / `name`. A bare or module-qualified name never resolves to
    /// a method, so adding a method cannot shadow the type it belongs to.
    pub fn find(&self, path: &str) -> Option<&Entry> {
        let segments: Vec<&str> = path.split("::").collect();
        let name = *segments.last()?;
        let head = &segments[..segments.len() - 1];
        for take in (0..=head.len()).rev() {
            // Everything before the container is the module; the segment right
            // after it names the container and must be exactly one segment.
            if take + 1 < head.len() {
                continue;
            }
            let module = (take > 0).then(|| head[..take].join("/"));
            let container = (take < head.len()).then(|| head[take]);
            let found = self.entries.iter().find(|e| {
                e.name == name
                    && e.container.as_deref() == container
                    && module.as_ref().is_none_or(|m| &e.module == m)
            });
            if found.is_some() {
                return found;
            }
        }
        None
    }
}
