//! The `core`/`std` index behind the §13 queries `LIST_STDLIB`, `LIST_TRAITS`,
//! `GET_SIGNATURE` and `GET_EXAMPLE`.
//!
//! Everything is read from the sources under the stdlib root with the real
//! parser. A signature is the source text of the item from its first token up
//! to its body (`{`) or terminator (`;`), with whitespace collapsed. Nothing is
//! typed in by hand, so the index cannot drift from the code it describes.

use lattice_ast::surface::{Item, ItemKind, TraitItem};
use std::path::{Path, PathBuf};

/// One `.lat` file of the stdlib tree.
#[derive(Clone, Debug)]
pub struct ModuleInfo {
    /// `core`, `std` or `stdx`: the first path component under the root.
    pub layer: String,
    /// The module path without extension, e.g. `core/traits`.
    pub module: String,
    /// Number of public items the module declares.
    pub items: usize,
}

/// One public item of the stdlib.
#[derive(Clone, Debug)]
pub struct Entry {
    pub module: String,
    pub kind: &'static str,
    pub name: String,
    pub signature: String,
    /// Method names of a trait, in declaration order (empty otherwise).
    pub methods: Vec<String>,
    /// The string of an `#[example(\"…\")]` attribute, when present.
    pub example: Option<String>,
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
        let before = index.entries.len();
        for item in &out.program.items {
            index_item(&src, &module, item, &mut index.entries);
        }
        index.modules.push(ModuleInfo {
            layer,
            module: module.clone(),
            items: index.entries.len() - before,
        });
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

fn index_item(src: &str, module: &str, item: &Item, out: &mut Vec<Entry>) {
    if !item.vis.is_public() {
        return;
    }
    let (kind, name, methods) = match &item.kind {
        ItemKind::Fn(f) => ("fn", f.name.name.clone(), Vec::new()),
        ItemKind::Struct(s) => ("struct", s.name.name.clone(), Vec::new()),
        ItemKind::Enum(e) => ("enum", e.name.name.clone(), Vec::new()),
        ItemKind::Opaque(o) => ("opaque", o.name.name.clone(), Vec::new()),
        ItemKind::TypeAlias(t) => ("type", t.name.name.clone(), Vec::new()),
        ItemKind::Const(c) => ("const", c.name.name.clone(), Vec::new()),
        ItemKind::Trait(t) => {
            let methods = t
                .items
                .iter()
                .filter_map(|i| match i {
                    TraitItem::Fn(f) => Some(f.name.name.clone()),
                    _ => None,
                })
                .collect();
            ("trait", t.name.name.clone(), methods)
        }
        // `impl` blocks name no item of their own; their methods are reached
        // through the type or trait they implement.
        ItemKind::Impl(_) => return,
        _ => return,
    };
    out.push(Entry {
        module: module.to_string(),
        kind,
        name,
        signature: signature_of(src, item),
        methods,
        example: example_of(item),
    });
}

/// The item's header text: from its first byte to the first `{` or `;`.
fn signature_of(src: &str, item: &Item) -> String {
    let start = (item.span.start as usize).min(src.len());
    let rest = &src[start..];
    let end = rest.find(['{', ';']).unwrap_or(rest.len());
    rest[..end].split_whitespace().collect::<Vec<_>>().join(" ")
}

/// `#[example("…")]`: the first string argument of the attribute.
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
    /// Find a public item by bare name (`Clone`) or by `module::name`
    /// (`core/traits::Clone` or `core::traits::Clone`).
    pub fn find(&self, path: &str) -> Option<&Entry> {
        let (module, name) = match path.rsplit_once("::") {
            Some((m, n)) => (Some(m.replace("::", "/")), n),
            None => (None, path),
        };
        self.entries
            .iter()
            .find(|e| e.name == name && module.as_ref().map_or(true, |m| &e.module == m))
    }
}
