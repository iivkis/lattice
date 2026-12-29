//! Loading external modules into the program (SPEC §1.3.9, §1.3.11).
//!
//! The compiler never fetches: it reads the authority the build mode names —
//! the module cache (`--mod=cache`) or `vendor/` (`--mod=vendor`) — plus the
//! local directories of `origin = "path"` modules. What it does with those
//! sources is the point of this module: a string import stops being a check and
//! becomes a module in the program.
//!
//! **How a package is attached.** `use "github.com/acme/httpie/client" as c;`
//! resolves by the longest module prefix in the lock's build list
//! (`github.com/acme/httpie`), and the rest of the path names the package
//! directory inside that module (`client/`). The `.lat` files **directly in
//! that directory** are parsed and attached as `mod c { … }` at the import
//! site, so:
//!
//! * `c::call()` resolves through the ordinary module machinery — the same one
//!   that already resolves `mod name;` file modules — not through a second name
//!   resolver;
//! * the dependency is a crate of its own for the visibility rule: the root's
//!   module is `[]` and the dependency's is `["c", …]`, so `check_visibility`
//!   *would* keep `pub(crate)` inside it — that is the shape §1.3.1 means by
//!   "module boundaries are the trust boundary". The rule itself is not
//!   enforced by any gate yet (a private item of a dependency is reachable by
//!   its qualified path, as it already was for a plain `mod`): `DEVIATIONS.md`
//!   D-103, pinned by `a_dependency_s_private_item_is_reachable_today`;
//! * a package's own `mod x;`, and a package's own string imports, resolve
//!   relative to the package — recursively, with a cycle guard
//!   (`E1006/PACKAGE_CYCLE`).
//!
//! **Why not splice only the items that are called** (the way `stdlib_link`
//! does): the standard library is a closed table known before expansion, while
//! a dependency is open source the resolver has no index of. Attaching the
//! package is also the honest scope: what is checked is what the lock pins.
//!
//! **Named residue.** Spans of a dependency's items are byte offsets into *that
//! file*, while the analysis carries one source text, so a diagnostic inside a
//! dependency body points at the wrong place in the root file. Every message
//! produced here names the file; diagnostics produced later inside a body do
//! not (`DEVIATIONS.md` D-39, residue 13).
//!
//! **What is not loaded.** Content imports beyond the module-root package
//! (`use "#<tree>" as x;` attaches the module root), and dependents of a
//! *transitively* required module that is not in the root's build list — the
//! latter is `E1004/UNKNOWN_IMPORT`, as §1.3.9 requires.

use super::{cache_dir, resolve};
use crate::settings::Settings;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::BuildMod;
use lattice_ast::span::Span;
use lattice_ast::surface::{Ident, Item, ItemKind, ModDecl, Vis};
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// One module of the build list, resolved to the directory its sources live in
/// under the current build mode.
#[derive(Clone, Debug)]
pub struct ModuleSrc {
    pub path: String,
    /// The `#<hex>` tree the lock pins, so a content import can name a module.
    pub tree: String,
    pub dir: PathBuf,
}

/// The build list as directories. Absent when there is no manifest or no lock:
/// then there is no build list, and every string import is
/// `E1004/UNKNOWN_IMPORT` — which `imports::check` reports before this runs.
#[derive(Clone, Debug)]
pub struct Sources {
    pub modules: Vec<ModuleSrc>,
}

impl Sources {
    /// The build list in the mode this build reads (§1.3.11): the cache, or
    /// `vendor/`. Path modules live where their `local_path` says, in both modes.
    pub fn from_settings(st: &Settings, mode: Option<BuildMod>) -> Option<Sources> {
        let manifest_path = st.source.as_ref()?;
        let lock = st.lock.as_ref()?;
        let root = manifest_path.parent()?.to_path_buf();
        let mode = mode.unwrap_or(st.manifest.build_mod);
        let cache = cache_dir();
        let modules = lock
            .modules
            .iter()
            .map(|m| ModuleSrc {
                path: m.path.clone(),
                tree: m.tree.clone(),
                dir: if m.origin == "path" {
                    resolve::local_source(&root, m)
                } else if mode == BuildMod::Vendor {
                    root.join("vendor").join(&m.path)
                } else {
                    cache.join("src").join(format!("{}@{}", m.path, m.version))
                },
            })
            .collect();
        Some(Sources { modules })
    }

    /// The module a string import belongs to: the longest module path that is
    /// the import or a `/`-prefix of it (§1.3.9). `None` is `UNAVAILABLE`.
    fn resolve(&self, import: &str) -> Option<(&ModuleSrc, String)> {
        let m = self
            .modules
            .iter()
            .filter(|m| import == m.path || import.starts_with(&format!("{}/", m.path)))
            .max_by_key(|m| m.path.len())?;
        let rest = import[m.path.len()..].trim_start_matches('/');
        Some((m, rest.to_string()))
    }

    /// The module whose pinned tree is `tree`, for a content import.
    fn by_tree(&self, tree: &str) -> Option<&ModuleSrc> {
        self.modules.iter().find(|m| m.tree == tree)
    }
}

/// Attach every string and content import of `items` as a module (§1.3.9), and
/// return the module paths that came from packages (in the shape the visibility
/// check wants: `["h"]`, or `["a", "b"]` for an import inside module `a`).
/// Diagnostics are whole-run fatal: a dependency that does not parse, or whose
/// package is absent from the authority, is a rejection, never a skipped import.
pub fn attach(items: &mut Vec<Item>, src: &Sources, out: &mut Vec<Diagnostic>) -> Vec<Vec<String>> {
    let mut stack: Vec<PathBuf> = Vec::new();
    let mut externs = Vec::new();
    attach_in(items, src, &mut stack, &mut Vec::new(), &mut externs, out);
    externs
}

fn attach_in(
    items: &mut Vec<Item>,
    src: &Sources,
    stack: &mut Vec<PathBuf>,
    scope: &mut Vec<String>,
    externs: &mut Vec<Vec<String>>,
    out: &mut Vec<Diagnostic>,
) {
    let mut extra: Vec<Item> = Vec::new();
    let mut claimed: BTreeSet<String> = items
        .iter()
        .filter_map(|i| match &i.kind {
            ItemKind::Mod(m) => Some(m.name.name.clone()),
            _ => None,
        })
        .collect();
    for item in items.iter_mut() {
        match &mut item.kind {
            ItemKind::Mod(m) => {
                let name = m.name.name.clone();
                if let Some(inner) = &mut m.items {
                    scope.push(name);
                    attach_in(inner, src, stack, scope, externs, out);
                    scope.pop();
                }
            }
            ItemKind::Use(u) => {
                let Some(hash) = u.hash.clone() else {
                    continue; // `use std::…` is a path import, not a module
                };
                let Some(alias) = u.alias.as_ref().map(|a| a.name.clone()) else {
                    continue; // no alias: `imports::check` already refused it
                };
                // A second spelling of the same binding in one scope is not an
                // error: the first one is the module, the rest are inert.
                if !claimed.insert(alias.clone()) {
                    continue;
                }
                let span = u.span;
                let package = if let Some(tree) = hash.strip_prefix('#') {
                    content_package(src, tree, span, stack, out)
                } else {
                    string_package(src, &hash, span, stack, out)
                };
                match package {
                    Some(files) => {
                        let mut path = scope.clone();
                        path.push(alias.clone());
                        externs.push(path);
                        extra.push(module_item(&alias, files, span))
                    }
                    // The binding stays unclaimed: a failed import must not
                    // hide a second, successful spelling of the same alias.
                    None => {
                        claimed.remove(&alias);
                    }
                }
            }
            _ => {}
        }
    }
    items.extend(extra);
}

fn module_item(alias: &str, items: Vec<Item>, span: Span) -> Item {
    Item {
        attrs: Vec::new(),
        vis: Vis::Pub,
        kind: ItemKind::Mod(ModDecl {
            name: Ident::new(alias, span),
            items: Some(items),
            span,
        }),
        span,
    }
}

/// The package's items, or `None` when a diagnostic was produced. A package with
/// no `.lat` files is an empty module, not an error: it exists and publishes
/// nothing to call.
type Package = Option<Vec<Item>>;

fn content_package(
    src: &Sources,
    tree: &str,
    span: Span,
    stack: &mut Vec<PathBuf>,
    out: &mut Vec<Diagnostic>,
) -> Package {
    let Some(m) = src.by_tree(&format!("#{tree}")) else {
        out.push(
            Diagnostic::new(
                ErrorCode::Name,
                span,
                format!("content import \"#{tree}\" matches no module in the build list (§1.3.9)"),
            )
            .with_subcode("UNKNOWN_IMPORT"),
        );
        return None;
    };
    package_of(src, m, "", &format!("#{tree}"), span, stack, out)
}

fn string_package(
    src: &Sources,
    import: &str,
    span: Span,
    stack: &mut Vec<PathBuf>,
    out: &mut Vec<Diagnostic>,
) -> Package {
    let Some((m, rest)) = src.resolve(import) else {
        out.push(
            Diagnostic::new(
                ErrorCode::Name,
                span,
                format!("import \"{import}\" names no module in the build list (§1.3.9)"),
            )
            .with_subcode("UNKNOWN_IMPORT"),
        );
        return None;
    };
    let m = m.clone();
    package_of(src, &m, &rest, import, span, stack, out)
}

fn package_of(
    src: &Sources,
    m: &ModuleSrc,
    rest: &str,
    import: &str,
    span: Span,
    stack: &mut Vec<PathBuf>,
    out: &mut Vec<Diagnostic>,
) -> Package {
    let dir = if rest.is_empty() {
        m.dir.clone()
    } else {
        m.dir.join(rest)
    };
    if !dir.is_dir() {
        out.push(
            Diagnostic::new(
                ErrorCode::Package,
                span,
                format!(
                    "module `{}` has no package `{}`: `{}` does not exist (§1.3.1)",
                    m.path,
                    if rest.is_empty() { "." } else { rest },
                    dir.display()
                ),
            )
            .with_subcode("MODULE_NOT_FOUND"),
        );
        return None;
    }
    // A package that imports itself — directly or through a chain — is a cycle,
    // not a recursion: modules are values of the build list, not templates.
    let canonical = std::fs::canonicalize(&dir).unwrap_or_else(|_| dir.clone());
    if stack.contains(&canonical) {
        out.push(
            Diagnostic::new(
                ErrorCode::Package,
                span,
                format!(
                    "import cycle: `{import}` is already being loaded ({} → {import}) (§1.3.14)",
                    stack
                        .iter()
                        .map(|p| p.display().to_string())
                        .collect::<Vec<_>>()
                        .join(" → ")
                ),
            )
            .with_subcode("PACKAGE_CYCLE"),
        );
        return None;
    }
    let files = package_sources(&dir);
    stack.push(canonical);
    let mut items: Vec<Item> = Vec::new();
    for file in files {
        let text = match std::fs::read_to_string(&file) {
            Ok(t) => t,
            Err(e) => {
                out.push(
                    Diagnostic::new(
                        ErrorCode::Lex,
                        span,
                        format!("cannot read `{}`: {e}", file.display()),
                    )
                    .with_subcode("IO"),
                );
                continue;
            }
        };
        let mut parsed = lattice_expand::parse_file(&text);
        for d in parsed.diagnostics.drain(..) {
            out.push(in_file(d, &file));
        }
        // A package's own `mod x;` resolves against the package directory, the
        // same rule as §3.2 for any other file.
        crate::pipeline::load_module_files(
            &mut parsed.items,
            file.parent().unwrap_or(Path::new(".")),
            out,
        );
        items.extend(parsed.items);
    }
    // The package's own string imports: selection is not re-run (§1.3.5), but the
    // sources of a selected module may import another selected one, and those
    // imports load the same way.
    attach_in(
        &mut items,
        src,
        stack,
        &mut Vec::new(),
        &mut Vec::new(),
        out,
    );
    stack.pop();
    Some(items)
}

/// The `.lat` files **directly in** `dir`, sorted: a directory is a package, and
/// a subdirectory is a different package (§1.3.1) — it is reached by its own
/// import, or by a `mod x;` inside this package.
fn package_sources(dir: &Path) -> Vec<PathBuf> {
    let mut out: Vec<PathBuf> = match std::fs::read_dir(dir) {
        Ok(rd) => rd
            .filter_map(|e| e.ok())
            .map(|e| e.path())
            .filter(|p| p.is_file() && p.extension().is_some_and(|e| e == "lat"))
            .collect(),
        Err(_) => Vec::new(),
    };
    out.sort();
    out
}

/// Prefix a dependency's diagnostic with the file it came from: the span points
/// into that file, while the analysis carries one source text (module docs).
fn in_file(mut d: Diagnostic, file: &Path) -> Diagnostic {
    d.message = format!("{}: {}", file.display(), d.message);
    d
}
