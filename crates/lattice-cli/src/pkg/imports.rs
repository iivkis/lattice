//! String and content imports against the build list (SPEC §1.3.9, §3.1).
//!
//! The compiler never fetches. Before compilation, each non-path import in the
//! root sources is checked:
//!
//! * every string or content import carries an `as` alias (§3.1), otherwise
//!   `E1004/IMPORT_ALIAS` (the specification names no code for this case);
//! * a string import (`use "github.com/acme/x/y" as z;`) must name a root
//!   requirement, and the module must be present in the authority the build
//!   mode reads: the cache (`--mod=cache`) or `vendor/` (`--mod=vendor`);
//! * a content import (`use "#<tree hash>" as z;`) resolves to the unique
//!   build-list module with that tree hash: none is `E1004/UNKNOWN_IMPORT`,
//!   several `E1004/AMBIGUOUS_CONTENT_IMPORT`;
//! * in single-file mode (no manifest) there is no build list, so every such
//!   import is `E1004/UNKNOWN_IMPORT`, checked before the alias rule.

use super::cache_dir;
use super::cmd::VENDOR_MARKER;
use super::fetch::Ctx;
use crate::settings::Settings;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::{BuildMod, LockModule};
use lattice_ast::span::Span;
use lattice_ast::surface::{ItemKind, UseDecl};
use std::path::{Path, PathBuf};

/// Diagnostics for the non-path imports of the root sources; empty when all
/// resolve. `target` is the file being built in single-file mode.
pub fn check(st: &Settings, target: &Path, mode: Option<BuildMod>) -> Vec<Diagnostic> {
    let files: Vec<PathBuf> = match &st.source {
        Some(manifest) => {
            let root = manifest.parent().unwrap_or(Path::new("."));
            super::cmd::lat_files_of(root)
        }
        None => vec![target.to_path_buf()],
    };
    let effective = mode.unwrap_or(st.manifest.build_mod);
    let ctx = Ctx::new(cache_dir(), true);
    let root = st
        .source
        .as_ref()
        .and_then(|p| p.parent())
        .unwrap_or(Path::new("."));
    let mut out = Vec::new();
    for u in use_decls(&files) {
        let Some(import) = u.hash.clone() else {
            continue;
        };
        let content = import.starts_with('#');
        // §1.3 loader / §1.3.9: single-file mode has no build list, so any
        // string or content import is UNKNOWN_IMPORT, whether or not it has an alias.
        if st.source.is_none() {
            out.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    u.span,
                    format!(
                        "import \"{import}\" is not available in single-file mode: no build list (§1.3.9)"
                    ),
                )
                .with_subcode("UNKNOWN_IMPORT"),
            );
            continue;
        }
        if u.alias.is_none() {
            out.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    u.span,
                    format!("import \"{import}\" must carry an `as` alias (§3.1, §1.3.9)"),
                )
                .with_subcode("IMPORT_ALIAS"),
            );
            continue;
        }
        let lm = if content {
            match resolve_content(st, &import) {
                Ok(lm) => lm,
                Err(d) => {
                    out.push(d);
                    continue;
                }
            }
        } else {
            match resolve_string(st, &import) {
                Ok(lm) => lm,
                Err(d) => {
                    out.push(d);
                    continue;
                }
            }
        };
        if let Some(lm) = lm {
            out.extend(authority(&ctx, root, effective, lm));
        }
    }
    out
}

/// A content import: the unique build-list module with this tree hash.
/// `Ok(None)` means there is no lock to check against.
fn resolve_content<'a>(st: &'a Settings, hash: &str) -> Result<Option<&'a LockModule>, Diagnostic> {
    let Some(lock) = &st.lock else {
        return Err(unknown(hash, "is not in the build list (no lat.lock)"));
    };
    let mut found: Vec<&LockModule> = lock.modules.iter().filter(|m| m.tree == hash).collect();
    match found.len() {
        0 => Err(unknown(
            hash,
            "matches no module in the build list (§1.3.9)",
        )),
        1 => Ok(found.pop()),
        _ => Err(Diagnostic::new(
            ErrorCode::Name,
            Span::dummy(),
            format!("content import \"{hash}\" matches several modules in the build list"),
        )
        .with_subcode("AMBIGUOUS_CONTENT_IMPORT")),
    }
}

/// A string import: longest root requirement that is a prefix of the path,
/// then its lock entry. `Ok(None)` means there is no lock to check against.
fn resolve_string<'a>(
    st: &'a Settings,
    import: &str,
) -> Result<Option<&'a LockModule>, Diagnostic> {
    let req = st
        .manifest
        .dependencies
        .iter()
        .map(|(p, _, _)| p)
        .filter(|p| import == **p || import.starts_with(&format!("{p}/")))
        .max_by_key(|p| p.len());
    let Some(req) = req else {
        return Err(Diagnostic::new(
            ErrorCode::Name,
            Span::dummy(),
            format!("import \"{import}\" is not a root requirement in [dependencies] (§1.3.9)"),
        )
        .with_subcode("UNKNOWN_IMPORT"));
    };
    let Some(lock) = &st.lock else {
        return Ok(None);
    };
    match lock.modules.iter().find(|m| &m.path == req) {
        Some(lm) => Ok(Some(lm)),
        None => Err(Diagnostic::new(
            ErrorCode::Lock,
            Span::dummy(),
            format!("`{req}` is required but absent from lat.lock; run `lat mod tidy`"),
        )
        .with_subcode("LOCK_STALE")),
    }
}

fn unknown(import: &str, why: &str) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Name,
        Span::dummy(),
        format!("import \"{import}\" {why}"),
    )
    .with_subcode("UNKNOWN_IMPORT")
}

/// Whether the module's sources are present in the authority of this build.
fn authority(ctx: &Ctx, root: &Path, mode: BuildMod, lm: &LockModule) -> Vec<Diagnostic> {
    if lm.origin == "path" && mode == BuildMod::Cache {
        let dir = super::resolve::local_source(root, lm);
        if !dir.join("lat.toml").is_file() {
            return vec![Diagnostic::new(
                ErrorCode::Lock,
                Span::dummy(),
                format!(
                    "path module `{}` is missing; check its local_path in lat.lock",
                    lm.path
                ),
            )
            .with_subcode("SOURCE_MISSING")];
        }
        return Vec::new();
    }
    match mode {
        BuildMod::Cache => {
            let dir = ctx.src_dir(&lm.path, &lm.version);
            if super::fetch::read_marker(&dir).is_none() {
                return vec![Diagnostic::new(
                    ErrorCode::Lock,
                    Span::dummy(),
                    format!(
                        "`{}@{}` is not in the module cache; run `lat mod download`",
                        lm.path, lm.version
                    ),
                )
                .with_subcode("SOURCE_MISSING")];
            }
            Vec::new()
        }
        BuildMod::Vendor => {
            let vdir = root.join("vendor");
            if !vdir.join(VENDOR_MARKER).is_file() || !vdir.join(&lm.path).is_dir() {
                return vec![Diagnostic::new(
                    ErrorCode::Vendor,
                    Span::dummy(),
                    format!("`{}` is not vendored; run `lat mod vendor`", lm.path),
                )
                .with_subcode("VENDOR_MISMATCH")];
            }
            Vec::new()
        }
    }
}

/// Every `use` declaration of the given files, including inline modules.
fn use_decls(files: &[PathBuf]) -> Vec<UseDecl> {
    fn walk(kind: &ItemKind, out: &mut Vec<UseDecl>) {
        match kind {
            ItemKind::Use(u) => out.push(u.clone()),
            ItemKind::Mod(m) => {
                if let Some(items) = &m.items {
                    for i in items {
                        walk(&i.kind, out);
                    }
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    for f in files {
        let Ok(src) = std::fs::read_to_string(f) else {
            continue;
        };
        for item in &lattice_expand::parse_file(&src).items {
            walk(&item.kind, &mut out);
        }
    }
    out
}
