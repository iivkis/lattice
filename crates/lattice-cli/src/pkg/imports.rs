//! String (module-path) imports against the build list (SPEC §1.3.9).
//!
//! The compiler never fetches. Before compilation, each string import in the
//! root sources must name a root requirement, and the module must be present
//! in the authority the build mode reads: the cache (`--mod=cache`) or
//! `vendor/` (`--mod=vendor`). A string import with no requirement, or in
//! single-file mode (no manifest), is `E1004/UNKNOWN_IMPORT`.

use super::cache_dir;
use super::cmd::{string_imports, VENDOR_MARKER};
use super::fetch::Ctx;
use crate::settings::Settings;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::BuildMod;
use lattice_ast::span::Span;
use std::path::{Path, PathBuf};

/// Diagnostics for the string imports of `files`; empty when all resolve.
/// `target` is the file being built in single-file mode.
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
    for import in string_imports(&files) {
        let req = st
            .manifest
            .dependencies
            .iter()
            .map(|(p, _, _)| p)
            .filter(|p| import == **p || import.starts_with(&format!("{p}/")))
            .max_by_key(|p| p.len());
        let Some(req) = req else {
            out.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    Span::dummy(),
                    format!(
                        "import \"{import}\" is not a root requirement in [dependencies] (§1.3.9)"
                    ),
                )
                .with_subcode("UNKNOWN_IMPORT"),
            );
            continue;
        };
        let Some(lock) = &st.lock else { continue };
        let Some(lm) = lock.modules.iter().find(|m| &m.path == req) else {
            out.push(
                Diagnostic::new(
                    ErrorCode::Lock,
                    Span::dummy(),
                    format!("`{req}` is required but absent from lat.lock; run `lat mod tidy`"),
                )
                .with_subcode("LOCK_STALE"),
            );
            continue;
        };
        match effective {
            BuildMod::Cache => {
                let dir = ctx.src_dir(&lm.path, &lm.version);
                if super::fetch::read_marker(&dir).is_none() {
                    out.push(
                        Diagnostic::new(
                            ErrorCode::Lock,
                            Span::dummy(),
                            format!(
                                "`{}@{}` is not in the module cache; run `lat mod download`",
                                lm.path, lm.version
                            ),
                        )
                        .with_subcode("SOURCE_MISSING"),
                    );
                }
            }
            BuildMod::Vendor => {
                let vdir = root.join("vendor");
                if !vdir.join(VENDOR_MARKER).is_file() || !vdir.join(&lm.path).is_dir() {
                    out.push(
                        Diagnostic::new(
                            ErrorCode::Vendor,
                            Span::dummy(),
                            format!("`{}` is not vendored; run `lat mod vendor`", lm.path),
                        )
                        .with_subcode("VENDOR_MISMATCH"),
                    );
                }
            }
        }
    }
    out
}
