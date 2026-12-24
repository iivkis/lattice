//! The one manifest loader (`lat.toml`, SPEC §1.2) used by `check`, `build`,
//! `run` and `test`.
//!
//! Before this module each command worked on a single file and the manifest was
//! parsed but never read (D-06): `[quality] profile`, `[solver] budget_steps`,
//! `[runtime] executor`/`deterministic`, `[capabilities] allowed` and
//! `[package] kind` had no effect. Now they are resolved once, by the same code,
//! for every command — a manifest cannot mean one thing to `check` and another
//! to `run`.
//!
//! **Search order.** Starting at the target (its directory if it is a file, the
//! directory itself otherwise), walk upwards to the filesystem root and take the
//! first `lat.toml`. This is also how a string argument works: `lat check
//! lat.toml` and `lat check src/main.lat` inside the same tree resolve to the
//! same manifest.
//!
//! **No manifest is not an error.** §1.2's defaults apply
//! (`Manifest::default_for`): profile `strict`, executor `multi`, deterministic
//! `false`, capabilities `stdio`/`env`/`clock`, solver budget 20 000 steps.
//!
//! **Broken manifest is a diagnostic, never a panic.** The TOML subset parser
//! and `Manifest::parse` return a `TomlError` with a line and a message; it
//! becomes `E1002` at that line.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::Manifest;
use lattice_ast::span::Span;
use std::path::{Path, PathBuf};

/// A resolved manifest, plus where it came from (for diagnostics and `--json`).
#[derive(Clone, Debug)]
pub struct Settings {
    pub manifest: Manifest,
    /// `None` means "no manifest found; §1.2 defaults are in force".
    pub source: Option<PathBuf>,
}

impl Settings {
    pub fn defaults_for(target: &Path) -> Settings {
        Settings {
            manifest: Manifest::default_for(&default_name(target)),
            source: None,
        }
    }
}

/// Package name used when there is no manifest: the target's file stem, or the
/// directory name.
fn default_name(target: &Path) -> String {
    let stem = target
        .file_stem()
        .or_else(|| target.file_name())
        .map(|s| s.to_string_lossy().to_string())
        .unwrap_or_else(|| "package".to_string());
    stem
}

/// The first `lat.toml` from `target` upwards, or `None`. `target` may be a file
/// or a directory; a path that does not exist is treated as a file name.
pub fn find_manifest(target: &Path) -> Option<PathBuf> {
    let mut dir: PathBuf = if target.is_dir() {
        target.to_path_buf()
    } else {
        target
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .map(|p| p.to_path_buf())
            .unwrap_or_else(|| PathBuf::from("."))
    };
    // A relative path with no parent component still searches from "." upward.
    if dir.as_os_str().is_empty() {
        dir = PathBuf::from(".");
    }
    let start = std::fs::canonicalize(&dir).unwrap_or(dir);
    let mut cur: Option<&Path> = Some(start.as_path());
    while let Some(d) = cur {
        let candidate = d.join("lat.toml");
        if candidate.is_file() {
            return Some(candidate);
        }
        cur = d.parent();
    }
    None
}

/// Resolve the manifest for `target`, or the §1.2 defaults.
pub fn load(target: &Path) -> Result<Settings, Diagnostic> {
    let Some(path) = find_manifest(target) else {
        return Ok(Settings::defaults_for(target));
    };
    let text = std::fs::read_to_string(&path).map_err(|e| {
        Diagnostic::new(
            ErrorCode::Lex,
            Span::dummy(),
            format!("cannot read `{}`: {e}", path.display()),
        )
        .with_subcode("IO")
    })?;
    let manifest = Manifest::parse(&text).map_err(|e| manifest_diagnostic(&path, &e))?;
    Ok(Settings {
        manifest,
        source: Some(path),
    })
}

fn manifest_diagnostic(path: &Path, e: &lattice_ast::manifest::TomlError) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Parse,
        Span::dummy(),
        format!("{}: {}", path.display(), e.message),
    )
    .with_subcode("MANIFEST")
}

#[cfg(test)]
mod tests {
    use super::*;

    fn tree(tag: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("lat-manifest-{}-{tag}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(dir.join("proj/src")).unwrap();
        std::fs::write(
            dir.join("proj/lat.toml"),
            "[package]\nname = \"p\"\nkind = \"lib\"\n\n[quality]\nprofile = \"standard\"\n\n\
             [solver]\nbudget_steps = 512\n\n[runtime]\nexecutor = \"single\"\ndeterministic = true\n\n\
             [capabilities]\nallowed = [\"sql\"]\n",
        )
        .unwrap();
        std::fs::write(dir.join("proj/src/main.lat"), "fn main() {}\n").unwrap();
        std::fs::canonicalize(&dir).unwrap_or(dir)
    }

    #[test]
    fn the_manifest_is_found_by_walking_up_from_a_file() {
        const NAME: &str = "walk";
        let root = tree(NAME);
        let found = find_manifest(&root.join("proj/src/main.lat")).expect("manifest");
        assert_eq!(found, root.join("proj/lat.toml"));
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn the_manifest_is_found_from_its_own_path_and_from_a_directory() {
        const NAME: &str = "own";
        let root = tree(NAME);
        assert_eq!(
            find_manifest(&root.join("proj/lat.toml")),
            Some(root.join("proj/lat.toml"))
        );
        assert_eq!(
            find_manifest(&root.join("proj/src")),
            Some(root.join("proj/lat.toml"))
        );
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn every_setting_is_read() {
        const NAME: &str = "read";
        let root = tree(NAME);
        let s = load(&root.join("proj/src/main.lat")).expect("settings");
        assert_eq!(s.manifest.profile.name(), "standard");
        assert_eq!(s.manifest.kind, lattice_ast::manifest::PackageKind::Lib);
        assert_eq!(s.manifest.budget_steps, 512);
        assert_eq!(s.manifest.executor.name(), "single");
        assert!(s.manifest.deterministic);
        assert_eq!(s.manifest.capabilities, vec!["sql".to_string()]);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_missing_manifest_yields_the_spec_defaults() {
        let s = load(Path::new("/nonexistent/place/x.lat")).expect("defaults");
        assert!(s.source.is_none());
        assert_eq!(s.manifest.profile.name(), "strict");
        assert_eq!(s.manifest.budget_steps, 20_000);
        assert_eq!(s.manifest.executor.name(), "multi");
        assert!(!s.manifest.deterministic);
    }
}
