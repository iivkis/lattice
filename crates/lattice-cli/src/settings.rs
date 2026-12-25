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
use lattice_ast::manifest::{pkg_tree_hash, BuildMod, Executor, Lock, Manifest};
use lattice_ast::span::Span;
use std::path::{Path, PathBuf};

/// A resolved manifest, plus where it came from (for diagnostics and `--json`).
#[derive(Clone, Debug)]
pub struct Settings {
    pub manifest: Manifest,
    /// `None` means "no manifest found; §1.2 defaults are in force".
    pub source: Option<PathBuf>,
    /// The root `lat.lock`, if one sits next to the manifest (§1.3.7).
    pub lock: Option<Lock>,
}

impl Settings {
    pub fn defaults_for(target: &Path) -> Settings {
        Settings {
            manifest: Manifest::default_for(&default_name(target)),
            source: None,
            lock: None,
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
    let lock_path = path.parent().unwrap_or(Path::new(".")).join("lat.lock");
    let lock = if lock_path.is_file() {
        let text = std::fs::read_to_string(&lock_path).map_err(|e| {
            Diagnostic::new(
                ErrorCode::Lock,
                Span::dummy(),
                format!("cannot read `{}`: {e}", lock_path.display()),
            )
            .with_subcode("SOURCE_MISSING")
        })?;
        Some(Lock::parse(&text).map_err(|e| {
            Diagnostic::new(
                ErrorCode::Lock,
                Span::dummy(),
                format!("{}: {}", lock_path.display(), e.message),
            )
            .with_subcode("LOCK_STALE")
        })?)
    } else {
        None
    };
    Ok(Settings {
        manifest,
        source: Some(path),
        lock,
    })
}

/// §1.3.11 / §15.1.1: lock consistency runs before compilation for
/// `check`/`build`/`run`/`test`, whole-run fatal. A manifest whose requirements
/// changed without `lat mod tidy` is `E8004/LOCK_STALE`; `--mod=vendor` checks
/// `vendor/modules.txt` against the lock (`E8005/VENDOR_MISMATCH`).
pub fn check_lock(st: &Settings, mode: Option<BuildMod>) -> Result<(), Diagnostic> {
    let m = &st.manifest;
    let effective = mode.unwrap_or(m.build_mod);
    let fp = format!("#{}", m.requirements_fingerprint().hex);
    if let Some(lock) = &st.lock {
        if lock.fingerprint != fp {
            return Err(Diagnostic::new(
                ErrorCode::Lock,
                Span::dummy(),
                "lat.lock requirements fingerprint does not match lat.toml; run `lat mod tidy`",
            )
            .with_subcode("LOCK_STALE"));
        }
        for lm in &lock.modules {
            if lm.origin == "path" {
                // Path-replaced modules are hashed from the local tree at every
                // build (§1.3.7).
                let base = st
                    .source
                    .as_ref()
                    .and_then(|p| p.parent())
                    .unwrap_or(Path::new("."));
                let root = crate::pkg::resolve::local_source(base, lm);
                if !root.is_dir() {
                    return Err(Diagnostic::new(
                        ErrorCode::Lock,
                        Span::dummy(),
                        format!(
                            "path-replaced `{}` is missing at `{}`; check its local_path",
                            lm.path,
                            root.display()
                        ),
                    )
                    .with_subcode("SOURCE_MISSING"));
                }
                let have = pkg_tree_hash(&root)
                    .map(|h| format!("#{}", h.hex))
                    .unwrap_or_default();
                if have != lm.tree {
                    return Err(Diagnostic::new(
                        ErrorCode::Lock,
                        Span::dummy(),
                        format!(
                            "path-replaced `{}` changed since lat.lock; run `lat mod tidy`",
                            lm.path
                        ),
                    )
                    .with_subcode("LOCK_STALE"));
                }
            }
        }
    } else if !m.dependencies.is_empty() {
        return Err(Diagnostic::new(
            ErrorCode::Lock,
            Span::dummy(),
            "lat.toml has [dependencies] but lat.lock is missing; run `lat mod tidy`",
        )
        .with_subcode("LOCK_STALE"));
    }
    if effective == BuildMod::Vendor {
        let base = st
            .source
            .as_ref()
            .and_then(|p| p.parent())
            .unwrap_or(Path::new("."));
        let res = match &st.lock {
            Some(lock) => crate::pkg::cmd::vendor_matches(base, lock),
            None => Err("no lat.lock to vendor against".to_string()),
        };
        if let Err(m) = res {
            return Err(Diagnostic::new(
                ErrorCode::Vendor,
                Span::dummy(),
                format!("{m}; run `lat mod vendor`"),
            )
            .with_subcode("VENDOR_MISMATCH"));
        }
    }
    Ok(())
}

/// What `lat run` resolved: the §4.4 capability grant and the §1.2/§12.6
/// scheduling choice.
#[derive(Clone, Debug, PartialEq)]
pub struct RunSettings {
    pub executor: Executor,
    pub deterministic: bool,
    pub caps: Vec<String>,
}

/// Resolve `lat run` settings from the manifest and the command line.
///
/// §4.4: the runtime grant is a *subset* of `[capabilities] allowed` — `--caps`
/// may narrow it and may not exceed it (`E8002`); without `--caps` exactly the
/// manifest's allowance is granted. §12.6: `deterministic = true` means a
/// single-thread schedule, so it implies the `single` executor whether it came
/// from the manifest or from `--deterministic`.
pub fn resolve_run(
    st: &Settings,
    caps_flag: Option<&str>,
    deterministic_flag: bool,
) -> Result<RunSettings, Diagnostic> {
    let allowed = st.manifest.capabilities.clone();
    let caps: Vec<String> = match caps_flag {
        Some(csv) => csv
            .split(',')
            .filter(|s| !s.trim().is_empty())
            .map(|s| s.trim().to_string())
            .collect(),
        None => allowed.clone(),
    };
    if let Some(bad) = caps.iter().find(|c| !allowed.contains(c)) {
        let d = Diagnostic::new(
            ErrorCode::RuntimeCap,
            Span::dummy(),
            format!(
                "capability `{bad}` is not in the manifest's [capabilities] allowed {} (E8002)",
                if allowed.is_empty() {
                    "(empty)".to_string()
                } else {
                    format!("({})", allowed.join(", "))
                }
            ),
        )
        .with_subcode("CAP_GRANT");
        return Err(d);
    }
    let deterministic = deterministic_flag || st.manifest.deterministic;
    let executor = if deterministic {
        Executor::Single
    } else {
        st.manifest.executor
    };
    Ok(RunSettings {
        executor,
        deterministic,
        caps,
    })
}

fn manifest_diagnostic(path: &Path, e: &lattice_ast::manifest::TomlError) -> Diagnostic {
    let sub = if e.message.contains("UNKNOWN_FIELD") {
        "MANIFEST_UNKNOWN_FIELD"
    } else if e.message.contains("MANIFEST_FIELD") {
        "MANIFEST_FIELD"
    } else if e.message.contains("duplicate") {
        "MANIFEST_DUPLICATE"
    } else {
        "MANIFEST"
    };
    Diagnostic::new(
        ErrorCode::Parse,
        Span::dummy(),
        format!("{}: {}", path.display(), e.message),
    )
    .with_subcode(sub)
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
            "[package]\nname = \"p\"\nedition = \"3.0.6\"\nkind = \"lib\"\n\n[quality]\nprofile = \"standard\"\n\n\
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
    fn the_runtime_grant_defaults_to_the_manifest_allowance() {
        let root = tree("run-default");
        let st = load(&root.join("proj/src/main.lat")).expect("settings");
        let rs = resolve_run(&st, None, false).expect("resolve");
        assert_eq!(rs.caps, vec!["sql".to_string()]);
        assert_eq!(rs.executor, Executor::Single, "manifest says single");
        assert!(rs.deterministic, "manifest says deterministic");
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn a_grant_outside_the_allowance_is_e8002() {
        let root = tree("run-deny");
        let st = load(&root.join("proj/src/main.lat")).expect("settings");
        let err = resolve_run(&st, Some("net"), false).expect_err("net is not allowed");
        assert_eq!(err.code, ErrorCode::RuntimeCap);
        let ok = resolve_run(&st, Some("sql"), false).expect("sql is allowed");
        assert_eq!(ok.caps, vec!["sql".to_string()]);
        let _ = std::fs::remove_dir_all(&root);
    }

    #[test]
    fn deterministic_implies_the_single_executor() {
        let mut st = Settings::defaults_for(Path::new("x.lat"));
        st.manifest.executor = Executor::Multi;
        let rs = resolve_run(&st, None, false).expect("resolve");
        assert_eq!(rs.executor, Executor::Multi);
        assert!(!rs.deterministic);
        let rs = resolve_run(&st, None, true).expect("resolve");
        assert_eq!(rs.executor, Executor::Single);
        assert!(rs.deterministic);
    }

    #[test]
    fn a_missing_manifest_yields_the_chosen_defaults() {
        let s = load(Path::new("/nonexistent/place/x.lat")).expect("defaults");
        assert!(s.source.is_none());
        assert_eq!(s.manifest.profile.name(), "strict");
        assert_eq!(s.manifest.budget_steps, 20_000);
        assert_eq!(s.manifest.executor.name(), "multi");
        assert!(!s.manifest.deterministic);
    }
}
