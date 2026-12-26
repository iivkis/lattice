//! Queries, minimal version selection and lock construction (SPEC §1.3.2,
//! §1.3.5, §1.3.7).

use super::fetch::{self, Ctx, Remote};
use super::git;
use super::version::{self, Semver};
use super::{PkgError, PkgResult};
use lattice_ast::core::LOCK_FORMAT;
use lattice_ast::diag::ErrorCode;
use lattice_ast::manifest::{Lock, LockModule, Manifest};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

/// A selected module: its exact version, its commit, and its own requirements.
#[derive(Clone, Debug)]
pub struct Selected {
    pub path: String,
    pub version: String,
    pub commit: String,
    pub requires: Vec<(String, String)>,
    /// `None` for a Git module; otherwise the directory containing its manifest.
    pub local: Option<std::path::PathBuf>,
}

/// A requirement before resolution. `local` is relative to the directory of
/// the manifest that declared it.
#[derive(Clone, Debug)]
pub struct Requirement {
    pub path: String,
    pub version: String,
    pub local: Option<String>,
}

/// The build list plus the repository handles it was resolved from.
pub struct Graph {
    pub selected: BTreeMap<String, Selected>,
    pub remotes: BTreeMap<String, Remote>,
    /// Directory of the root manifest, used to make lock paths reproducible.
    pub base: std::path::PathBuf,
}

fn local_target(target: &str) -> bool {
    target.starts_with('.') || target.starts_with('/')
}

fn package_error(message: impl Into<String>) -> PkgError {
    PkgError::new(ErrorCode::Package, "PACKAGE", message)
}

pub fn validate_replacement(path: &str, target: &str) -> PkgResult<()> {
    if !lattice_ast::manifest::valid_module_path(path) {
        return Err(package_error(format!(
            "invalid replacement module path `{path}`"
        )));
    }
    if local_target(target) {
        if target.is_empty() {
            return Err(package_error(format!(
                "replacement for `{path}` has an empty path"
            )));
        }
        return Ok(());
    }
    let Some((module, version)) = target.split_once('@') else {
        return Err(package_error(format!(
            "replacement `{path}` must be a path or `module@version`"
        )));
    };
    if module != path || !lattice_ast::manifest::valid_module_path(module) {
        return Err(package_error(format!(
            "replacement `{path}` must name the same module or a local path"
        )));
    }
    if Semver::parse(version).is_none() {
        return Err(package_error(format!(
            "replacement `{target}` needs an exact version"
        )));
    }
    Ok(())
}

/// Root requirements, including path overrides and replacement syntax checks.
/// The resolver applies `[replace]` only while walking the graph; an unused
/// replacement does not create a module.
pub fn root_requirements(m: &Manifest) -> PkgResult<Vec<Requirement>> {
    let mut out = Vec::new();
    for (path, version, local) in &m.dependencies {
        if let Some(local) = local {
            if local.is_empty() {
                return Err(package_error(format!(
                    "path requirement `{path}` has an empty path"
                )));
            }
        }
        out.push(Requirement {
            path: path.clone(),
            version: version.clone(),
            local: local.clone(),
        });
    }
    for (path, target) in &m.replace {
        validate_replacement(path, target)?;
    }
    Ok(out)
}

fn read_local(root: &std::path::Path, expected: &str) -> PkgResult<Manifest> {
    let manifest_path = root.join("lat.toml");
    let text = std::fs::read_to_string(&manifest_path)
        .map_err(|e| package_error(format!("cannot read `{}`: {e}", manifest_path.display())))?;
    let manifest = Manifest::parse(&text)
        .map_err(|e| package_error(format!("{}: {}", manifest_path.display(), e.message)))?;
    if manifest.module != expected {
        return Err(package_error(format!(
            "`{}` declares module `{}`, expected `{expected}`",
            manifest_path.display(),
            manifest.module
        )));
    }
    Ok(manifest)
}

fn local_version(requested: &str, manifest: &Manifest) -> String {
    // A path-only dependency has the parser's `v0.0.0` placeholder. Use the
    // local package's version in that case; an explicit requirement remains the
    // version selected by the root graph.
    if requested == "v0.0.0" {
        if manifest.version.starts_with('v') {
            manifest.version.clone()
        } else {
            format!("v{}", manifest.version)
        }
    } else {
        requested.to_string()
    }
}

fn requirements_of(
    manifest: &Manifest,
    owner: &str,
    local_owner: bool,
    owner_dir: &std::path::Path,
    replacements: &BTreeMap<String, String>,
) -> PkgResult<Vec<Requirement>> {
    manifest
        .dependencies
        .iter()
        .map(|(path, version, local)| {
            if local.is_some() && !local_owner {
                // A Git checkout cannot be used as a relative path source until
                // it is installed. Refuse this case loudly rather than silently
                // fetching a different module or guessing a cache location.
                if !replacements.contains_key(path) {
                    return Err(package_error(format!(
                        "`{owner}` requires path module `{path}`; path requirements inside Git modules are not implemented"
                    )));
                }
            }
            let local = match (local, local_owner) {
                (Some(path), true) => {
                    let path = std::path::Path::new(path);
                    Some(if path.is_absolute() {
                        path.to_path_buf()
                    } else {
                        owner_dir.join(path)
                    }
                    .to_string_lossy()
                    .to_string())
                }
                (local, _) => local.clone(),
            };
            Ok(Requirement {
                path: path.clone(),
                version: version.clone(),
                local,
            })
        })
        .collect()
}

/// The version a query names (§1.3.2): none or `latest` = highest stable
/// admitted tag; `vX.Y.Z` = that tag; a branch or commit = its pseudo-version.
pub fn query(remote: &Remote, module: &str, q: Option<&str>) -> PkgResult<(String, String)> {
    let refs = git::refs(&remote.mirror).map_err(fetch::fetch_error)?;
    match q {
        None | Some("latest") => {
            let mut best: Option<(Semver, String)> = None;
            for (name, commit) in &refs.tags {
                let (Some(sv), Ok(_)) = (Semver::parse(name), commit) else {
                    continue;
                };
                if !sv.is_stable() || version::admits(module, name).is_err() {
                    continue;
                }
                if best.as_ref().map(|(b, _)| &sv > b).unwrap_or(true) {
                    best = Some((sv, name.clone()));
                }
            }
            let (_, v) = best.ok_or_else(|| {
                PkgError::new(
                    ErrorCode::Fetch,
                    "FETCH",
                    format!("`{module}` has no stable tag admitted by its major"),
                )
            })?;
            let commit = remote.commit_of(&v)?;
            Ok((v, commit))
        }
        Some(q) if Semver::parse(q).is_some() => {
            version::admits(module, q)
                .map_err(|m| PkgError::new(ErrorCode::Package, "VERSION_MAJOR_MISMATCH", m))?;
            let commit = remote.commit_of(q)?;
            Ok((q.to_string(), commit))
        }
        Some(q) => {
            let commit = if let Some(c) = refs.heads.get(q) {
                c.clone()
            } else if q.len() >= 7 && q.len() <= 40 && q.bytes().all(|b| b.is_ascii_hexdigit()) {
                git::resolve_commit(&remote.mirror, q).ok_or_else(|| {
                    PkgError::new(
                        ErrorCode::Fetch,
                        "FETCH",
                        format!("`{module}` has no commit {q}"),
                    )
                })?
            } else {
                return Err(PkgError::new(
                    ErrorCode::Fetch,
                    "FETCH",
                    format!("`{module}@{q}`: unresolved ref"),
                ));
            };
            let t = git::commit_time(&remote.mirror, &commit).map_err(fetch::fetch_error)?;
            let v = version::pseudo_version(version::pseudo_major(module), t, &commit);
            Ok((v, commit))
        }
    }
}

/// Minimal version selection (§1.3.5), with root-only path replacements.
///
/// A path requirement is read from its manifest and its own dependencies are
/// queued relative to that directory. Git requirements retain the existing MVS
/// behavior. A replacement is applied whenever its module is encountered,
/// including transitive requirements; it does not add an unused module.
pub fn resolve(
    ctx: &Ctx,
    roots: &[Requirement],
    replacements: &[(String, String)],
    base: &std::path::Path,
) -> PkgResult<Graph> {
    let replacement_map: BTreeMap<String, String> = replacements.iter().cloned().collect();
    let mut selected: BTreeMap<String, Selected> = BTreeMap::new();
    let mut remotes: BTreeMap<String, Remote> = BTreeMap::new();
    let mut queue: VecDeque<Requirement> = roots.iter().cloned().collect();
    let mut expanded = BTreeSet::<(String, String, Option<String>)>::new();

    while let Some(original) = queue.pop_front() {
        let req = if let Some(target) = replacement_map.get(&original.path) {
            if local_target(target) {
                Requirement {
                    path: original.path.clone(),
                    version: original.version.clone(),
                    local: Some(target.clone()),
                }
            } else {
                let (_, version) = target
                    .split_once('@')
                    .ok_or_else(|| package_error(format!("invalid replacement `{target}`")))?;
                Requirement {
                    path: original.path.clone(),
                    version: version.to_string(),
                    local: None,
                }
            }
        } else {
            original
        };

        let source_key = req.local.clone().map(|p| {
            let path = if std::path::Path::new(&p).is_absolute() {
                std::path::PathBuf::from(p)
            } else {
                base.join(p)
            };
            path.to_string_lossy().to_string()
        });
        let key = (req.path.clone(), req.version.clone(), source_key);
        if !expanded.insert(key) {
            continue;
        }
        if let Some(cur) = selected.get(&req.path) {
            let same_source = match (&cur.local, &req.local) {
                (None, None) => true,
                (Some(a), Some(b)) => {
                    let a = if std::path::Path::new(a).is_absolute() {
                        std::path::PathBuf::from(a)
                    } else {
                        base.join(a)
                    };
                    let b = if std::path::Path::new(b).is_absolute() {
                        std::path::PathBuf::from(b)
                    } else {
                        base.join(b)
                    };
                    a == b
                }
                _ => false,
            };
            let cur_version = Semver::parse(&cur.version);
            let req_version = Semver::parse(&req.version);
            if same_source
                && match (cur_version, req_version) {
                    (Some(a), Some(b)) => a >= b,
                    _ => cur.version >= req.version,
                }
            {
                continue;
            }
        }

        if let Some(local) = req.local.clone() {
            let root = if std::path::Path::new(&local).is_absolute() {
                std::path::PathBuf::from(local)
            } else {
                base.join(local)
            };
            let manifest = read_local(&root, &req.path)?;
            let version = local_version(&req.version, &manifest);
            version::admits(&req.path, &version)
                .map_err(|m| PkgError::new(ErrorCode::Package, "VERSION_MAJOR_MISMATCH", m))?;
            let requires = requirements_of(&manifest, &req.path, true, &root, &replacement_map)?;
            let requires_pairs = requires
                .iter()
                .map(|r| (r.path.clone(), r.version.clone()))
                .collect();
            for requirement in requires {
                queue.push_back(requirement);
            }
            selected.insert(
                req.path.clone(),
                Selected {
                    path: req.path,
                    version,
                    commit: String::new(),
                    requires: requires_pairs,
                    local: Some(root),
                },
            );
            continue;
        }

        version::admits(&req.path, &req.version)
            .map_err(|m| PkgError::new(ErrorCode::Package, "VERSION_MAJOR_MISMATCH", m))?;
        if !remotes.contains_key(&req.path) {
            let remote = fetch::open(ctx, &req.path)?;
            remotes.insert(req.path.clone(), remote);
        }
        let remote = &remotes[&req.path];
        let commit = remote.commit_of(&req.version)?;
        let manifest = remote.manifest_at(&commit)?;
        let requires = requirements_of(
            &manifest,
            &req.path,
            false,
            std::path::Path::new(""),
            &replacement_map,
        )?;
        let requires_pairs = requires
            .iter()
            .map(|r| (r.path.clone(), r.version.clone()))
            .collect();
        for requirement in requires {
            queue.push_back(requirement);
        }
        selected.insert(
            req.path.clone(),
            Selected {
                path: req.path,
                version: req.version,
                commit,
                requires: requires_pairs,
                local: None,
            },
        );
    }
    Ok(Graph {
        selected,
        remotes,
        base: base.to_path_buf(),
    })
}

fn relative_local(base: &std::path::Path, local: &std::path::Path) -> String {
    use std::path::Component;
    let base = std::fs::canonicalize(base).unwrap_or_else(|_| base.to_path_buf());
    let local = std::fs::canonicalize(local).unwrap_or_else(|_| local.to_path_buf());
    let base_parts: Vec<Component<'_>> = base.components().collect();
    let local_parts: Vec<Component<'_>> = local.components().collect();
    let common = base_parts
        .iter()
        .zip(local_parts.iter())
        .take_while(|(a, b)| a == b)
        .count();
    // Different filesystem roots cannot be expressed with `..` segments.
    if base_parts.first() != local_parts.first()
        || !matches!(
            base_parts.first(),
            Some(Component::RootDir) | Some(Component::Prefix(_))
        )
    {
        return local.to_string_lossy().to_string();
    }
    let mut out = std::path::PathBuf::new();
    for component in &base_parts[common..] {
        if matches!(component, Component::Normal(_)) {
            out.push("..");
        }
    }
    for component in &local_parts[common..] {
        out.push(component.as_os_str());
    }
    if out.as_os_str().is_empty() {
        out.push(".");
    }
    out.to_string_lossy().replace('\\', "/")
}

/// Install every selected Git module and hash every selected local module,
/// then build the lock (§1.3.7). `direct` is the set of root requirements.
pub fn build_lock(
    ctx: &Ctx,
    graph: &Graph,
    edition: &str,
    fingerprint: &str,
    direct: &BTreeSet<String>,
) -> PkgResult<Lock> {
    let mut modules = Vec::new();
    for sel in graph.selected.values() {
        let (commit, tree, origin, local_path) = if let Some(local) = &sel.local {
            (
                String::new(),
                fetch::tree_of(local)?,
                "path".to_string(),
                Some(relative_local(&graph.base, local)),
            )
        } else {
            let remote = &graph.remotes[&sel.path];
            let tree = fetch::install(ctx, remote, &sel.version, &sel.commit, None)?;
            (sel.commit.clone(), tree, "git".to_string(), None)
        };
        modules.push(LockModule {
            path: sel.path.clone(),
            version: sel.version.clone(),
            commit,
            tree,
            origin,
            local_path,
            indirect: !direct.contains(&sel.path),
            graph_only: false,
            requires: sel.requires.clone(),
        });
    }
    Ok(Lock {
        format: LOCK_FORMAT,
        edition: edition.to_string(),
        // Bundled-toolchain pseudo-module hash: not yet computed (D-39).
        stdlib_tree: format!("#{}", "0".repeat(64)),
        fingerprint: fingerprint.to_string(),
        modules,
    })
}

/// Directory of a path-origin lock module, relative to the root package when
/// its lock entry stores a relative `local_path`.
pub fn local_source(base: &std::path::Path, module: &LockModule) -> std::path::PathBuf {
    let path = module.local_path.as_deref().unwrap_or(&module.path);
    if std::path::Path::new(path).is_absolute() {
        std::path::PathBuf::from(path)
    } else {
        base.join(path)
    }
}

/// `#<hex>` fingerprint of the root requirements (§1.3.7).
pub fn fingerprint(m: &Manifest) -> String {
    format!("#{}", m.requirements_fingerprint().hex)
}
