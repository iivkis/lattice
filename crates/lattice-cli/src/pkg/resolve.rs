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
}

/// The build list plus the repository handles it was resolved from.
pub struct Graph {
    pub selected: BTreeMap<String, Selected>,
    pub remotes: BTreeMap<String, Remote>,
}

/// Root requirements that this build can honour: exact versions from
/// `[dependencies]`. Path requirements and `[replace]` are not implemented yet.
pub fn root_requirements(m: &Manifest) -> PkgResult<Vec<(String, String)>> {
    let mut out = Vec::new();
    for (path, version, local) in &m.dependencies {
        if local.is_some() {
            return Err(PkgError::new(
                ErrorCode::Fetch,
                "FETCH",
                format!("path requirement `{path}` is not implemented in this build (§1.3.6)"),
            ));
        }
        out.push((path.clone(), version.clone()));
    }
    if !m.replace.is_empty() {
        return Err(PkgError::new(
            ErrorCode::Fetch,
            "FETCH",
            "[replace] is not implemented in this build (§1.3.6)",
        ));
    }
    Ok(out)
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

/// Minimal version selection (§1.3.5): `selected[path]` is the maximum over all
/// requirements seen, and a selection that rises enqueues its requirements.
pub fn resolve(ctx: &Ctx, roots: &[(String, String)]) -> PkgResult<Graph> {
    let mut selected: BTreeMap<String, Selected> = BTreeMap::new();
    let mut remotes: BTreeMap<String, Remote> = BTreeMap::new();
    let mut queue: VecDeque<(String, String)> = roots.iter().cloned().collect();
    while let Some((path, v)) = queue.pop_front() {
        if let Some(cur) = selected.get(&path) {
            if Semver::parse(&cur.version) >= Semver::parse(&v) {
                continue;
            }
        }
        version::admits(&path, &v)
            .map_err(|m| PkgError::new(ErrorCode::Package, "VERSION_MAJOR_MISMATCH", m))?;
        if !remotes.contains_key(&path) {
            let r = fetch::open(ctx, &path)?;
            remotes.insert(path.clone(), r);
        }
        let remote = &remotes[&path];
        let commit = remote.commit_of(&v)?;
        let m = remote.manifest_at(&commit)?;
        let requires: Vec<(String, String)> = m
            .dependencies
            .iter()
            .map(|(p, ver, local)| {
                if local.is_some() {
                    Err(PkgError::new(
                        ErrorCode::Fetch,
                        "FETCH",
                        format!("`{path}` requires a path module; not implemented in this build"),
                    ))
                } else {
                    Ok((p.clone(), ver.clone()))
                }
            })
            .collect::<PkgResult<_>>()?;
        for r in &requires {
            queue.push_back(r.clone());
        }
        selected.insert(
            path.clone(),
            Selected {
                path,
                version: v,
                commit,
                requires,
            },
        );
    }
    Ok(Graph { selected, remotes })
}

/// Install every selected module and build the lock (§1.3.7). `direct` is the
/// set of root requirements; every other module is indirect.
pub fn build_lock(
    ctx: &Ctx,
    graph: &Graph,
    edition: &str,
    fingerprint: &str,
    direct: &BTreeSet<String>,
) -> PkgResult<Lock> {
    let mut modules = Vec::new();
    for sel in graph.selected.values() {
        let remote = &graph.remotes[&sel.path];
        let tree = fetch::install(ctx, remote, &sel.version, &sel.commit, None)?;
        modules.push(LockModule {
            path: sel.path.clone(),
            version: sel.version.clone(),
            commit: sel.commit.clone(),
            tree,
            origin: "git".to_string(),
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

/// The manifest's `[dependencies]` as `(path, version)` pairs.
pub fn deps_of(m: &Manifest) -> Vec<(String, String)> {
    m.dependencies
        .iter()
        .map(|(p, v, _)| (p.clone(), v.clone()))
        .collect()
}

/// `#<hex>` fingerprint of the root requirements (§1.3.7).
pub fn fingerprint(m: &Manifest) -> String {
    format!("#{}", m.requirements_fingerprint().hex)
}
