//! Repository discovery, manifests at a commit, and installs into the cache
//! (SPEC §1.3.1, §1.3.7, §1.3.8).
//!
//! The cache holds one read-only directory per `module@version` with a
//! `.latmod-complete` marker (commit + tree). An install is checkout → hash →
//! copy into a temporary directory → rename. A marker that disagrees with the
//! recomputed tree is never used.

use super::git::{self, GitErr};
use super::version::{self, split_suffix};
use super::{PkgError, PkgResult};
use lattice_ast::core::SUPPORTED_EDITIONS;
use lattice_ast::diag::ErrorCode;
use lattice_ast::manifest::{package_files, pkg_tree_hash, Manifest};
use std::cell::RefCell;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

pub const MARKER: &str = ".latmod-complete";

/// One resolution session: the cache, the network policy, and which mirrors
/// were already refreshed (each mirror is refreshed at most once per run).
pub struct Ctx {
    pub cache: PathBuf,
    pub offline: bool,
    refreshed: RefCell<BTreeSet<String>>,
}

impl Ctx {
    pub fn new(cache: PathBuf, offline: bool) -> Ctx {
        Ctx {
            cache,
            offline,
            refreshed: RefCell::new(BTreeSet::new()),
        }
    }

    pub fn src_dir(&self, module: &str, version: &str) -> PathBuf {
        self.cache.join("src").join(format!("{module}@{version}"))
    }

    fn mirror_path(&self, url: &str) -> PathBuf {
        self.cache
            .join("git")
            .join(format!("{}.git", hex(&lattice_ast::sha256(url.as_bytes()))))
    }
}

fn hex(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

/// Where a module lives in its repository.
pub struct Remote {
    pub module: String,
    /// Package path of the module inside the repository; empty at the root.
    pub subdir: String,
    pub mirror: PathBuf,
}

/// Map a GitErr to the diagnostic family used for network failures.
pub fn fetch_error(e: GitErr) -> PkgError {
    match e {
        GitErr::NoGit => PkgError::new(
            ErrorCode::Fetch,
            "NO_GIT",
            "missing `git`: lat mod needs system git on PATH (§1.3.8)",
        ),
        GitErr::Failed(m) => PkgError::new(ErrorCode::Fetch, "FETCH", format!("git failed: {m}")),
    }
}

/// Repository candidates for `module`, longest first (§1.3.1).
pub fn candidates(module: &str) -> Vec<(String, String)> {
    let (p, _) = split_suffix(module);
    let segs: Vec<&str> = p.split('/').collect();
    let mut out = Vec::new();
    for n in (3..=segs.len()).rev() {
        out.push((segs[..n].join("/"), segs[n..].join("/")));
    }
    out
}

/// Find the repository that holds `module`. The first candidate whose mirror
/// opens wins; the manifest is checked per version by `manifest_at`.
pub fn open(ctx: &Ctx, module: &str) -> PkgResult<Remote> {
    let first = module.split('/').next().unwrap_or("");
    if !first.contains('.') {
        return Err(PkgError::new(
            ErrorCode::Package,
            "MODULE_NOT_FOUND",
            format!("`{module}` is a local module name; it is never fetched"),
        ));
    }
    for (root, subdir) in candidates(module) {
        for url in [format!("https://{root}"), format!("https://{root}.git")] {
            let mirror = ctx.mirror_path(&url);
            if ctx.offline {
                if mirror.join("HEAD").is_file() {
                    return Ok(Remote {
                        module: module.to_string(),
                        subdir,
                        mirror,
                    });
                }
                continue;
            }
            let refresh = ctx.refreshed.borrow_mut().insert(url.clone());
            match git::ensure_mirror(&mirror, &url, refresh) {
                Ok(()) => {
                    return Ok(Remote {
                        module: module.to_string(),
                        subdir,
                        mirror,
                    })
                }
                Err(GitErr::NoGit) => return Err(fetch_error(GitErr::NoGit)),
                Err(GitErr::Failed(_)) => continue,
            }
        }
    }
    if ctx.offline {
        return Err(PkgError::new(
            ErrorCode::Fetch,
            "OFFLINE_MISSING",
            format!("`{module}` is not in the module cache and --offline is set"),
        ));
    }
    Err(PkgError::new(
        ErrorCode::Package,
        "MODULE_NOT_FOUND",
        format!("no repository holds `{module}`"),
    ))
}

impl Remote {
    /// The module's manifest at `commit`, checked against §1.3.3.
    pub fn manifest_at(&self, commit: &str) -> PkgResult<Manifest> {
        let path = if self.subdir.is_empty() {
            "lat.toml".to_string()
        } else {
            format!("{}/lat.toml", self.subdir)
        };
        let text = git::show(&self.mirror, commit, &path).ok_or_else(|| {
            PkgError::new(
                ErrorCode::Package,
                "MODULE_NOT_FOUND",
                format!("`{}` has no {path} at {commit}", self.module),
            )
        })?;
        let m = Manifest::parse(&text).map_err(|e| {
            PkgError::new(
                ErrorCode::Parse,
                "MANIFEST_FIELD",
                format!("{path} at {commit}: {}", e.message),
            )
        })?;
        if m.module != self.module {
            return Err(PkgError::new(
                ErrorCode::Package,
                "MODULE_NOT_FOUND",
                format!(
                    "{path} at {commit} declares module `{}`, expected `{}`",
                    m.module, self.module
                ),
            ));
        }
        if !SUPPORTED_EDITIONS.contains(&m.edition.as_str()) {
            return Err(PkgError::new(
                ErrorCode::Package,
                "EDITION_UNSUPPORTED",
                format!("`{}` declares edition `{}`", self.module, m.edition),
            ));
        }
        Ok(m)
    }

    /// The commit a version names: a pseudo-version by its 12-hex prefix, a
    /// tag otherwise.
    pub fn commit_of(&self, version: &str) -> PkgResult<String> {
        if let Some(prefix) = version::pseudo_prefix(version) {
            return git::resolve_commit(&self.mirror, &prefix).ok_or_else(|| {
                PkgError::new(
                    ErrorCode::Fetch,
                    "FETCH",
                    format!(
                        "pseudo-version {version} names no commit of `{}`",
                        self.module
                    ),
                )
            });
        }
        let refs = git::refs(&self.mirror).map_err(fetch_error)?;
        match refs.tags.get(version) {
            Some(Ok(c)) => Ok(c.clone()),
            Some(Err(why)) => Err(PkgError::new(
                ErrorCode::Package,
                "BAD_TAG",
                format!("`{}` {why}", self.module),
            )),
            None => Err(PkgError::new(
                ErrorCode::Fetch,
                "FETCH",
                format!("`{}` has no tag {version}", self.module),
            )),
        }
    }
}

/// `(commit, tree)` recorded in an installed directory's marker.
pub fn read_marker(dir: &Path) -> Option<(String, String)> {
    let text = std::fs::read_to_string(dir.join(MARKER)).ok()?;
    let mut commit = None;
    let mut tree = None;
    for line in text.lines() {
        if let Some(c) = line.strip_prefix("commit=") {
            commit = Some(c.to_string());
        } else if let Some(t) = line.strip_prefix("tree=") {
            tree = Some(t.to_string());
        }
    }
    Some((commit?, tree?))
}

/// The tree hash (`#<hex>`) of the package at `root`, with symlinks refused.
pub fn tree_of(root: &Path) -> PkgResult<String> {
    pkg_tree_hash(root)
        .map(|h| format!("#{}", h.hex))
        .map_err(|m| {
            if m.contains("PACKAGE_SYMLINK") {
                PkgError::new(ErrorCode::Package, "PACKAGE_SYMLINK", m)
            } else {
                PkgError::new(ErrorCode::Fetch, "FETCH", m)
            }
        })
}

/// Install `module@version` at `commit` into the cache and return its tree.
/// With `expected`, a tree that differs is `E8004/HASH_MISMATCH` and nothing
/// is installed. A valid existing entry is reused.
pub fn install(
    ctx: &Ctx,
    remote: &Remote,
    version: &str,
    commit: &str,
    expected: Option<&str>,
) -> PkgResult<String> {
    let dir = ctx.src_dir(&remote.module, version);
    if let Some((c, t)) = read_marker(&dir) {
        if c == commit && tree_of(&dir).ok().as_deref() == Some(t.as_str()) {
            check_expected(&remote.module, &t, expected)?;
            return Ok(t);
        }
    }
    if ctx.offline {
        return Err(PkgError::new(
            ErrorCode::Fetch,
            "OFFLINE_MISSING",
            format!("`{}@{version}` is not in the module cache", remote.module),
        ));
    }
    let work = ctx.cache.join("tmp").join(format!(
        "{}-{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0)
    ));
    let result = (|| -> PkgResult<String> {
        std::fs::create_dir_all(&work).map_err(io_err)?;
        let co = work.join("checkout");
        git::checkout(&remote.mirror, commit, &co).map_err(fetch_error)?;
        let root = if remote.subdir.is_empty() {
            co.clone()
        } else {
            co.join(&remote.subdir)
        };
        if !root.join("lat.toml").is_file() {
            return Err(PkgError::new(
                ErrorCode::Package,
                "MODULE_NOT_FOUND",
                format!("`{}` has no lat.toml at {commit}", remote.module),
            ));
        }
        let tree = tree_of(&root)?;
        check_expected(&remote.module, &tree, expected)?;
        let out = work.join("out");
        let files =
            package_files(&root).map_err(|m| PkgError::new(ErrorCode::Fetch, "FETCH", m))?;
        copy_files(&files, &out)?;
        std::fs::write(out.join(MARKER), format!("commit={commit}\ntree={tree}\n"))
            .map_err(io_err)?;
        if let Some(parent) = dir.parent() {
            std::fs::create_dir_all(parent).map_err(io_err)?;
        }
        // Rename while still writable: moving a directory across parents needs
        // write permission on the directory itself.
        match std::fs::rename(&out, &dir) {
            Ok(()) => set_read_only(&dir),
            Err(_) => {
                // Another fetcher finished first: reuse its entry only if it
                // verifies (concurrent downloads yield one verified entry).
                match read_marker(&dir) {
                    Some((c, t)) if c == commit && t == tree => {}
                    _ => {
                        return Err(PkgError::new(
                            ErrorCode::Fetch,
                            "FETCH",
                            format!(
                                "cache entry for `{}@{version}` is inconsistent",
                                remote.module
                            ),
                        ))
                    }
                }
            }
        }
        Ok(tree)
    })();
    let _ = make_writable_and_remove(&work);
    result
}

fn check_expected(module: &str, tree: &str, expected: Option<&str>) -> PkgResult<()> {
    match expected {
        Some(e) if e != tree => Err(PkgError::new(
            ErrorCode::Lock,
            "HASH_MISMATCH",
            format!("`{module}` tree is {tree}, lat.lock pins {e}"),
        )),
        _ => Ok(()),
    }
}

pub fn io_err(e: std::io::Error) -> PkgError {
    PkgError::new(ErrorCode::Fetch, "FETCH", format!("I/O error: {e}"))
}

/// Copy `(relative, absolute)` files under `dst`, creating directories.
pub fn copy_files(files: &[(String, PathBuf)], dst: &Path) -> PkgResult<()> {
    for (rel, src) in files {
        let to = dst.join(rel);
        if let Some(p) = to.parent() {
            std::fs::create_dir_all(p).map_err(io_err)?;
        }
        std::fs::copy(src, &to).map_err(io_err)?;
    }
    Ok(())
}

/// Read-only, as §1.3.8 requires of cache entries. Unix permission bits only.
#[cfg(unix)]
fn set_read_only(dir: &Path) {
    use std::os::unix::fs::PermissionsExt;
    if let Ok(entries) = std::fs::read_dir(dir) {
        for e in entries.flatten() {
            let p = e.path();
            if let Ok(meta) = std::fs::symlink_metadata(&p) {
                if meta.is_dir() {
                    set_read_only(&p);
                } else {
                    let exec = meta.permissions().mode() & 0o111 != 0;
                    let _ = std::fs::set_permissions(
                        &p,
                        std::fs::Permissions::from_mode(if exec { 0o555 } else { 0o444 }),
                    );
                }
            }
        }
    }
    let _ = std::fs::set_permissions(dir, std::fs::Permissions::from_mode(0o555));
}

#[cfg(not(unix))]
fn set_read_only(dir: &Path) {
    if let Ok(entries) = std::fs::read_dir(dir) {
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                set_read_only(&p);
            } else if let Ok(mut perm) = std::fs::metadata(&p).map(|m| m.permissions()) {
                perm.set_readonly(true);
                let _ = std::fs::set_permissions(&p, perm);
            }
        }
    }
}

/// Make a tree writable again (cache entries are read-only, §1.3.8).
#[cfg(unix)]
pub fn make_tree_writable(dir: &Path) -> std::io::Result<()> {
    use std::os::unix::fs::PermissionsExt;
    fn unlock(p: &Path) {
        if let Ok(meta) = std::fs::symlink_metadata(p) {
            if meta.is_dir() {
                let _ = std::fs::set_permissions(p, std::fs::Permissions::from_mode(0o755));
                if let Ok(rd) = std::fs::read_dir(p) {
                    for e in rd.flatten() {
                        unlock(&e.path());
                    }
                }
            } else {
                let exec = meta.permissions().mode() & 0o111 != 0;
                let _ = std::fs::set_permissions(
                    p,
                    std::fs::Permissions::from_mode(if exec { 0o755 } else { 0o644 }),
                );
            }
        }
    }
    unlock(dir);
    Ok(())
}

#[cfg(not(unix))]
pub fn make_tree_writable(dir: &Path) -> std::io::Result<()> {
    if let Ok(entries) = std::fs::read_dir(dir) {
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                make_tree_writable(&p)?;
            } else if let Ok(mut perm) = std::fs::metadata(&p).map(|m| m.permissions()) {
                perm.set_readonly(false);
                let _ = std::fs::set_permissions(&p, perm);
            }
        }
    }
    Ok(())
}

/// Make a tree writable and remove it (used by `clean` and temp dirs).
pub fn make_writable_and_remove(dir: &Path) -> std::io::Result<()> {
    if !dir.exists() {
        return Ok(());
    }
    make_tree_writable(dir)?;
    std::fs::remove_dir_all(dir)
}
