//! System `git`, always invoked with an argument array (never a shell) and
//! without credential prompts (§1.3.8). `lat mod` stores no credentials.

use std::collections::BTreeMap;
use std::path::Path;
use std::process::Command;

#[derive(Debug)]
pub enum GitErr {
    /// `git` is not installed (`E8006/NO_GIT`).
    NoGit,
    /// `git` ran and failed; the text is redacted of URL credentials.
    Failed(String),
}

/// Remove `user:password@` from any URL in `s` before it is shown or stored.
pub fn redact(s: &str) -> String {
    let mut out = String::new();
    let mut rest = s;
    while let Some(i) = rest.find("://") {
        let (head, tail) = rest.split_at(i + 3);
        out.push_str(head);
        let end = tail
            .find(|c: char| c.is_whitespace() || c == '/' || c == '\'' || c == '"')
            .unwrap_or(tail.len());
        let (authority, after) = tail.split_at(end);
        match authority.rfind('@') {
            Some(at) => {
                out.push_str("***");
                out.push_str(&authority[at..]);
            }
            None => out.push_str(authority),
        }
        rest = after;
    }
    out.push_str(rest);
    out
}

pub fn run<S: AsRef<str>>(args: &[S], cwd: Option<&Path>) -> Result<String, GitErr> {
    let mut cmd = Command::new("git");
    cmd.env("GIT_TERMINAL_PROMPT", "0");
    cmd.env("GIT_ASKPASS", "/bin/false");
    cmd.args(args.iter().map(|s| s.as_ref()));
    if let Some(d) = cwd {
        cmd.current_dir(d);
    }
    let out = match cmd.output() {
        Ok(o) => o,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Err(GitErr::NoGit),
        Err(e) => return Err(GitErr::Failed(format!("cannot run git: {e}"))),
    };
    if out.status.success() {
        Ok(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        let err = String::from_utf8_lossy(&out.stderr);
        Err(GitErr::Failed(redact(err.trim())))
    }
}

/// Ensure a bare mirror of `url` exists at `dir`. With `refresh`, an existing
/// mirror is updated from its origin first (tags are re-read, pruned refs go).
pub fn ensure_mirror(dir: &Path, url: &str, refresh: bool) -> Result<(), GitErr> {
    let dir_s = dir.to_string_lossy().to_string();
    if dir.join("HEAD").is_file() {
        if refresh {
            run(
                &[
                    "--git-dir",
                    &dir_s,
                    "fetch",
                    "--quiet",
                    "--prune",
                    "--prune-tags",
                    "--force",
                    "origin",
                ],
                None,
            )?;
        }
        return Ok(());
    }
    if let Some(parent) = dir.parent() {
        std::fs::create_dir_all(parent).map_err(|e| GitErr::Failed(e.to_string()))?;
    }
    match run(&["clone", "--quiet", "--mirror", "--", url, &dir_s], None) {
        Ok(_) => Ok(()),
        Err(e) => {
            let _ = std::fs::remove_dir_all(dir);
            Err(e)
        }
    }
}

/// Refs of a mirror: `tags` maps each tag name to its peeled commit, or to the
/// reason it does not resolve to a commit (`E1006/BAD_TAG`); `heads` maps
/// branch names to commits.
#[derive(Debug, Default)]
pub struct Refs {
    pub tags: BTreeMap<String, Result<String, String>>,
    pub heads: BTreeMap<String, String>,
}

pub fn refs(mirror: &Path) -> Result<Refs, GitErr> {
    let m = mirror.to_string_lossy().to_string();
    let text = run(
        &[
            "--git-dir",
            &m,
            "for-each-ref",
            "--format=%(refname)%09%(objectname)%09%(objecttype)%09%(*objecttype)%09%(*objectname)",
            "refs/tags",
            "refs/heads",
        ],
        None,
    )?;
    let mut out = Refs::default();
    for line in text.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        if f.len() != 5 {
            continue;
        }
        let (name, obj, ty, peeled_ty, peeled) = (f[0], f[1], f[2], f[3], f[4]);
        if let Some(tag) = name.strip_prefix("refs/tags/") {
            let resolved = match (ty, peeled_ty) {
                ("commit", _) => Ok(obj.to_string()),
                ("tag", "commit") => Ok(peeled.to_string()),
                ("tag", other) => Err(format!("tag `{tag}` points to a {other}, not a commit")),
                (other, _) => Err(format!("tag `{tag}` points to a {other}, not a commit")),
            };
            out.tags.insert(tag.to_string(), resolved);
        } else if let Some(b) = name.strip_prefix("refs/heads/") {
            out.heads.insert(b.to_string(), obj.to_string());
        }
    }
    Ok(out)
}

/// The full commit a revision names, if it names one.
pub fn resolve_commit(mirror: &Path, rev: &str) -> Option<String> {
    let m = mirror.to_string_lossy().to_string();
    let spec = format!("{rev}^{{commit}}");
    run(
        &["--git-dir", &m, "rev-parse", "--verify", "-q", &spec],
        None,
    )
    .ok()
    .map(|s| s.trim().to_string())
    .filter(|s| s.len() == 40)
}

pub fn commit_time(mirror: &Path, commit: &str) -> Result<i64, GitErr> {
    let m = mirror.to_string_lossy().to_string();
    let t = run(
        &["--git-dir", &m, "show", "-s", "--format=%ct", commit],
        None,
    )?;
    t.trim()
        .parse()
        .map_err(|_| GitErr::Failed(format!("no commit time for {commit}")))
}

/// Contents of `path` at `commit`, or `None` if it does not exist there.
pub fn show(mirror: &Path, commit: &str, path: &str) -> Option<String> {
    let m = mirror.to_string_lossy().to_string();
    run(
        &["--git-dir", &m, "show", &format!("{commit}:{path}")],
        None,
    )
    .ok()
}

/// Check out exactly `commit` into `dest` (created, must not exist).
pub fn checkout(mirror: &Path, commit: &str, dest: &Path) -> Result<(), GitErr> {
    let m = mirror.to_string_lossy().to_string();
    let d = dest.to_string_lossy().to_string();
    run(&["clone", "--quiet", "--no-checkout", "--", &m, &d], None)?;
    run(
        &[
            "-c",
            "advice.detachedHead=false",
            "checkout",
            "--quiet",
            "--detach",
            commit,
        ],
        Some(dest),
    )?;
    Ok(())
}
