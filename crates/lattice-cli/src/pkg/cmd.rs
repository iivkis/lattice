//! `lat mod` subcommands (SPEC §1.3.10) and `lat init` (§15.2).
//!
//! Mutating commands write `lat.toml` and `lat.lock` through temp files and
//! rename, both or neither, under `.lat-mod.lock` in the package root.
//! `check`/`build`/`run`/`test` never reach this module except through
//! `vendor_matches`, which only reads.

use super::fetch::{self, Ctx, Remote};
use super::resolve::{self, Graph};
use super::{cache_dir, offline_requested, PkgError, PkgResult};
use crate::args::Args;
use crate::error::{usage_error, CliError};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::{package_files, valid_module_path, Lock, Manifest};
use lattice_tool::json::Json;
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

const OK: i32 = 0;
const REJECTED: i32 = 1;

pub const VENDOR_MARKER: &str = ".latmod-generated";

/// A located package: its root directory, manifest path and parsed manifest.
pub struct Project {
    pub dir: PathBuf,
    pub manifest_path: PathBuf,
    pub text: String,
    pub manifest: Manifest,
}

fn locate() -> PkgResult<Project> {
    let Some(path) = crate::settings::find_manifest(Path::new(".")) else {
        return Err(PkgError::new(
            ErrorCode::Parse,
            "NO_MANIFEST",
            "no lat.toml found from the current directory upward",
        ));
    };
    load_at(path)
}

fn load_at(manifest_path: PathBuf) -> PkgResult<Project> {
    let text = std::fs::read_to_string(&manifest_path).map_err(fetch::io_err)?;
    let manifest = Manifest::parse(&text).map_err(|e| {
        PkgError::new(
            ErrorCode::Parse,
            "MANIFEST_FIELD",
            format!("{}: {}", manifest_path.display(), e.message),
        )
    })?;
    let dir = manifest_path
        .parent()
        .unwrap_or(Path::new("."))
        .to_path_buf();
    Ok(Project {
        dir,
        manifest_path,
        text,
        manifest,
    })
}

fn read_lock(p: &Project) -> PkgResult<Option<Lock>> {
    let path = p.dir.join("lat.lock");
    if !path.is_file() {
        return Ok(None);
    }
    let text = std::fs::read_to_string(&path).map_err(fetch::io_err)?;
    Lock::parse(&text).map(Some).map_err(|e| {
        PkgError::new(
            ErrorCode::Lock,
            "LOCK_STALE",
            format!("lat.lock: {}", e.message),
        )
    })
}

fn require_lock(p: &Project) -> PkgResult<Lock> {
    read_lock(p)?.ok_or_else(|| {
        PkgError::new(
            ErrorCode::Lock,
            "LOCK_STALE",
            "no lat.lock; run `lat mod tidy`",
        )
    })
}

/// Exclusive per-project lock for mutating commands (§1.3.10).
struct ProjectLock(PathBuf);

impl ProjectLock {
    fn take(dir: &Path) -> PkgResult<ProjectLock> {
        let path = dir.join(".lat-mod.lock");
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&path)
        {
            Ok(_) => Ok(ProjectLock(path)),
            Err(_) => Err(PkgError::new(
                ErrorCode::Package,
                "BUSY",
                format!(
                    "`{}` exists: another lat mod is running, or remove it",
                    path.display()
                ),
            )),
        }
    }
}

impl Drop for ProjectLock {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.0);
    }
}

/// Write files so that all of them land or none do.
fn write_all(files: &[(PathBuf, String)]) -> PkgResult<()> {
    let mut temps = Vec::new();
    for (path, body) in files {
        let name = path
            .file_name()
            .map(|n| n.to_string_lossy().to_string())
            .unwrap_or_default();
        let tmp = path.with_file_name(format!(".{name}.latmod-tmp"));
        if let Err(e) = std::fs::write(&tmp, body) {
            for t in &temps {
                let _ = std::fs::remove_file(t);
            }
            return Err(fetch::io_err(e));
        }
        temps.push(tmp);
    }
    for (i, (path, _)) in files.iter().enumerate() {
        std::fs::rename(&temps[i], path).map_err(fetch::io_err)?;
    }
    Ok(())
}

/// Replace the `[dependencies]` section with `deps`, keeping comments.
pub fn set_dependencies(text: &str, deps: &[(String, String, Option<String>)]) -> String {
    let mut lines = Vec::new();
    let mut in_deps = false;
    let mut seen = false;
    let entries: Vec<String> = deps
        .iter()
        .map(|(p, v, local)| match local {
            Some(path) => format!("\"{p}\" = {{ path = \"{path}\", version = \"{v}\" }}"),
            None => format!("\"{p}\" = \"{v}\""),
        })
        .collect();
    for line in text.lines() {
        let t = line.trim();
        if t.starts_with('[') {
            in_deps = t == "[dependencies]";
            lines.push(line.to_string());
            if in_deps {
                seen = true;
                lines.extend(entries.iter().cloned());
            }
            continue;
        }
        if in_deps {
            // Keep comments of the section; drop its old entries.
            if t.starts_with('#') {
                lines.push(line.to_string());
            }
            continue;
        }
        lines.push(line.to_string());
    }
    if !seen {
        if !lines.last().map(|l| l.trim().is_empty()).unwrap_or(true) {
            lines.push(String::new());
        }
        lines.push("[dependencies]".to_string());
        lines.extend(entries);
    }
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

/// Replace the `[replace]` section with `entries`, keeping unrelated text and
/// comments. Only the normative inline-table spelling is written, so the
/// manifest deterministically round-trips through `Manifest::parse`.
pub fn set_replace(text: &str, entries: &[(String, String)]) -> String {
    let mut lines = Vec::new();
    let mut in_replace = false;
    let mut seen = false;
    let rendered: Vec<String> = entries
        .iter()
        .map(|(module, target)| {
            let value = if target.starts_with('.') || target.starts_with('/') {
                format!("{{ path = \"{target}\" }}")
            } else if let Some((replacement, version)) = target.split_once('@') {
                format!("{{ module = \"{replacement}\", version = \"{version}\" }}")
            } else {
                format!("{{ path = \"{target}\" }}")
            };
            format!("\"{module}\" = {value}")
        })
        .collect();
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            in_replace = trimmed == "[replace]";
            lines.push(line.to_string());
            if in_replace {
                seen = true;
                lines.extend(rendered.iter().cloned());
            }
            continue;
        }
        if in_replace {
            if trimmed.starts_with('#') {
                lines.push(line.to_string());
            }
            continue;
        }
        lines.push(line.to_string());
    }
    if !seen {
        if !lines.last().map(|l| l.trim().is_empty()).unwrap_or(true) {
            lines.push(String::new());
        }
        lines.push("[replace]".to_string());
        lines.extend(rendered);
    }
    let mut out = lines.join("\n");
    out.push('\n');
    out
}

/// `path` is covered by requirement `req` (`req` or `req/...`).
fn covers(req: &str, path: &str) -> bool {
    path == req || path.starts_with(&format!("{req}/"))
}

fn deps_map(m: &Manifest) -> BTreeMap<String, (String, Option<String>)> {
    m.dependencies
        .iter()
        .map(|(p, v, local)| (p.clone(), (v.clone(), local.clone())))
        .collect()
}

fn as_dependencies(
    m: &BTreeMap<String, (String, Option<String>)>,
) -> Vec<(String, String, Option<String>)> {
    m.iter()
        .map(|(p, (v, local))| (p.clone(), v.clone(), local.clone()))
        .collect()
}

/// Retraction (§1.3.2): listed in the target's own manifest or in the newest
/// stable tag's manifest.
fn retracted(remote: &Remote, version: &str, commit: &str) -> bool {
    let own = remote.manifest_at(commit).ok();
    if own
        .as_ref()
        .map(|m| m.retract.iter().any(|(v, _)| v == version))
        .unwrap_or(false)
    {
        return true;
    }
    let Ok(refs) = super::git::refs(&remote.mirror) else {
        return false;
    };
    let mut newest: Option<(super::version::Semver, String)> = None;
    for (name, c) in &refs.tags {
        if let (Some(sv), Ok(_)) = (super::version::Semver::parse(name), c) {
            if sv.is_stable() && newest.as_ref().map(|(b, _)| &sv > b).unwrap_or(true) {
                newest = Some((sv, name.clone()));
            }
        }
    }
    let Some((_, nv)) = newest else { return false };
    let Ok(nc) = remote.commit_of(&nv) else {
        return false;
    };
    remote
        .manifest_at(&nc)
        .map(|m| m.retract.iter().any(|(v, _)| v == version))
        .unwrap_or(false)
}

/// Write `lat.toml` (new requirements) and `lat.lock` after a successful
/// resolution. Returns the lock for reporting.
fn commit_selection(
    ctx: &Ctx,
    p: &Project,
    deps: &BTreeMap<String, (String, Option<String>)>,
) -> PkgResult<(Graph, Lock)> {
    let mut effective = p.manifest.clone();
    effective.dependencies = as_dependencies(deps);
    let roots = resolve::root_requirements(&effective)?;
    let graph = resolve::resolve(ctx, &roots, &effective.replace, &p.dir)?;
    // A locked Git `path@version` must keep its commit: a moved tag is a
    // HASH_MISMATCH, never a silent re-pin (§1.3.7). A Git ↔ path replacement
    // is a different source, not a moved tag, and is allowed at the same version.
    if let Some(old) = read_lock(p)? {
        for m in &old.modules {
            if let Some(sel) = graph.selected.get(&m.path) {
                if m.origin != "path"
                    && sel.local.is_none()
                    && sel.version == m.version
                    && sel.commit != m.commit
                {
                    return Err(PkgError::new(
                        ErrorCode::Lock,
                        "HASH_MISMATCH",
                        format!(
                            "`{}` {} now resolves to {}, lat.lock pins {}: the tag moved",
                            m.path, m.version, sel.commit, m.commit
                        ),
                    ));
                }
            }
        }
    }
    let text = set_dependencies(&p.text, &effective.dependencies);
    let new_manifest = Manifest::parse(&text).map_err(|e| {
        PkgError::new(
            ErrorCode::Parse,
            "MANIFEST_FIELD",
            format!("generated lat.toml: {}", e.message),
        )
    })?;
    let direct: BTreeSet<String> = deps.keys().cloned().collect();
    let lock = resolve::build_lock(
        ctx,
        &graph,
        &new_manifest.edition,
        &resolve::fingerprint(&new_manifest),
        &direct,
    )?;
    write_all(&[
        (p.manifest_path.clone(), text),
        (p.dir.join("lat.lock"), lock.to_string()),
    ])?;
    Ok((graph, lock))
}

/// `(path, version)` entries of `lock` as printed and as JSON.
fn module_rows(lock: &Lock, only: Option<&str>) -> Vec<(String, String, String, String)> {
    lock.modules
        .iter()
        .filter(|m| only.map(|o| o == m.path).unwrap_or(true))
        .map(|m| {
            (
                m.path.clone(),
                m.version.clone(),
                m.commit.clone(),
                m.tree.clone(),
            )
        })
        .collect()
}

// ---------------------------------------------------------------------------
// Vendor: modules.txt, checks used by check/build/run/test (§1.3.11)
// ---------------------------------------------------------------------------

fn render_modules_txt(lock: &Lock) -> String {
    let mut out = String::from("# generated by lat mod vendor; do not edit (SPEC §1.3.11)\n");
    out.push_str(&format!("format = {}\n", lock.format));
    let mut mods: Vec<_> = lock.modules.iter().collect();
    mods.sort_by(|a, b| a.path.cmp(&b.path));
    for m in mods {
        out.push_str("\n[[module]]\n");
        out.push_str(&format!("path = \"{}\"\n", m.path));
        out.push_str(&format!("version = \"{}\"\n", m.version));
        out.push_str(&format!("commit = \"{}\"\n", m.commit));
        out.push_str(&format!("tree = \"{}\"\n", m.tree));
    }
    out
}

/// `vendor/modules.txt` matches the lock byte for byte, and every vendored tree
/// hashes to its locked tree. Used by `--mod=vendor` before compilation.
pub fn vendor_matches(dir: &Path, lock: &Lock) -> Result<(), String> {
    let txt = std::fs::read_to_string(dir.join("vendor").join("modules.txt"))
        .map_err(|_| "vendor/modules.txt is missing".to_string())?;
    if txt != render_modules_txt(lock) {
        return Err("vendor/modules.txt does not match lat.lock".into());
    }
    for m in &lock.modules {
        let root = dir.join("vendor").join(&m.path);
        let tree = fetch::tree_of(&root).map_err(|e| e.msg)?;
        if tree != m.tree {
            return Err(format!("vendored `{}` does not match lat.lock", m.path));
        }
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// Output
// ---------------------------------------------------------------------------

fn emit(args: &Args, sub: &str, lines: &[String], extra: Vec<(&str, Json)>) {
    if args.flag("json") {
        let mut fields = vec![
            ("command".to_string(), Json::Str("mod".into())),
            ("subcommand".to_string(), Json::Str(sub.into())),
            ("status".to_string(), Json::Str("ok".into())),
        ];
        fields.extend(extra.into_iter().map(|(k, v)| (k.to_string(), v)));
        println!("{}", Json::Obj(fields).compact());
    } else {
        for l in lines {
            println!("{l}");
        }
    }
}

fn report(args: &Args, sub: &str, e: &PkgError) -> i32 {
    let d: Diagnostic = e.diagnostic();
    if args.flag("json") {
        let fields = vec![
            ("command".to_string(), Json::Str("mod".into())),
            ("subcommand".to_string(), Json::Str(sub.into())),
            ("status".to_string(), Json::Str("error".into())),
            ("code".to_string(), Json::Str(d.code.code().into())),
            ("subcode".to_string(), Json::Str(e.sub.into())),
            ("message".to_string(), Json::Str(e.msg.clone())),
        ];
        println!("{}", Json::Obj(fields).compact());
    } else {
        eprintln!("error[{}]: {}", d.code_with_sub(), e.msg);
    }
    REJECTED
}

fn modules_json(rows: &[(String, String, String, String)]) -> Json {
    Json::Arr(
        rows.iter()
            .map(|(p, v, c, t)| {
                Json::Obj(vec![
                    ("module".into(), Json::Str(p.clone())),
                    ("version".into(), Json::Str(v.clone())),
                    ("commit".into(), Json::Str(c.clone())),
                    ("tree".into(), Json::Str(t.clone())),
                ])
            })
            .collect(),
    )
}

fn module_lines(rows: &[(String, String, String, String)]) -> Vec<String> {
    rows.iter()
        .map(|(p, v, c, _)| format!("{p} {v} ({c})"))
        .collect()
}

// ---------------------------------------------------------------------------
// Entry points
// ---------------------------------------------------------------------------

/// `lat init <dir> [--lib|--bin] [--module <path>]` (§15.2, §1.3.10).
pub fn run_init(args: &Args) -> Result<i32, CliError> {
    if args.flag("lib") && args.flag("bin") {
        return Err(usage_error("`init` takes one of --lib or --bin"));
    }
    let dir = PathBuf::from(args.positional.first().map(String::as_str).unwrap_or("."));
    let r = (|| -> PkgResult<String> {
        std::fs::create_dir_all(&dir).map_err(fetch::io_err)?;
        let manifest_path = dir.join("lat.toml");
        if manifest_path.exists() {
            return Err(PkgError::new(
                ErrorCode::Package,
                "MODULE_EXISTS",
                format!("`{}` already exists", manifest_path.display()),
            ));
        }
        let abs = std::fs::canonicalize(&dir).map_err(fetch::io_err)?;
        let base = abs
            .file_name()
            .map(|n| n.to_string_lossy().to_string())
            .unwrap_or_else(|| "package".into());
        let module = args
            .value("module")
            .map(str::to_string)
            .unwrap_or_else(|| base.clone());
        if !valid_module_path(&module) {
            return Err(PkgError::new(
                ErrorCode::Parse,
                "MANIFEST_FIELD",
                format!("`{module}` is not a valid module path"),
            ));
        }
        let is_lib = args.flag("lib");
        let kind = if is_lib { "lib" } else { "bin" };
        let mut text = format!(
            "[package]\nmodule  = \"{module}\"\nname    = \"{base}\"\nversion = \"0.1.0\"\nedition = \"3.0.6\"\nkind    = \"{kind}\"\n"
        );
        if !is_lib {
            text.push_str("entry   = \"src/main.lat\"\n");
        }
        text.push_str(
            "\n# [dependencies] are exact versions, added with `lat mod add`.\n[dependencies]\n",
        );
        let src_dir = dir.join("src");
        std::fs::create_dir_all(&src_dir).map_err(fetch::io_err)?;
        let main = src_dir.join("main.lat");
        if !main.exists() {
            std::fs::write(&main, "pub fn main() -> i64 {\n    0\n}\n").map_err(fetch::io_err)?;
        }
        std::fs::write(&manifest_path, text).map_err(fetch::io_err)?;
        Ok(format!(
            "created {} ({kind} `{module}`)",
            manifest_path.display()
        ))
    })();
    match r {
        Ok(line) => {
            emit(args, "init", &[line], vec![]);
            Ok(OK)
        }
        Err(e) => Ok(report(args, "init", &e)),
    }
}

/// `lat mod <subcommand> …`.
pub fn run_mod(args: &Args) -> Result<i32, CliError> {
    let Some(sub) = args.positional.first().cloned() else {
        return Err(usage_error("`lat mod` needs a subcommand (§1.3.10)"));
    };
    let rest: Vec<String> = args.positional[1..].to_vec();
    let ctx = Ctx::new(cache_dir(), offline_requested(args.flag("offline")));
    let result = match sub.as_str() {
        "init" => return run_init(&init_args(args, &rest)),
        "add" => add(args, &ctx, &rest),
        "tidy" => tidy(args, &ctx),
        "upgrade" => upgrade(args, &ctx, &rest),
        "download" => download(args, &ctx, &rest),
        "verify" => verify(args, &ctx),
        "graph" => graph(args, &ctx),
        "why" => why(args, &rest),
        "vendor" => vendor(args, &ctx),
        "clean" => clean(args),
        "replace" => replace(args, &ctx, &rest),
        "dropreplace" => dropreplace(args, &ctx, &rest),
        "release-check" => release_check(args, &rest),
        other => {
            return Err(usage_error(&format!(
                "unknown `lat mod` subcommand `{other}`"
            )))
        }
    };
    match result {
        Ok(code) => Ok(code),
        Err(e) => Ok(report(args, &sub, &e)),
    }
}

fn replacement_operand(rest: &[String]) -> PkgResult<(String, String)> {
    let expression = rest.join(" ");
    let Some((module, target)) = expression.split_once('=') else {
        return Err(PkgError::new(
            ErrorCode::Package,
            "USAGE",
            "`lat mod replace` needs `<module> = <path|module@version>`",
        ));
    };
    let module = module.trim();
    let target = target.trim();
    if module.is_empty() || target.is_empty() || target.contains('=') {
        return Err(PkgError::new(
            ErrorCode::Package,
            "USAGE",
            "`lat mod replace` needs exactly one module and one replacement target",
        ));
    }
    if matches!(module, "core" | "std" | "stdx") {
        return Err(PkgError::new(
            ErrorCode::Package,
            "REPLACE_SYSLIB",
            format!("replacing bundled module `{module}` is forbidden"),
        ));
    }
    resolve::validate_replacement(module, target)?;
    Ok((module.to_string(), target.to_string()))
}

fn replace(args: &Args, ctx: &Ctx, rest: &[String]) -> PkgResult<i32> {
    let (module, target) = replacement_operand(rest)?;
    let mut p = locate()?;
    let _lock = ProjectLock::take(&p.dir)?;
    let mut replacements = p.manifest.replace.clone();
    if let Some((_, old)) = replacements.iter_mut().find(|(name, _)| name == &module) {
        *old = target.clone();
    } else {
        replacements.push((module.clone(), target.clone()));
    }
    replacements.sort_by(|a, b| a.0.cmp(&b.0));
    p.manifest.replace = replacements.clone();
    p.text = set_replace(&p.text, &replacements);
    let deps = deps_map(&p.manifest);
    let (_graph, lock) = commit_selection(ctx, &p, &deps)?;
    let rows = module_rows(&lock, None);
    emit(
        args,
        "replace",
        &[format!("replaced {module} = {target}")],
        vec![("modules", modules_json(&rows))],
    );
    Ok(OK)
}

fn dropreplace(args: &Args, ctx: &Ctx, rest: &[String]) -> PkgResult<i32> {
    if rest.len() != 1 {
        return Err(PkgError::new(
            ErrorCode::Package,
            "USAGE",
            "`lat mod dropreplace` needs exactly one module",
        ));
    }
    let module = rest[0].clone();
    if matches!(module.as_str(), "core" | "std" | "stdx") {
        return Err(PkgError::new(
            ErrorCode::Package,
            "REPLACE_SYSLIB",
            format!("replacing bundled module `{module}` is forbidden"),
        ));
    }
    if !valid_module_path(&module) {
        return Err(PkgError::new(
            ErrorCode::Package,
            "MODULE_NOT_FOUND",
            format!("`{module}` is not a valid module path"),
        ));
    }
    let mut p = locate()?;
    let _lock = ProjectLock::take(&p.dir)?;
    let mut replacements = p.manifest.replace.clone();
    let before = replacements.len();
    replacements.retain(|(name, _)| name != &module);
    if replacements.len() == before {
        return Err(PkgError::new(
            ErrorCode::Package,
            "REPLACE_NOT_FOUND",
            format!("`{module}` has no root replacement"),
        ));
    }
    p.manifest.replace = replacements.clone();
    p.text = set_replace(&p.text, &replacements);
    let deps = deps_map(&p.manifest);
    let (_graph, lock) = commit_selection(ctx, &p, &deps)?;
    let rows = module_rows(&lock, None);
    emit(
        args,
        "dropreplace",
        &[format!("dropped replacement for {module}")],
        vec![("modules", modules_json(&rows))],
    );
    Ok(OK)
}

fn release_check(args: &Args, _rest: &[String]) -> PkgResult<i32> {
    let p = locate()?;
    let manifest = &p.manifest;
    if !valid_module_path(&manifest.module) {
        return Err(PkgError::new(
            ErrorCode::Package,
            "MODULE_NOT_FOUND",
            format!("`{}` is not a valid module path", manifest.module),
        ));
    }
    if manifest.edition != "3.0.6" {
        return Err(PkgError::new(
            ErrorCode::Package,
            "EDITION",
            format!(
                "edition `{}` is not supported for release",
                manifest.edition
            ),
        ));
    }
    if let Some((module, _, _)) = manifest
        .dependencies
        .iter()
        .find(|(_, _, local)| local.is_some())
    {
        return Err(PkgError::new(
            ErrorCode::Package,
            "PATH_DEPENDENCY",
            format!("path dependency `{module}` must be replaced by a published requirement"),
        ));
    }
    if let Some((module, target)) = manifest
        .replace
        .iter()
        .find(|(_, target)| target.starts_with('.') || target.starts_with('/'))
    {
        return Err(PkgError::new(
            ErrorCode::Package,
            "PATH_REPLACE",
            format!("path replacement for `{module}` ({target}) must be removed before release"),
        ));
    }
    if manifest.kind == lattice_ast::manifest::PackageKind::Lib && !manifest.replace.is_empty() {
        return Err(PkgError::new(
            ErrorCode::Package,
            "LIB_REPLACE",
            "a library containing [replace] is not publishable",
        ));
    }
    if manifest.kind == lattice_ast::manifest::PackageKind::Bin {
        let entry = p.dir.join(&manifest.entry);
        if !entry.is_file() {
            return Err(PkgError::new(
                ErrorCode::Package,
                "ENTRY_MISSING",
                format!("binary entry `{}` does not exist", entry.display()),
            ));
        }
    }
    if let Some(version) = args.value("version") {
        if version != manifest.version {
            return Err(PkgError::new(
                ErrorCode::Package,
                "VERSION_MISMATCH",
                format!(
                    "--version {version} does not equal [package].version {}",
                    manifest.version
                ),
            ));
        }
    }
    // A git worktree must be clean, but release-check also works in a plain
    // directory (where there is no tag/push operation to perform yet).
    let status = std::process::Command::new("git")
        .arg("-C")
        .arg(&p.dir)
        .args(["status", "--porcelain"])
        .output();
    if let Ok(status) = status {
        if status.status.success() && !status.stdout.is_empty() {
            return Err(PkgError::new(
                ErrorCode::Package,
                "WORKTREE_DIRTY",
                "the module tree has uncommitted changes; commit them before release-check",
            ));
        }
    }
    let tag = if manifest.version.starts_with('v') {
        manifest.version.clone()
    } else {
        format!("v{}", manifest.version)
    };
    let lines = vec![
        format!(
            "release-check passed for {} {}",
            manifest.module, manifest.version
        ),
        format!("git tag {tag}"),
        format!("git push origin {tag}"),
    ];
    emit(args, "release-check", &lines, vec![]);
    Ok(OK)
}

/// `lat init` reached through `lat mod init`: same arguments, same flags.
fn init_args(args: &Args, rest: &[String]) -> Args {
    let mut a = args.clone();
    a.positional = rest.to_vec();
    a
}

fn add(args: &Args, ctx: &Ctx, queries: &[String]) -> PkgResult<i32> {
    if queries.is_empty() {
        return Err(PkgError::new(
            ErrorCode::Package,
            "USAGE",
            "`lat mod add` needs a module",
        ));
    }
    let p = locate()?;
    let _lock = ProjectLock::take(&p.dir)?;
    let allow = args.flag("allow-retracted");
    let mut deps = deps_map(&p.manifest);
    let mut added = Vec::new();
    for q in queries {
        let (path, query) = match q.split_once('@') {
            Some((m, v)) => (m, Some(v)),
            None => (q.as_str(), None),
        };
        if !valid_module_path(path) {
            return Err(PkgError::new(
                ErrorCode::Package,
                "MODULE_NOT_FOUND",
                format!("`{path}` is not a module path"),
            ));
        }
        let remote = fetch::open(ctx, path)?;
        let (v, commit) = resolve::query(&remote, path, query)?;
        if !allow && retracted(&remote, &v, &commit) {
            return Err(PkgError::new(
                ErrorCode::Package,
                "RETRACTED",
                format!("`{path}@{v}` is retracted; pass --allow-retracted to add it"),
            ));
        }
        deps.insert(path.to_string(), (v.clone(), None));
        added.push(format!("added {path} {v}"));
    }
    let (graph, lock) = commit_selection(ctx, &p, &deps)?;
    let _ = graph;
    let rows = module_rows(&lock, None);
    emit(args, "add", &added, vec![("modules", modules_json(&rows))]);
    Ok(OK)
}

/// Prefixes of an import that could be module paths, longest first.
fn module_prefixes(import: &str) -> Vec<String> {
    let segs: Vec<&str> = import.split('/').collect();
    (3..=segs.len())
        .rev()
        .map(|n| segs[..n].join("/"))
        .collect()
}

/// Every `.lat` file of the package, excluding nested modules and `vendor/`.
fn lat_files(dir: &Path) -> PkgResult<Vec<PathBuf>> {
    let files =
        package_files(dir).map_err(|m| PkgError::new(ErrorCode::Package, "PACKAGE_SYMLINK", m))?;
    Ok(files
        .into_iter()
        .filter(|(rel, _)| rel.ends_with(".lat"))
        .map(|(_, p)| p)
        .collect())
}

/// `.lat` files of the package at `dir`; empty if the tree cannot be read.
pub fn lat_files_of(dir: &Path) -> Vec<PathBuf> {
    lat_files(dir).unwrap_or_default()
}

/// String (path) imports of every root source file, in sorted order (§1.3.9).
/// Content imports `"#<hash>"` are not module paths and are not collected.
pub fn string_imports(files: &[PathBuf]) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for f in files {
        let Ok(src) = std::fs::read_to_string(f) else {
            continue;
        };
        let parsed = lattice_expand::parse_file(&src);
        for item in &parsed.items {
            collect_use(&item.kind, &mut out);
        }
    }
    out
}

fn collect_use(kind: &lattice_ast::surface::ItemKind, out: &mut BTreeSet<String>) {
    use lattice_ast::surface::ItemKind;
    match kind {
        ItemKind::Use(u) => {
            if let Some(h) = &u.hash {
                if !h.starts_with('#') {
                    out.insert(h.clone());
                }
            }
        }
        ItemKind::Mod(m) => {
            if let Some(items) = &m.items {
                for i in items {
                    collect_use(&i.kind, out);
                }
            }
        }
        _ => {}
    }
}

fn tidy(args: &Args, ctx: &Ctx) -> PkgResult<i32> {
    let p = locate()?;
    let _lock = ProjectLock::take(&p.dir)?;
    let imports = string_imports(&lat_files(&p.dir)?);
    let mut deps = deps_map(&p.manifest);
    let mut added = Vec::new();
    // Add missing direct requirements: latest stable of the first module
    // prefix (longest first) that resolves; an import nothing provides is
    // E1004/UNKNOWN_IMPORT.
    loop {
        let missing = imports
            .iter()
            .find(|i| !deps.keys().any(|r| covers(r, i)))
            .cloned();
        let Some(imp) = missing else { break };
        let mut chosen = None;
        for m in module_prefixes(&imp) {
            if !valid_module_path(&m) || !m.split('/').next().unwrap_or("").contains('.') {
                continue;
            }
            // A prefix is a module only if its manifest at the chosen version
            // declares exactly that path (§1.3.3); a repository is not enough.
            let found = fetch::open(ctx, &m).ok().and_then(|r| {
                let (v, commit) = resolve::query(&r, &m, None).ok()?;
                r.manifest_at(&commit).ok().map(|_| v)
            });
            if let Some(v) = found {
                chosen = Some((m, v));
                break;
            }
        }
        match chosen {
            Some((m, v)) => {
                added.push(format!("added {m} {v}"));
                deps.insert(m, (v, None));
            }
            None => {
                return Err(PkgError::new(
                    ErrorCode::Name,
                    "UNKNOWN_IMPORT",
                    format!("import \"{imp}\" names no module that resolves"),
                ))
            }
        }
    }
    let before = deps.len();
    deps.retain(|r, _| imports.iter().any(|i| covers(r, i)));
    let dropped = before - deps.len();
    let (_graph, lock) = commit_selection(ctx, &p, &deps)?;
    let mut lines = added;
    if dropped > 0 {
        lines.push(format!("dropped {dropped} unused requirement(s)"));
    }
    let rows = module_rows(&lock, None);
    lines.extend(module_lines(&rows));
    emit(args, "tidy", &lines, vec![("modules", modules_json(&rows))]);
    Ok(OK)
}

/// Highest stable tag within the same major as `current` (§1.3.10 `upgrade`).
fn latest_same_major(
    remote: &Remote,
    module: &str,
    current: &str,
) -> PkgResult<Option<(String, String)>> {
    let cur = super::version::Semver::parse(current).ok_or_else(|| {
        PkgError::new(
            ErrorCode::Package,
            "VERSION_MAJOR_MISMATCH",
            "bad current version",
        )
    })?;
    let refs = super::git::refs(&remote.mirror).map_err(fetch::fetch_error)?;
    let mut best: Option<(super::version::Semver, String)> = None;
    for (name, c) in &refs.tags {
        let (Some(sv), Ok(_)) = (super::version::Semver::parse(name), c) else {
            continue;
        };
        if !sv.is_stable() || sv.major != cur.major || super::version::admits(module, name).is_err()
        {
            continue;
        }
        if best.as_ref().map(|(b, _)| &sv > b).unwrap_or(true) {
            best = Some((sv, name.clone()));
        }
    }
    match best {
        Some((sv, v)) if sv > cur => {
            let c = remote.commit_of(&v)?;
            Ok(Some((v, c)))
        }
        _ => Ok(None),
    }
}

fn upgrade(args: &Args, ctx: &Ctx, named: &[String]) -> PkgResult<i32> {
    let p = locate()?;
    let _lock = ProjectLock::take(&p.dir)?;
    let mut deps = deps_map(&p.manifest);
    let targets: Vec<String> = if args.flag("all") {
        deps.keys().cloned().collect()
    } else if named.is_empty() {
        return Err(PkgError::new(
            ErrorCode::Package,
            "USAGE",
            "`lat mod upgrade` needs modules or --all",
        ));
    } else {
        for n in named {
            if !deps.contains_key(n) {
                return Err(PkgError::new(
                    ErrorCode::Package,
                    "MODULE_NOT_FOUND",
                    format!("`{n}` is not a root requirement"),
                ));
            }
        }
        named.to_vec()
    };
    let mut lines = Vec::new();
    for t in targets {
        let (current, local) = deps[&t].clone();
        if local.is_some() {
            // A path requirement names a local source, not a repository tag.
            // Upgrade must not fetch it or silently turn it into a remote
            // requirement when another dependency is upgraded.
            lines.push(format!("path requirement {t} is unchanged"));
            continue;
        }
        let remote = fetch::open(ctx, &t)?;
        match latest_same_major(&remote, &t, &current)? {
            Some((v, _)) => {
                lines.push(format!("upgraded {t} {current} -> {v}"));
                deps.insert(t, (v, None));
            }
            None => lines.push(format!("{t} {current} is current")),
        }
    }
    let (_g, lock) = commit_selection(ctx, &p, &deps)?;
    let rows = module_rows(&lock, None);
    emit(
        args,
        "upgrade",
        &lines,
        vec![("modules", modules_json(&rows))],
    );
    Ok(OK)
}

fn path_tree(project: &Project, module: &lattice_ast::manifest::LockModule) -> PkgResult<String> {
    let dir = resolve::local_source(&project.dir, module);
    let tree = fetch::tree_of(&dir)?;
    if tree != module.tree {
        return Err(PkgError::new(
            ErrorCode::Lock,
            "HASH_MISMATCH",
            format!(
                "path module `{}` has tree {tree}, lat.lock pins {}",
                module.path, module.tree
            ),
        ));
    }
    Ok(tree)
}

fn download(args: &Args, ctx: &Ctx, named: &[String]) -> PkgResult<i32> {
    let p = locate()?;
    let lock = require_lock(&p)?;
    let only = named
        .first()
        .map(|s| s.split('@').next().unwrap_or("").to_string());
    let mut rows = Vec::new();
    for m in &lock.modules {
        if only.as_deref().map(|o| o != m.path).unwrap_or(false) {
            continue;
        }
        let tree = if m.origin == "path" {
            path_tree(&p, m)?
        } else {
            let remote = fetch::open(ctx, &m.path)?;
            fetch::install(ctx, &remote, &m.version, &m.commit, Some(&m.tree))?
        };
        rows.push((m.path.clone(), m.version.clone(), m.commit.clone(), tree));
    }
    emit(
        args,
        "download",
        &module_lines(&rows),
        vec![("modules", modules_json(&rows))],
    );
    Ok(OK)
}

fn verify(args: &Args, ctx: &Ctx) -> PkgResult<i32> {
    let p = locate()?;
    let lock = require_lock(&p)?;
    if lock.fingerprint != resolve::fingerprint(&p.manifest) {
        return Err(PkgError::new(
            ErrorCode::Lock,
            "LOCK_STALE",
            "lat.toml requirements differ from lat.lock; run `lat mod tidy`",
        ));
    }
    let mut lines = Vec::new();
    for m in &lock.modules {
        if m.origin == "path" {
            path_tree(&p, m)?;
            continue;
        }
        let dir = ctx.src_dir(&m.path, &m.version);
        if fetch::read_marker(&dir).is_some() {
            let tree = fetch::tree_of(&dir)?;
            if tree != m.tree {
                return Err(PkgError::new(
                    ErrorCode::Lock,
                    "HASH_MISMATCH",
                    format!(
                        "cached `{}` has tree {tree}, lat.lock pins {}",
                        m.path, m.tree
                    ),
                ));
            }
        } else if args.flag("require-sources") {
            return Err(PkgError::new(
                ErrorCode::Lock,
                "SOURCE_MISSING",
                format!(
                    "`{}@{}` is not in the cache; run `lat mod download`",
                    m.path, m.version
                ),
            ));
        }
        if args.flag("online") {
            let remote = fetch::open(ctx, &m.path)?;
            let spec = format!("{}^{{commit}}", m.commit);
            let ok = super::git::run(
                &[
                    "--git-dir",
                    &remote.mirror.to_string_lossy(),
                    "cat-file",
                    "-e",
                    &spec,
                ],
                None,
            )
            .is_ok();
            if !ok {
                return Err(PkgError::new(
                    ErrorCode::Lock,
                    "HASH_MISMATCH",
                    format!(
                        "commit {} of `{}` is not reachable at its origin",
                        m.commit, m.path
                    ),
                ));
            }
        }
    }
    let retracted_note = lock_retractions(ctx, &lock);
    lines.push(format!("verified {} module(s)", lock.modules.len()));
    lines.extend(retracted_note);
    if p.dir.join("vendor").join(VENDOR_MARKER).is_file() {
        vendor_matches(&p.dir, &lock)
            .map_err(|m| PkgError::new(ErrorCode::Vendor, "VENDOR_MISMATCH", m))?;
        lines.push("vendor/ matches lat.lock".into());
    }
    emit(args, "verify", &lines, vec![]);
    Ok(OK)
}

/// Selected versions that their module retracts; reported, not failed (§1.3.2).
fn lock_retractions(ctx: &Ctx, lock: &Lock) -> Vec<String> {
    let mut out = Vec::new();
    for m in &lock.modules {
        if m.origin == "path" {
            continue;
        }
        let Ok(remote) = fetch::open(ctx, &m.path) else {
            continue;
        };
        if retracted(&remote, &m.version, &m.commit) {
            out.push(format!("retracted: {} {}", m.path, m.version));
        }
    }
    out
}

fn graph(args: &Args, ctx: &Ctx) -> PkgResult<i32> {
    let _ = ctx;
    let p = locate()?;
    let lock = require_lock(&p)?;
    let direct: BTreeSet<String> = p
        .manifest
        .dependencies
        .iter()
        .map(|d| d.0.clone())
        .collect();
    let by_path: BTreeMap<&str, &lattice_ast::manifest::LockModule> =
        lock.modules.iter().map(|m| (m.path.as_str(), m)).collect();
    let format = args.value("format").unwrap_or("text").to_string();
    if !matches!(format.as_str(), "text" | "dot" | "json") {
        return Err(PkgError::new(
            ErrorCode::Package,
            "USAGE",
            format!("`--format` takes text|dot|json, got `{format}`"),
        ));
    }
    let root_name = p.manifest.module.clone();
    if format == "json" {
        let nodes: Vec<Json> = lock
            .modules
            .iter()
            .map(|m| {
                Json::Obj(vec![
                    ("module".into(), Json::Str(m.path.clone())),
                    ("version".into(), Json::Str(m.version.clone())),
                    ("direct".into(), Json::Bool(direct.contains(&m.path))),
                    (
                        "requires".into(),
                        Json::Arr(
                            m.requires
                                .iter()
                                .map(|(p, v)| Json::Str(format!("{p}@{v}")))
                                .collect(),
                        ),
                    ),
                ])
            })
            .collect();
        println!(
            "{}",
            Json::Obj(vec![
                ("command".into(), Json::Str("mod".into())),
                ("subcommand".into(), Json::Str("graph".into())),
                ("root".into(), Json::Str(root_name)),
                ("modules".into(), Json::Arr(nodes)),
            ])
            .compact()
        );
        return Ok(OK);
    }
    if format == "dot" {
        println!("digraph lat_mod {{");
        println!("  \"{root_name}\";");
        for m in &lock.modules {
            println!("  \"{}\" [label=\"{} {}\"];", m.path, m.path, m.version);
            if direct.contains(&m.path) {
                println!("  \"{root_name}\" -> \"{}\";", m.path);
            }
            for (rp, _) in &m.requires {
                println!("  \"{}\" -> \"{rp}\";", m.path);
            }
        }
        println!("}}");
        return Ok(OK);
    }
    println!("{root_name} (root)");
    let mut roots: Vec<&str> = direct.iter().map(String::as_str).collect();
    roots.sort();
    let mut seen: BTreeSet<String> = BTreeSet::new();
    for (i, r) in roots.iter().enumerate() {
        let last = i + 1 == roots.len();
        print_node(r, &by_path, &direct, &mut seen, "", last);
    }
    Ok(OK)
}

fn print_node(
    path: &str,
    by_path: &BTreeMap<&str, &lattice_ast::manifest::LockModule>,
    direct: &BTreeSet<String>,
    seen: &mut BTreeSet<String>,
    prefix: &str,
    last: bool,
) {
    let branch = if last { "└── " } else { "├── " };
    let Some(m) = by_path.get(path) else {
        println!("{prefix}{branch}{path} (not locked)");
        return;
    };
    let kind = if direct.contains(path) {
        "direct"
    } else {
        "indirect"
    };
    if !seen.insert(path.to_string()) {
        println!("{prefix}{branch}{path} {} (*)", m.version);
        return;
    }
    println!("{prefix}{branch}{path} {} ({kind})", m.version);
    let child_prefix = format!("{prefix}{}", if last { "    " } else { "│   " });
    let mut reqs: Vec<&str> = m.requires.iter().map(|(p, _)| p.as_str()).collect();
    reqs.sort();
    for (i, r) in reqs.iter().enumerate() {
        print_node(r, by_path, direct, seen, &child_prefix, i + 1 == reqs.len());
    }
}

fn why(args: &Args, rest: &[String]) -> PkgResult<i32> {
    let Some(target) = rest.first() else {
        return Err(PkgError::new(
            ErrorCode::Package,
            "USAGE",
            "`lat mod why` needs an import path",
        ));
    };
    let p = locate()?;
    let lock = require_lock(&p)?;
    let by_path: BTreeMap<&str, &lattice_ast::manifest::LockModule> =
        lock.modules.iter().map(|m| (m.path.as_str(), m)).collect();
    // Breadth-first from the root requirements to the module covering `target`.
    let mut parent: BTreeMap<String, Option<String>> = BTreeMap::new();
    let mut queue: std::collections::VecDeque<String> = std::collections::VecDeque::new();
    for (d, _, _) in &p.manifest.dependencies {
        parent.insert(d.clone(), None);
        queue.push_back(d.clone());
    }
    let mut hit: Option<String> = None;
    while let Some(cur) = queue.pop_front() {
        if covers(&cur, target) {
            hit = Some(cur);
            break;
        }
        if let Some(m) = by_path.get(cur.as_str()) {
            for (r, _) in &m.requires {
                if !parent.contains_key(r) {
                    parent.insert(r.clone(), Some(cur.clone()));
                    queue.push_back(r.clone());
                }
            }
        }
    }
    let Some(end) = hit else {
        return Err(PkgError::new(
            ErrorCode::Name,
            "UNKNOWN_IMPORT",
            format!("`{target}` is not provided by any module of lat.lock"),
        ));
    };
    let mut chain = vec![end.clone()];
    let mut cur = end;
    while let Some(Some(prev)) = parent.get(&cur).cloned() {
        chain.push(prev.clone());
        cur = prev;
    }
    chain.reverse();
    let mut lines = vec![p.manifest.module.clone()];
    lines.extend(chain.iter().map(|c| {
        let v = by_path
            .get(c.as_str())
            .map(|m| m.version.clone())
            .unwrap_or_default();
        format!("{c} {v}")
    }));
    emit(args, "why", &lines, vec![]);
    Ok(OK)
}

fn vendor(args: &Args, ctx: &Ctx) -> PkgResult<i32> {
    let p = locate()?;
    let lock = require_lock(&p)?;
    let _proj = ProjectLock::take(&p.dir)?;
    let vdir = p.dir.join("vendor");
    if vdir.exists() && !vdir.join(VENDOR_MARKER).is_file() {
        return Err(PkgError::new(
            ErrorCode::Package,
            "MODULE_EXISTS",
            "vendor/ exists and was not generated by lat mod; refusing to overwrite it",
        ));
    }
    let tmp = p
        .dir
        .join(format!(".vendor.latmod-tmp-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp);
    std::fs::create_dir_all(&tmp).map_err(fetch::io_err)?;
    let built = (|| -> PkgResult<()> {
        for m in &lock.modules {
            let src = if m.origin == "path" {
                path_tree(&p, m)?;
                resolve::local_source(&p.dir, m)
            } else {
                let remote = fetch::open(ctx, &m.path)?;
                fetch::install(ctx, &remote, &m.version, &m.commit, Some(&m.tree))?;
                ctx.src_dir(&m.path, &m.version)
            };
            let files =
                package_files(&src).map_err(|s| PkgError::new(ErrorCode::Fetch, "FETCH", s))?;
            fetch::copy_files(&files, &tmp.join(&m.path))?;
        }
        // Vendored files are ordinary working files, not cache entries.
        fetch::make_tree_writable(&tmp).map_err(fetch::io_err)?;
        std::fs::write(tmp.join("modules.txt"), render_modules_txt(&lock))
            .map_err(fetch::io_err)?;
        std::fs::write(tmp.join(VENDOR_MARKER), "generated by lat mod vendor\n")
            .map_err(fetch::io_err)?;
        if vdir.exists() {
            std::fs::remove_dir_all(&vdir).map_err(fetch::io_err)?;
        }
        std::fs::rename(&tmp, &vdir).map_err(fetch::io_err)?;
        Ok(())
    })();
    if built.is_err() {
        let _ = std::fs::remove_dir_all(&tmp);
    }
    built?;
    let rows = module_rows(&lock, None);
    emit(
        args,
        "vendor",
        &module_lines(&rows),
        vec![("modules", modules_json(&rows))],
    );
    Ok(OK)
}

fn clean(args: &Args) -> PkgResult<i32> {
    let dir = cache_dir();
    fetch::make_writable_and_remove(&dir).map_err(fetch::io_err)?;
    emit(
        args,
        "clean",
        &[format!("removed module cache {}", dir.display())],
        vec![],
    );
    Ok(OK)
}
