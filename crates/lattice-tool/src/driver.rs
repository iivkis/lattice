//! In-process `lat` driver for test harnesses: one `--serve` daemon per
//! thread instead of a subprocess per case. Startup (binary load, the
//! stdlib parse behind `OnceLock`s) is paid once per test binary, and
//! the daemon's analysis cache (`load` in the CLI) lets the legs of one
//! program — run, build, replay — share a single expansion.
//!
//! The cache key is computed here, client-side, from what the test
//! itself wrote: the normalized argv (command reduced to the class
//! `load` cares about, output-only flags dropped), the contents of the
//! input files it names (a `lat.toml` input hashes its whole package
//! tree, capped), the `lat.toml` a `.lat` input discovers, and the
//! `LAT_CLANG`/`PATH` environment the header preflight resolves
//! through. Anything unhashable (missing files, oversized trees,
//! newline-bearing argv the line protocol cannot frame) simply runs
//! uncached — or, for unframable argv, as a plain subprocess. The key
//! only ever *misses* on doubt; a hit requires byte-identical inputs.

use std::io::{BufRead, BufReader, Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, ChildStdout, Command, Stdio};

/// One daemon request's outcome, shaped like a subprocess `Output`.
pub struct DriverOut {
    pub code: i32,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

impl DriverOut {
    /// Convert to the `std::process::Output` every test helper already
    /// returns, so switching a helper to the daemon changes no call site.
    pub fn into_output(self) -> std::process::Output {
        let raw = if self.code >= 0 {
            self.code << 8
        } else {
            255 << 8
        };
        #[cfg(unix)]
        let status = {
            use std::os::unix::process::ExitStatusExt;
            std::process::ExitStatus::from_raw(raw)
        };
        #[cfg(not(unix))]
        let status = dummy_status(self.code);
        std::process::Output {
            status,
            stdout: self.stdout,
            stderr: self.stderr,
        }
    }
}

#[cfg(not(unix))]
fn dummy_status(code: i32) -> std::process::ExitStatus {
    std::process::Command::new("cmd")
        .args(["/c", "exit", &code.max(0).to_string()])
        .status()
        .expect("status probe")
}

/// A `lat --serve` daemon and the framed request/response protocol on
/// its stdin/stdout (see `lattice_bindhost::serve`).
pub struct Driver {
    lat: String,
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Driver {
    pub fn spawn(lat: &str) -> std::io::Result<Driver> {
        let mut child = Command::new(lat)
            .arg("--serve")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()?;
        let stdin = child.stdin.take().expect("daemon stdin");
        let stdout = BufReader::new(child.stdout.take().expect("daemon stdout"));
        Ok(Driver {
            lat: lat.to_string(),
            child,
            stdin,
            stdout,
        })
    }

    /// Run one CLI invocation. `env` entries override the daemon's
    /// environment for this request only; `cwd`, when given, is the
    /// request's working directory.
    pub fn run(
        &mut self,
        args: &[&str],
        env: &[(&str, &str)],
        cwd: Option<&Path>,
    ) -> DriverOut {
        self.run_full(args, env, &[], cwd)
    }

    /// Like `run`, but `remove` names are unset for this request only
    /// (matching `Command::env_remove`).
    pub fn run_full(
        &mut self,
        args: &[&str],
        env: &[(&str, &str)],
        remove: &[&str],
        cwd: Option<&Path>,
    ) -> DriverOut {
        if !framable(args, env, cwd) || remove.iter().any(|k| k.contains('\n')) {
            return self.subprocess_full(args, env, remove, cwd);
        }
        let key = cache_key(args, env, cwd);
        let mut req = String::new();
        req.push_str(&format!(
            "REQ {} {} {} {}\n",
            args.len(),
            env.len() + remove.len(),
            cwd.is_some() as u8,
            key.is_some() as u8
        ));
        for a in args {
            req.push_str(a);
            req.push('\n');
        }
        for (k, v) in env {
            req.push_str(&format!("{k}={v}\n"));
        }
        for k in remove {
            req.push_str(&format!("!{k}\n"));
        }
        if let Some(cwd) = cwd {
            req.push_str(&format!("{}\n", cwd.display()));
        }
        if let Some(key) = &key {
            req.push_str(key);
            req.push('\n');
        }
        if self.stdin.write_all(req.as_bytes()).is_err() || self.stdin.flush().is_err() {
            return self.subprocess_full(args, env, remove, cwd);
        }
        let mut header = String::new();
        if self.stdout.read_line(&mut header).unwrap_or(0) == 0 {
            return self.subprocess_full(args, env, remove, cwd);
        }
        let nums: Vec<i64> = header
            .split_whitespace()
            .skip(1)
            .filter_map(|w| w.parse().ok())
            .collect();
        if nums.len() < 3 || !header.starts_with("RESP") {
            return self.subprocess_full(args, env, remove, cwd);
        }
        let (code, olen, elen) = (nums[0] as i32, nums[1] as usize, nums[2] as usize);
        let mut out = vec![0u8; olen];
        let mut err = vec![0u8; elen];
        let _ = self.stdout.read_exact(&mut out);
        let _ = self.stdout.read_exact(&mut err);
        DriverOut {
            code,
            stdout: out,
            stderr: err,
        }
    }

    fn subprocess(
        &mut self,
        args: &[&str],
        env: &[(&str, &str)],
        cwd: Option<&Path>,
    ) -> DriverOut {
        self.subprocess_full(args, env, &[], cwd)
    }

    fn subprocess_full(
        &mut self,
        args: &[&str],
        env: &[(&str, &str)],
        remove: &[&str],
        cwd: Option<&Path>,
    ) -> DriverOut {
        let mut cmd = Command::new(&self.lat);
        cmd.args(args).stdin(Stdio::null()).envs(env.iter().copied());
        for k in remove {
            cmd.env_remove(k);
        }
        if let Some(cwd) = cwd {
            cmd.current_dir(cwd);
        }
        let out = cmd.output().expect("run lat");
        DriverOut {
            code: out.status.code().unwrap_or(-1),
            stdout: out.stdout,
            stderr: out.stderr,
        }
    }
}

impl Drop for Driver {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

thread_local! {
    static DRIVER: std::cell::RefCell<Option<(String, Driver)>> =
        const { std::cell::RefCell::new(None) };
}

/// Run `f` against this thread's daemon (spawned on first use, killed
/// at thread exit). Tests on one thread share it sequentially; threads
/// never share a daemon, so parallel tests keep their parallelism.
pub fn with_driver<R>(lat: &str, f: impl FnOnce(&mut Driver) -> R) -> R {
    DRIVER.with(|slot| {
        let mut slot = slot.borrow_mut();
        let stale = slot.as_ref().is_some_and(|(path, _)| path != lat);
        if slot.is_none() || stale {
            let driver = Driver::spawn(lat).expect("spawn lat --serve daemon");
            *slot = Some((lat.to_string(), driver));
        }
        let (_, driver) = slot.as_mut().expect("driver just spawned");
        f(driver)
    })
}

fn framable(args: &[&str], env: &[(&str, &str)], cwd: Option<&Path>) -> bool {
    !args.iter().any(|a| a.contains('\n'))
        && !env.iter().any(|(k, v)| k.contains('\n') || v.contains('\n'))
        && cwd.is_none_or(|c| !c.to_string_lossy().contains('\n'))
}

/// The analysis-cache key for one request (see the module docs). `None`
/// means "do not cache this one" — every doubt resolves that way.
fn cache_key(args: &[&str], env: &[(&str, &str)], cwd: Option<&Path>) -> Option<String> {
    let (cmd, rest) = args.split_first()?;
    // The class load() branches on: `opts.preflight` is set for exactly
    // check/build/run/test/replay; every other command analyzes with it
    // false, and the header-preflight diagnostics can differ.
    let class = match *cmd {
        "check" | "build" | "run" | "test" | "replay" => "checked",
        _ => "plain",
    };
    // Whitelist normalization: of all flags, only `--mod` (vendored vs
    // cached sources), `--triple` (target facts) and `--caps` (the
    // `.latb` trust step inside `load` checks the requested grant
    // against the bundle's own mask) reach an analysis; everything
    // else — outputs, targets, backends, entry, runtime args — shapes
    // only what a command does with the analysis, so run/build/replay
    // legs of one program share a key.
    // Value-taking flags outside the list merely cost a miss (their
    // value reads as a positional), never a false hit.
    let value_flags = [
        "-o", "--output", "--target", "--backend", "--trace", "--entry", "--arg",
        "--out", "--format", "--edition", "--policy", "--shade",
    ];
    let mut norm: Vec<&str> = Vec::new();
    let mut i = 0;
    while i < rest.len() {
        let a = rest[i];
        if a == "--mod"
            || a == "--triple"
            || a == "--caps"
            || a.starts_with("--mod=")
            || a.starts_with("--triple=")
            || a.starts_with("--caps=")
        {
            norm.push(a);
            if let Some(v) = rest.get(i + 1) {
                norm.push(v);
            }
            i += 2;
            continue;
        }
        if a.starts_with('-') {
            i += if value_flags.contains(&a) { 2 } else { 1 };
            continue;
        }
        norm.push(a);
        i += 1;
    }
    let base: PathBuf = cwd.map(|c| c.to_path_buf()).unwrap_or_default();
    let mut parts: Vec<Vec<u8>> = Vec::new();
    parts.push(class.as_bytes().to_vec());
    for a in &norm {
        parts.push(a.as_bytes().to_vec());
    }
    let env_value = |name: &str| -> String {
        env.iter()
            .find(|(k, _)| *k == name)
            .map(|(_, v)| v.to_string())
            .unwrap_or_else(|| std::env::var(name).unwrap_or_default())
    };
    parts.push(env_value("LAT_CLANG").into_bytes());
    parts.push(env_value("PATH").into_bytes());
    // The package cache `load` resolves vendored/cached sources
    // through — its *contents*, not just its path: package tests delete
    // and restore cache entries between legs of one program.
    let cache_dir = env_value("LATTICE_CACHE");
    parts.push(cache_dir.clone().into_bytes());
    if !cache_dir.is_empty() {
        let cache_path = Path::new(&cache_dir);
        if cache_path.is_dir() {
            hash_tree(cache_path, &mut parts)?;
        }
    }
    let mut files_hashed = 0usize;
    for a in &norm {
        if a.starts_with('-') {
            continue;
        }
        let path = base.join(a);
        if !path.is_file() {
            continue;
        }
        files_hashed += 1;
        if path.file_name().is_some_and(|n| n == "lat.toml") {
            hash_tree(path.parent()?, &mut parts)?;
        } else {
            hash_file(&path, &mut parts)?;
            // A `.lat` input's settings come from the `lat.toml` it
            // discovers; include the nearest one's contents.
            let mut dir = path.parent().map(|p| p.to_path_buf());
            while let Some(d) = dir {
                let toml = d.join("lat.toml");
                if toml.is_file() {
                    hash_file(&toml, &mut parts)?;
                    break;
                }
                dir = d.parent().map(|p| p.to_path_buf());
            }
        }
    }
    if files_hashed == 0 {
        return None;
    }
    let mut buf = Vec::new();
    for part in &parts {
        buf.extend_from_slice(&(part.len() as u64).to_le_bytes());
        buf.extend_from_slice(part);
    }
    let digest = lattice_ast::hash::sha256(&buf);
    Some(digest.iter().map(|b| format!("{b:02x}")).collect())
}

/// Whether a tree file can be an *input* to an analysis (as opposed to
/// a product an earlier leg wrote there). Denylist, not whitelist: the
/// vendoring tests tamper with `vendor/modules.txt`, so an extension
/// list would silently miss inputs. Products are the known artifacts —
/// traces, maps, IR, native binaries, bundles (a bundle named directly
/// as an argument is hashed by `hash_file`, never as a tree member) —
/// plus extensionless files too large to be text somebody wrote.
fn is_input_file(path: &Path) -> bool {
    match path.extension().and_then(|e| e.to_str()) {
        Some(
            "latr" | "latmap" | "ll" | "o" | "obj" | "a" | "so" | "dll" | "dylib"
            | "native" | "bin" | "exe" | "latb" | "profraw" | "gcda" | "gcno",
        ) => false,
        Some(_) => true,
        None => std::fs::metadata(path).map(|m| m.len() <= 64 * 1024).unwrap_or(false),
    }
}

fn hash_file(path: &Path, parts: &mut Vec<Vec<u8>>) -> Option<()> {
    let bytes = std::fs::read(path).ok()?;
    if bytes.len() > 16 * 1024 * 1024 {
        return None;
    }
    parts.push(path.to_string_lossy().into_owned().into_bytes());
    parts.push(bytes);
    Some(())
}

/// Hash the *input* files under `dir` (relative paths, sorted): the
/// sources and settings a package analysis reads — never its products.
/// A run leg writes its `.latr` trace (and a build its binary/.latmap)
/// into the tree; hashing those would poison the key for the next leg
/// and defeat the sharing the cache exists for.
fn hash_tree(dir: &Path, parts: &mut Vec<Vec<u8>>) -> Option<()> {
    let mut files: Vec<PathBuf> = Vec::new();
    let mut stack = vec![dir.to_path_buf()];
    let mut total: u64 = 0;
    while let Some(d) = stack.pop() {
        for entry in std::fs::read_dir(&d).ok()? {
            let entry = entry.ok()?;
            let path = entry.path();
            if path.is_dir() {
                let name = path.file_name().unwrap_or_default();
                if name == ".git" || name == "target" {
                    continue;
                }
                stack.push(path);
            } else if path.is_file() && is_input_file(&path) {
                total += std::fs::metadata(&path).ok()?.len();
                if files.len() >= 128 || total > 16 * 1024 * 1024 {
                    return None;
                }
                files.push(path);
            }
        }
    }
    files.sort();
    for f in files {
        let rel = f
            .strip_prefix(dir)
            .unwrap_or(&f)
            .to_string_lossy()
            .into_owned();
        parts.push(rel.into_bytes());
        parts.push(std::fs::read(&f).ok()?);
    }
    Some(())
}
