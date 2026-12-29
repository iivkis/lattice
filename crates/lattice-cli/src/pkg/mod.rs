//! The package manager `lat mod` (SPEC §1.3). It lives in `lattice-cli` and is
//! outside the TCB: everything it fetches is re-verified against `lat.lock`
//! and then checked by the ordinary compiler gates.
//!
//! Layout:
//! * `version` — semver, major-suffix rules, pseudo-versions (§1.3.2);
//! * `git`     — system `git` through argument arrays only (§1.3.8);
//! * `fetch`   — repository discovery, mirrors, manifests, installs, cache;
//! * `resolve` — minimal version selection and lock construction (§1.3.5/§1.3.7);
//! * `imports` — string-import checks for `check`/`build`/`run`/`test` (§1.3.9);
//! * `load`    — attaches the sources of imported modules to the program;
//! * `cmd`     — the subcommands (§1.3.10).

pub mod cmd;
pub mod fetch;
pub mod git;
pub mod imports;
pub mod load;
pub mod resolve;
pub mod version;

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::span::Span;
use std::path::PathBuf;

/// A package-manager failure: the §1.3.12 code and subcode, and a message.
#[derive(Clone, Debug)]
pub struct PkgError {
    pub code: ErrorCode,
    pub sub: &'static str,
    pub msg: String,
}

pub type PkgResult<T> = Result<T, PkgError>;

impl PkgError {
    pub fn new(code: ErrorCode, sub: &'static str, msg: impl Into<String>) -> PkgError {
        PkgError {
            code,
            sub,
            msg: msg.into(),
        }
    }

    pub fn diagnostic(&self) -> Diagnostic {
        Diagnostic::new(self.code, Span::dummy(), self.msg.clone()).with_subcode(self.sub)
    }
}

/// Module cache root: `$LATTICE_CACHE`, else `$XDG_CACHE_HOME/lattice/mod`,
/// else `$HOME/.cache/lattice/mod` (§1.3.8).
pub fn cache_dir() -> PathBuf {
    if let Some(d) = std::env::var_os("LATTICE_CACHE").filter(|d| !d.is_empty()) {
        return PathBuf::from(d);
    }
    if let Some(d) = std::env::var_os("XDG_CACHE_HOME").filter(|d| !d.is_empty()) {
        return PathBuf::from(d).join("lattice").join("mod");
    }
    let home = std::env::var_os("HOME")
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."));
    home.join(".cache").join("lattice").join("mod")
}

/// `LAT_OFFLINE=1` or `--offline`: no network is attempted (§1.3.8).
pub fn offline_requested(flag: bool) -> bool {
    flag || std::env::var("LAT_OFFLINE")
        .map(|v| v == "1")
        .unwrap_or(false)
}
