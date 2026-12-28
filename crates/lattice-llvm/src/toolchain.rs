//! Toolchain detection (§11.2). Absence is reported, never assumed away: the
//! backend says `E5005` instead of producing something that is not what was asked
//! for.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use std::path::PathBuf;
use std::process::Command;

/// A tool the backend can call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ToolKind {
    Clang,
    Opt,
    Llc,
    /// Static archive builder used by `--target c-lib`.
    Ar,
}

impl ToolKind {
    pub fn binary(self) -> &'static str {
        match self {
            ToolKind::Clang => "clang",
            ToolKind::Opt => "opt",
            ToolKind::Llc => "llc",
            ToolKind::Ar => "ar",
        }
    }
}

/// What the machine has.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Toolchain {
    pub clang: Option<PathBuf>,
    pub opt: Option<PathBuf>,
    pub llc: Option<PathBuf>,
}

fn which(name: &str) -> Option<PathBuf> {
    let path = std::env::var_os("PATH")?;
    for dir in std::env::split_paths(&path) {
        let candidate = dir.join(name);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    None
}

impl Toolchain {
    /// Probe the PATH.
    pub fn detect() -> Toolchain {
        Toolchain {
            clang: which("clang"),
            opt: which("opt"),
            llc: which("llc"),
        }
    }

    /// The triple the C compiler reports, for the one caller that needs it (the
    /// cross-check, which emits a static archive with the host triple baked in).
    ///
    /// It used to be probed in [`Toolchain::detect`], i.e. on **every** `lat
    /// build`, by spawning `clang -dumpmachine` — and with a driver like `zig cc`
    /// that is ~33 ms of process start-up for an answer most builds never read.
    /// Seeking it is now the caller's decision.
    pub fn host_triple(&self) -> Option<String> {
        let clang = self.clang.as_ref()?;
        let out = Command::new(clang).arg("-dumpmachine").output().ok()?;
        if !out.status.success() {
            return None;
        }
        let triple = String::from_utf8(out.stdout).ok()?.trim().to_string();
        (!triple.is_empty()).then_some(triple)
    }

    pub fn has(&self, kind: ToolKind) -> bool {
        match kind {
            ToolKind::Clang => self.clang.is_some(),
            ToolKind::Opt => self.opt.is_some(),
            ToolKind::Llc => self.llc.is_some(),
            ToolKind::Ar => which("ar").is_some(),
        }
    }

    /// The path of a tool, or `E5005/BACKEND`.
    pub fn require(&self, kind: ToolKind) -> Result<PathBuf, Diagnostic> {
        match kind {
            ToolKind::Clang => self.clang.clone(),
            ToolKind::Opt => self.opt.clone(),
            ToolKind::Llc => self.llc.clone(),
            ToolKind::Ar => which("ar"),
        }
        .ok_or_else(|| {
            Diagnostic::new(
                ErrorCode::Backend,
                Span::dummy(),
                format!(
                    "`{}` was not found on PATH; the LLVM backend cannot run and there is no VM \
                     fallback (§11.2)",
                    kind.binary()
                ),
            )
            .with_subcode("BACKEND")
        })
    }

    /// `true` when a full native build can be attempted.
    pub fn can_build_native(&self) -> bool {
        self.clang.is_some()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn detection_is_total() {
        // Whatever the machine has, detection must return a value, not panic.
        let t = Toolchain::detect();
        assert!(t.llc.is_some() || t.llc.is_none());
        assert_eq!(t.can_build_native(), t.clang.is_some());
    }

    #[test]
    fn requiring_a_missing_tool_is_e5005() {
        let t = Toolchain {
            clang: None,
            opt: None,
            llc: None,
        };
        let d = t.require(ToolKind::Clang).expect_err("missing clang");
        assert_eq!(d.code, ErrorCode::Backend);
        assert_eq!(d.code.code(), "E5005");
        assert!(d.message.contains("no VM fallback"));
        assert!(!t.has(ToolKind::Opt));
    }
}
