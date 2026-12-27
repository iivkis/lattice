//! Why a command did not answer — and therefore its exit code (§13).
//!
//! The exit code is a property of the *failure kind*, never of a message's
//! spelling. Before this module a handler returned `Result<i32, String>` and
//! `run` decided with `msg.contains("not implemented in this build")`; the
//! producer of that text had been removed, so the branch was dead, and three
//! commands (`format`, `verify-bundle`, `replay`) reported a missing input file
//! as a usage error — the same failure that `check` reports as `E1001/IO`,
//! exit 1. An exit code that a string can decide is an exit code that can lie
//! (D-85).
//!
//! Three kinds exist, and each command states which one it is:
//!
//! * [`CliError::Usage`] — the command line itself is wrong: exit 2, with the
//!   flag table. A bare `String` converts here, because a command's own texts
//!   are command-line complaints and that is the safe default.
//! * [`CliError::Rejected`] — the input is rejected: exit 1, rendered by the
//!   one §15 diagnostic renderer (CEGSS line or the `--json` array), the same
//!   channel `check` uses.
//! * Exit 3 (unavailable) is not an error a handler returns: a command that
//!   cannot answer says so explicitly with `Ok(UNAVAILABLE)`, because "I did
//!   not answer" is a verdict about the command, not about the input.

use crate::args::Args;
use lattice_ast::diag::Diagnostic;

/// A command that could not finish, with the exit code it implies.
#[derive(Debug)]
pub enum CliError {
    /// Exit 2: the command line is wrong; printed with the flag table.
    Usage(String),
    /// Exit 1: the input is rejected; printed as a structured diagnostic.
    /// `path` is the file the diagnostic is about, when the command knows it:
    /// the CEGSS line starts with the path, and a rejection about `nope.latb`
    /// must not read `REJECT :1`.
    Rejected {
        diagnostic: Diagnostic,
        path: Option<String>,
    },
}

impl CliError {
    /// `§13`/§15.2: 1 for a rejected input, 2 for a wrong command line.
    pub fn exit_code(&self) -> i32 {
        match self {
            CliError::Usage(_) => 2,
            CliError::Rejected { .. } => 1,
        }
    }

    /// A rejection about no particular file.
    pub fn rejected(diagnostic: Diagnostic) -> CliError {
        CliError::Rejected {
            diagnostic,
            path: None,
        }
    }

    /// The diagnostic inside a rejection, for the renderer that owns `--json`.
    pub fn diagnostic(&self) -> Option<(&Diagnostic, &str)> {
        match self {
            CliError::Rejected { diagnostic, path } => {
                Some((diagnostic, path.as_deref().unwrap_or("")))
            }
            CliError::Usage(_) => None,
        }
    }
}

impl From<String> for CliError {
    /// A bare message is a usage error: `?` on a helper that returns
    /// `Result<_, String>` keeps the pre-existing behaviour instead of
    /// silently changing an exit code. A helper whose failure is about the
    /// *input* returns [`CliError::Rejected`] and says so.
    fn from(msg: String) -> CliError {
        CliError::Usage(msg)
    }
}

impl std::fmt::Display for CliError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            CliError::Usage(m) => f.write_str(m),
            CliError::Rejected { diagnostic, .. } => f.write_str(&diagnostic.message),
        }
    }
}

/// A usage error: the message, then the flag table (§15.2).
pub fn usage_error(msg: &str) -> CliError {
    CliError::Usage(format!("lat: {msg}\n\n{}", Args::help_text()))
}
