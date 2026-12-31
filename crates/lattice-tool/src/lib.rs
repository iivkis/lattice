//! `lattice-tool` — the developer-facing tooling contract (SPEC §13).
//!
//! `stats`, `mask`, `view`, `doc` and `format` operate on the same expanded module
//! the compiler sees, so a report can never disagree with a build. The JSON the
//! LSP/MCP front-ends consume is hand-rolled (no serde) and stable: field order is
//! fixed, numbers are unquoted, and every diagnostic carries `code`, `subcode`,
//! `file`, `span`, `message` — the same shape `lat check --json` prints.

#![forbid(unsafe_code)]

pub mod audit;
pub mod doc;
pub mod examples;
pub mod explain;
pub mod format;
pub mod json;
pub mod mask;
pub mod rewrite;
pub mod scratch;
pub mod stats;
pub mod stdlib_index;
pub mod view;

pub use audit::{audit_repo, AuditReport, Check};
pub use json::{json_array, json_diagnostic, json_object, json_string, Json};
pub use mask::{opcode_mask, OpcodeFamily};
pub use stats::Stats;
pub use view::ssmf_view;
