//! Where scratch files live.
//!
//! Cross-compile trees, §7.2 preflight probes, MCP session roots and test
//! fixtures all need a directory they may write and delete. Each used to call
//! `std::env::temp_dir()` itself, which made the choice of location a fact
//! repeated at every call site and left the tests unable to say where their
//! trees went. One function answers the question instead (DIRECTION §10.1):
//! `LAT_SCRATCH` when set, the system temporary directory otherwise.
//!
//! Naming and lifetime stay with the caller: a caller that runs in parallel
//! still makes its own unique subdirectory.

use std::path::PathBuf;

/// The scratch root, created if missing.
pub fn base() -> PathBuf {
    let base = match std::env::var_os("LAT_SCRATCH") {
        Some(dir) => PathBuf::from(dir),
        None => std::env::temp_dir(),
    };
    let _ = std::fs::create_dir_all(&base);
    base
}
