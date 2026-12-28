//! `lattice-vm` — the PCC `.latb` executor (SPEC §11.1, §11.4).
//!
//! The VM is the last line of the TCB: it runs a bundle only after
//! [`container::verify`] has checked the format version, the canonical hash, the
//! `erase(core) == lir` claim, the certificate bundle and the capability mask.
//! Execution itself is LIR interpretation over a 64-byte arena with strict IEEE-754
//! semantics, driven by `lattice-exec` and traced through `lattice-runtime`.
#![forbid(unsafe_code)]

pub mod conformance;
pub mod container;
pub mod derive;
pub mod ed25519;
pub mod fast;
pub mod machine;
pub mod strbuf;
pub mod value;
pub mod vecbuf;

pub use container::{Container, Trust, Verified, FORMAT_VERSION, MAGIC};
pub use machine::{Arena, Machine, RunOutcome};
pub use value::{FpMode, Value};

/// The bundle format version this build accepts (§2.4).
pub const SUPPORTED_VERSION: u32 = FORMAT_VERSION;

/// The arena's block alignment (§11.1).
pub const ARENA_ALIGN: usize = 64;

/// The default arena size.
pub const ARENA_BYTES: usize = 1 << 20;
