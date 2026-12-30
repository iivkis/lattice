//! `lattice-vm` — the PCC `.latb` executor (SPEC §11.1, §11.4).
//!
//! The VM is the last line of the TCB: it runs a bundle only after
//! [`container::verify`] has checked the format version, the canonical hash, the
//! certificate bundle (§11.4, D-96: receipts re-checked without the Core
//! program, never by recomputing the lowering) and the capability mask.
//! Execution itself is LIR interpretation over a 64-byte arena with strict IEEE-754
//! semantics, driven by `lattice-exec` and traced through `lattice-runtime`.
#![forbid(unsafe_code)]

pub mod cert_ser;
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
///
/// Raised from 1 MiB when the elements of a `Vec[u64]` stopped being a byte in the
/// block plus a `Value` in a table the budget never saw, and became one packed
/// eight-byte lane in the block (`vecbuf::LANE_BYTES`, DEVIATIONS D-98 step 3).
/// Real memory per element fell from 33 bytes to 8; the budget has to grow with the
/// representation or the capacity shrinks, and a benchmark that used to fit in the
/// old arena would start trapping on `E5005` for a change that made it smaller.
/// Eight MiB is the headroom the two vector benchmarks need at their documented
/// sizes (`docs/perf/BENCH.md` §4).
pub const ARENA_BYTES: usize = 8 << 20;
