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

/// The default step ceiling of one `lat run` frame.
///
/// It is a **liveness** bound, not a semantic one: the interpreter is a total
/// function, so a program that never terminates has to stop somewhere and say so
/// (`E4005/VM: step budget exhausted`) instead of hanging the gate that ran it.
/// Ten million steps is not a promise about `cost(time <= …)`: the algebra counts
/// weighted operations, the ceiling counts LIR steps, and the two do not divide
/// into each other (`DEVIATIONS.md` D-136).
pub const DEFAULT_STEPS: u64 = 10_000_000;

/// The step ceiling for this process: `LAT_STEPS` overrides it, and `0` removes it.
///
/// Unset keeps [`DEFAULT_STEPS`]; a number is that number of LIR steps; `0` means
/// "no ceiling" (`u64::MAX`, unreachable in practice). The lever exists because
/// the ceiling is *policy* — a guard for gates and CI — while the mechanism is a
/// counter compared once per step (`docs/tools/DEBUGGING.md`).
pub fn step_budget() -> u64 {
    match std::env::var("LAT_STEPS")
        .ok()
        .and_then(|v| v.trim().parse::<u64>().ok())
    {
        None => DEFAULT_STEPS,
        Some(0) => u64::MAX,
        Some(n) => n,
    }
}

/// The arena ceiling for this process: `LAT_ARENA` overrides it, `0` lifts it to
/// the largest block the pointer space can name.
///
/// Unset keeps [`ARENA_BYTES`]. The arena is a bump allocator whose blocks are
/// named by `u32` offsets (`DEVIATIONS.md` D-136), so `LAT_ARENA=0` means
/// `u32::MAX` bytes — the structural maximum, not infinity. Raising it is safe for
/// semantics (fresh memory is still zeroed) and unsafe for the machine: the
/// process now answers an out-of-memory kill instead of `E5005/VM: arena
/// exhausted`.
pub fn arena_bytes() -> usize {
    match std::env::var("LAT_ARENA")
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
    {
        None => ARENA_BYTES,
        Some(0) => u32::MAX as usize,
        Some(n) => n,
    }
}

/// The default arena size.
///
/// Raised from 1 Mi when the elements of a `Vec[u64]` stopped being a byte in the
/// block plus a `Value` in a table the budget never saw, and became one packed
/// eight-byte lane in the block (`vecbuf::LANE_BYTES`, DEVIATIONS D-98 step 3).
/// Real memory per element fell from 33 bytes to 8; the budget has to grow with the
/// representation or the capacity shrinks, and a benchmark that used to fit in the
/// old arena would start trapping on `E5005` for a change that made it smaller.
/// Eight Mi is the headroom the two vector benchmarks need at their documented
/// sizes (`docs/perf/BENCH.md` §4).
pub const ARENA_BYTES: usize = 8 << 20;
