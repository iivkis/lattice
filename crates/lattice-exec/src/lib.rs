//! `lattice-exec` — executors and the structured-concurrency runtime (SPEC
//! §12.6, §4.6, §11.1).
//!
//! Three execution modes, one semantic: `Single` (deterministic or not),
//! `Deterministic` (single-thread executor + virtual clock + seeded PRNG, the
//! *only* mode in which replay determinism is claimed) and `Multi` (work-stealing
//! workers). Everything here is safe Rust: a bug can lose progress, never forge a
//! certificate, because every accepted program was checked before execution.
#![allow(clippy::result_large_err)] // Diagnostic is the crate-wide error type (§15); boxing it churns every signature
#![forbid(unsafe_code)]

pub mod clock;
pub mod multi;
pub mod rng;
pub mod single;
pub mod sync;
pub mod task;
pub mod timer;

pub use clock::{Clock16, VirtualClock};
pub use multi::Multi;
pub use rng::SplitMix64;
pub use single::{Job, Poll, Single};
pub use sync::{bounded, RankedMutex, Receiver, SendError, Sender, TrySendError};
pub use task::{ExecutorMode, JobId, TaskError};
pub use timer::{TimerId, TimerWheel};

/// The default worker count: one per core, at least one (§12.6).
pub fn default_workers() -> usize {
    std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(1)
        .max(1)
}

/// The executor budget: a task may take this many steps before the executor
/// reports exhaustion instead of looping forever. It is a *liveness* bound, not a
/// semantic one.
pub const STEP_BUDGET: u64 = 10_000_000;

/// Why an execution stopped.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunReport {
    pub jobs_run: usize,
    pub steps: u64,
    pub spawns: usize,
    pub panics: usize,
}

impl RunReport {
    pub fn empty() -> RunReport {
        RunReport {
            jobs_run: 0,
            steps: 0,
            spawns: 0,
            panics: 0,
        }
    }
}
