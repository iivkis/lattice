//! `lattice-runtime` — the `.latr` v3 trace and the audited boundary shims
//! (SPEC §11.1, §12.6, §7.2).
//!
//! The trace has a **global** sequence number: recorder, VM and executor agree on
//! one total order, which is what makes replay a checkable claim rather than a
//! narrative. A v2 trace still verifies — its records are well-formed — but it
//! carries no determinism claim, and the loader says so with `E8003`
//! (`LATR_TOO_OLD`).
//!
//! The one place `unsafe` lives outside `lattice-jit` is [`ffi`]: VM
//! bind dispatch (`dlopen` + `libffi`, §7.2 rule 5, D-105), declared in
//! the audit's `UNSAFE_BY_DESIGN` table and bounded there to that
//! module — every other file in this crate stays safe Rust. There is
//! no executor and no protocol code here (§11.1 LoC budget).

#![deny(unsafe_code)]
#![deny(unsafe_op_in_unsafe_fn)]

#[allow(unsafe_code)]
pub mod ffi;
pub mod record;
pub mod recorder;
pub mod replay;
pub mod verify;

pub use record::{RecordKind, TraceRecord};
pub use recorder::Recorder;
pub use replay::{Replay, TraceError};
pub use verify::check_replay;

/// The trace format version this build writes.
pub const LATR_VERSION: u32 = 3;

/// The magic at the head of a `.latr` file.
pub const LATR_MAGIC: &[u8; 4] = b"LATR";

/// The domain used when hashing a trace for the manifest.
pub const DOMAIN_TRACE: &str = "LATTICE-TRACE-v3";

/// The runtime's line-count budget (CONFORMANCE, §11.1).
pub const LOC_BUDGET: usize = 1200;
