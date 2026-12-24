//! `lattice-solver` — pure-Rust certifying solvers (SPEC §6.3): `lia`, `bit`,
//! `set`, `arr`, `sep`, `cong`, `cost`, and the `auto` cascade.
//!
//! Every tactic returns a `ProofCert` that `lattice-core` re-checks. A tactic
//! that cannot close a goal returns a rejection carrying either a concrete
//! counterexample (CEGSS) or the residual sub-goal (§0.1(1), §6.3).
#![allow(clippy::result_large_err)] // Diagnostic is the crate-wide error type (§15); boxing it churns every signature
#![forbid(unsafe_code)]

pub mod bmc;
pub mod counterexample;
pub mod interval;
pub mod linarith;
pub mod omega;
pub mod simplex;
pub mod tactics;

pub use counterexample::{Counterexample, Reject};
pub use lattice_core::Goal;
pub use simplex::{Budget, BudgetExceeded, Lp, Outcome};
pub use tactics::{solve, SolveOutcome, Tactic};
