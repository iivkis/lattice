//! `lattice-diff` — reverse-mode differentiation and Revolve checkpointing
//! (SPEC §10).
//!
//! `#[diff] fn f(…)` materialises `f::grad`, computing `(primals…, grads…)` from
//! the given cotangents. The local rules cover arithmetic, `FMA`, `matmul`,
//! `reshape`, slices, `fold` and `match`; a branch's VJP uses the primal tape, so
//! the derivative is of the branch that actually ran.
//!
//! What is *not* differentiable in 3.0.6 is rejected with `E6004/DIFF_TARGET`
//! rather than given a silently invented subgradient: `floor`/`ceil`/`trunc`/
//! `round`, float↔int casts, comparisons that feed control flow into the
//! differentiated value, and any impure or capturing target.

#![forbid(unsafe_code)]

pub mod expr;
pub mod revolve;
pub mod vjp;

pub use expr::{DiffError, Expr, NondiffReason};
pub use revolve::{revolve_schedule, RevolveSchedule, Step};
pub use vjp::{central_difference, vjp, EvalError};

/// The AD-vs-central-difference tolerance under `--fp-mode fast` (§11.3):
/// `|g_ad − g_fd| ≤ max(1e-5, 1e-5·|g_ad|)`.
pub const FAST_ABS_TOL: f64 = 1e-5;
pub const FAST_REL_TOL: f64 = 1e-5;

/// The check the conformance suite runs for `--fp-mode fast`.
pub fn within_fast_tolerance(g_ad: f64, g_fd: f64) -> bool {
    if !g_ad.is_finite() || !g_fd.is_finite() {
        return g_ad == g_fd;
    }
    (g_ad - g_fd).abs() <= f64::max(FAST_ABS_TOL, FAST_REL_TOL * g_ad.abs())
}

/// The step Revolve uses (§10): `S = min(N, max(1, ceil(log2(N + 1))))`.
pub fn snapshot_count(steps: u32) -> u32 {
    if steps == 0 {
        return 0;
    }
    let n = steps as f64;
    let log = (n + 1.0).log2().ceil() as u32;
    steps.min(log.max(1))
}
