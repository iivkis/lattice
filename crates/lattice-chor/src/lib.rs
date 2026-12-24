//! `lattice-chor` — choreographies: endpoint projection and the three laws
//! (SPEC §9).
//!
//! A `chor fn` describes a *global* interaction. Endpoint projection (EPP)
//! synthesises one `fn` per node — each a strand with its own fresh token — and
//! injects the `net` capability into the projection that talks to a peer. The
//! laws are checked in the spec's diagnostic order: locality `E6001`, knowledge of
//! choice `E6002`, escrow linearity `E6003`.
#![allow(clippy::result_large_err)] // Diagnostic is the crate-wide error type (§15); boxing it churns every signature
#![forbid(unsafe_code)]

pub mod ast;
pub mod check;
pub mod epp;
pub mod escrow;
pub mod koc;
pub mod locality;

pub use ast::{Arm, ChorExpr, ChorFn, ChorStmt, Located, Node};
pub use check::{check_chor, ChorVerdict};
pub use epp::{project, LocalFn, LocalOp};
