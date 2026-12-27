//! `lattice-llvm` — the LIR → LLVM IR backend (SPEC §11.2).
//!
//! The pipeline is `clang -fsyntax-only` (bind preflight) → LIR → LLVM IR
//! (opaque pointers) → `opt -passes=verify` → native. A missing or failing
//! toolchain is `E5005/BACKEND`; there is **no VM fallback**, because a silent
//! fallback would turn a build error into a different program.
//!
//! Invariants the emitter maintains (§11.2):
//! * no bounds checks in safe code — every index is `Fin`-proven;
//! * no vtables;
//! * `align 64` on every allocation;
//! * `copy_slice` → `llvm.memcpy`;
//! * `clz`/`ctz` → `llvm.ctlz`/`llvm.cttz`;
//! * float → int is saturating (`llvm.fptosi.sat`);
//! * `checked` arithmetic lowers to the plain operation: its precondition is a
//!   discharged certificate, so the overflow case is unreachable by construction.
//!   The TCB, not a runtime branch, carries that proof.
//!
//! The crate is safe Rust: it writes text and, when a toolchain is present, runs
//! it — it never generates code in-process.
#![forbid(unsafe_code)]

pub mod driver;
pub mod emit;
pub mod toolchain;
pub mod translate;
pub mod verify;

pub use driver::{build, hosted_runtime_for, Artifacts, BuildTarget, HostedRuntime};
pub use emit::{emit_module, EmitOptions};
pub use toolchain::{ToolKind, Toolchain};
pub use verify::{verify_ir, IrError};
