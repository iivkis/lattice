//! `lattice-lir` — erasure and the low-level IR (SPEC §11.1).
//!
//! LIR is what executes. It is obtained from Core by *erasing* everything the
//! type system already proved: the ghost layer (`Prop`, proof terms, `Nat`/`Fin`
//! indices), `assert`, `Cap`, logical `LockLevel` tokens, `Region`,
//! `CellTicket` and static-base `Mmio`. Erasure is total and mechanical: it never
//! re-checks anything, and it never invents a value.
//!
//! What LIR keeps or computes: `#[repr("C")]` layouts, `#[export]` tables, safe C
//! trampolines for binds with buffer returns, stack promotion (`Arr` ≤ 4096 B
//! becomes a 64-byte-aligned frame slot), FBIP for tail `own` returns, and
//! `ExplicitZeroize` for `Secret` temporaries. Async functions become explicit
//! state machines: one `poll` function per `async fn`, with the live-across-await
//! locals as the state struct.

#![forbid(unsafe_code)]

pub mod erase;
pub mod exports;
pub mod fnptr;
pub mod layout;
pub mod lir;
pub mod payload;
pub mod promote;
pub mod specialise;

pub use erase::{erase_fn, erase_program, validate_program, EraseOptions, EraseReport};
pub use exports::{ExportEntry, ExportTable, Trampoline};
pub use layout::{Layout, LayoutEnv, Repr};
pub use lir::{LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy, LirValue};
pub use promote::{plan_frame, promote, PromotePlan};

/// The stack-promotion threshold of §11.1: an `Arr` up to this size is a frame
/// slot, not a heap allocation.
pub const STACK_PROMOTION_LIMIT: u32 = 4096;

/// Allocations are aligned to 64 bytes (§11.2, §11.1 arena).
pub const ALLOC_ALIGN: u32 = 64;

#[cfg(test)]
pub(crate) fn test_type(src: &str) -> lattice_ast::surface::Type {
    let file = lattice_parser::parse_program(0, &format!("fn f(x: {src}) {{}}"));
    assert!(
        file.diagnostics.is_empty(),
        "bad test type `{src}`: {:?}",
        file.diagnostics
            .iter()
            .map(|d| d.message.clone())
            .collect::<Vec<_>>()
    );
    match &file.program.items[0].kind {
        lattice_ast::surface::ItemKind::Fn(f) => f.params[0].ty().cloned().expect("param type"),
        _ => panic!("not a fn"),
    }
}
