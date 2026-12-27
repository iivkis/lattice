//! `lattice-ast` — surface/Core ASTs, source map, diagnostics, content
//! addressing, format constants and the project manifest (SPEC §1.1, §2, §3, §5,
//! §15).
#![forbid(unsafe_code)]

pub mod core;
pub mod debug;
pub mod derive;
pub mod diag;
pub mod hash;
pub mod hex;
pub mod manifest;
pub mod scalars;
pub mod span;
pub mod subcodes;
pub mod surface;
pub mod tok;

pub use core::{
    ArithKind, ArithMode, AtomicOp, BitKind, CallTarget, CastKind, CntKind, CoreFn, CoreInstr,
    CoreParam, CoreProgram, CoreRegion, Decay, FArithKind, FloatTy, FnKind, LitVal, MemOrder, Op,
    PrimTy, ReduceOrder, RegionId, Terminator, ValueId, ATTRIBUTES, DOMAIN_CANON, DOMAIN_LOCK_REQ,
    DOMAIN_PKG_TREE, DOMAIN_SIG, DOMAIN_WIRE, FORMAT_VERSION, LOCK_FORMAT, OPCODE_FAMILIES,
    PREDICATES, SUPPORTED_EDITIONS, TACTICS,
};
pub use diag::{Diagnostic, Diagnostics, ErrorCode};
pub use hash::{canonical_fn, domain_hash, hash_bytes, hash_str, sha256, wire_hash, Hash};
pub use manifest::{
    pkg_tree_hash, valid_module_path, valid_version, ArchRole, BuildMod, Executor, Lock,
    LockModule, Manifest, PackageKind, QualityProfile, Toml,
};
pub use span::{Loc, SourceFile, SourceMap, Span};
pub use surface::*;
pub use tok::{Punct, Token, TokenKind};
