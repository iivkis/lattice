//! Every diagnostic subcode, in one list.
//!
//! A subcode (`E2002/ARITH_OVERFLOW`) is a string at the point it is
//! constructed, which made 146 of them a vocabulary nobody could enumerate — and
//! `lat check --json` publishes them, so a consumer needs the set to be stable
//! (DIRECTION §10.1). The list below *is* the vocabulary.
//!
//! It is held to the code by `crates/lattice-cli/tests/subcodes.rs`, which
//! sweeps the tree in both directions: every subcode literal near a
//! construction site must be registered, and every registered name must be
//! constructed somewhere. The check is not at run time on purpose — a
//! diagnostic reports a broken program and must never panic instead.
//!
//! The name says what the program did, not what the checker felt: `ARITH_OVERFLOW`,
//! not `BAD_MATH`. A new subcode costs one line here.

/// All subcodes, sorted.
pub const ALL: &[&str] = &[
    "AMBIGUOUS_CONTENT_IMPORT",
    "AMBIGUOUS_MODULE_FILE",
    "AR",
    "AWAIT_CONTEXT",
    "BACKEND",
    "BAD_SIG",
    "BAD_TAG",
    "BLOCKING_COST",
    "BOX_ELEMENT",
    "BUFFER_CAPACITY",
    "BUSY",
    "CAPTURE",
    "CAP_DENIED",
    "CAP_GRANT",
    "CAP_MISSING",
    "CFG_SYNTAX",
    "CFG_UNKNOWN_FACT",
    "CHOR_KOC",
    "CHOR_LOCALITY",
    "CLANG",
    "COHERENCE",
    "CONTROL_FLOW",
    "COPY_CLONE_OVERLAP",
    "CORE_MISMATCH",
    "DEQUE_ELEMENT",
    "DERIVED_AMBIGUOUS",
    "DERIVED_BODY",
    "DERIVED_UNDEFINED",
    "DERIVE_MISSING",
    "DERIVE_PLACEMENT",
    "DERIVE_RUNTIME",
    "DERIVE_UNKNOWN",
    "DIFF_TARGET",
    "DIVERGENCE",
    "DOMAIN",
    "DOUBLE_CONSUME",
    "DUPLICATE",
    "DUPLICATE_ITEM",
    "EDITION",
    "EDITION_UNSUPPORTED",
    "EFFECT_INCLUSION",
    "ENTRY_ABI",
    "ENTRY_MISSING",
    "ESCROW",
    "EXEC",
    "FETCH",
    "FFI_BOUNDARY",
    "FMT_ARITY",
    "FMT_DISPLAY",
    "FMT_FLOAT",
    "FMT_SPEC",
    "FMT_UNSUPPORTED",
    "FORMAT",
    "FREESTANDING_ALLOC",
    "GLOB",
    "HASH_MISMATCH",
    "HEADER",
    "HEADER_MISMATCH",
    "IMMUTABLE_PLACE",
    "IMPORT_ALIAS",
    "IO",
    "IR_INVALID",
    "LATB",
    "LATB_VERSION",
    "LATR",
    "LATTICE_CACHE",
    "LAYOUT_MISMATCH",
    "LEAK",
    "LEX_FLOAT_FORM",
    "LIB_REPLACE",
    "LIR_INVALID",
    "LIR_MISMATCH",
    "LITERAL_MISMATCH",
    "LOCK_RANK",
    "LOCK_STALE",
    "MACRO_BUDGET",
    "MACRO_DEPTH",
    "MACRO_NO_RULE",
    "MAGIC_BOUND",
    "MANIFEST_FIELD",
    "MODULE_EXISTS",
    "MODULE_FILE",
    "MODULE_FILE_NOT_FOUND",
    "MODULE_NOT_FOUND",
    "NATIVE",
    "NEGATIVE_UNSIGNED",
    "NONLINEAR",
    "NONLOCAL",
    "NOT_ASSIGNABLE",
    "NOT_CABI",
    "NOT_CALLABLE",
    "NOT_SEND",
    "NOT_STATE",
    "NO_BUNDLE",
    "NO_GIT",
    "NO_MANIFEST",
    "NO_TESTS",
    "OFFLINE_MISSING",
    "OVERLAP",
    "PACKAGE",
    "PACKAGE_SYMLINK",
    "PAR_ALIAS",
    "PAR_COMPONENT",
    "PAR_DUPLICATE",
    "PAR_EMPTY",
    "PATH_DEPENDENCY",
    "PATH_REPLACE",
    "PCC_UNAVAILABLE",
    "POISONED",
    "PREDICATE",
    "PROPAGATE_CONTEXT",
    "PROPAGATE_ERROR",
    "RAW_ESCAPE",
    "REPLACE_NOT_FOUND",
    "REPLACE_SYSLIB",
    "REPLAY",
    "RETRACTED",
    "SHADOW_BUILTIN",
    "SHAPE",
    "SOURCE_MISSING",
    "SUITE_FAILED",
    "TENSOR_SHAPE",
    "TERMINATOR_CONTEXT",
    "TEST_RESULT",
    "THROUGH_BORROW",
    "TRACE_IO",
    "TRAIT_IMPL_MISSING",
    "TRANSLATION",
    "TYPE",
    "TYPE_MISMATCH",
    "UNEXPANDED",
    "UNICODE_ALIAS",
    "UNKNOWN_ATTRIBUTE",
    "UNKNOWN_IMPORT",
    "UNKNOWN_MACRO",
    "UNKNOWN_NAME",
    "UNKNOWN_TACTIC",
    "UNPROVABLE",
    "UNSIGNED",
    "UNSUPPORTED_OP",
    "USAGE",
    "USELESS_VALUE",
    "VALUE_STMT",
    "VEC_ELEMENT",
    "VENDOR_MISMATCH",
    "VERSION_MAJOR_MISMATCH",
    "VERSION_MISMATCH",
    "VIEW_EXPIRY",
    "VM",
    "WORKTREE_DIRTY",
];

/// Is `sub` part of the published vocabulary?
pub fn is_registered(sub: &str) -> bool {
    ALL.binary_search(&sub).is_ok()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_list_is_sorted_and_unique() {
        for pair in ALL.windows(2) {
            assert!(
                pair[0] < pair[1],
                "{} must sort before {}",
                pair[0],
                pair[1]
            );
        }
        assert!(is_registered("BACKEND"));
        assert!(!is_registered("NOT_A_SUBCODE"));
    }
}
