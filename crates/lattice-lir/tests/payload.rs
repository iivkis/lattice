//! The LIR payload (`lattice_lir::payload`): round trip, and one broken invariant
//! per test.
//!
//! The payload is the load-time trust anchor for a bundle whose body arrives
//! precomputed (`docs/BENCH.md` §2.16), so what matters here is not that a program
//! survives the encoder — it is that every way of writing a *wrong* program is
//! refused, one at a time, by name.

use lattice_ast::core::{LitVal, RegionId};
use lattice_ast::diag::ErrorCode;
use lattice_ast::Hash;
use lattice_lir::lir::{BindFn, LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy};
use lattice_lir::payload;

fn u64_ty() -> LirTy {
    LirTy::Int {
        bits: 64,
        signed: false,
    }
}

/// A one-function program: `main() -> u64 { 1u64 }`.
fn program() -> LirProgram {
    let region = LirRegion {
        id: 1,
        label: "y1".into(),
        params: Vec::new(),
        instrs: vec![LirInstr::Const(LitVal::Int(1), u64_ty())],
        results: vec![Some(0)],
        term: LirTerm::Ret(vec![0], Vec::new()),
    };
    let mut function = LirFn {
        name: "main".into(),
        core_hash: Hash {
            hex: "ab".repeat(32),
        },
        hash: Hash { hex: String::new() },
        params: Vec::new(),
        rets: vec![u64_ty()],
        entry: 1 as RegionId,
        regions: vec![region],
        calls: Vec::new(),
    };
    function.compute_hash();
    LirProgram {
        binds: Default::default(),
        functions: vec![function],
        exports: Default::default(),
        layouts: Default::default(),
        aggregates: Default::default(),
    }
}

fn subcode(bytes: &[u8], program: &LirProgram) -> String {
    let error = payload::verify(bytes, program).expect_err("must be refused");
    assert_eq!(error.code, ErrorCode::Bundle, "{}", error.message);
    error.subcode.unwrap_or_default().to_string()
}

#[test]
fn a_program_survives_the_round_trip_byte_for_byte() {
    let program = program();
    let bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    payload::verify(&bytes, &decoded).expect("a program this crate produced validates");
    assert_eq!(
        payload::encode(&decoded).expect("re-encode"),
        bytes,
        "one program, one spelling"
    );
    assert_eq!(decoded.functions.len(), 1);
    let (before, after) = (&program.functions[0], &decoded.functions[0]);
    assert_eq!(before.name, after.name);
    assert_eq!(before.hash, after.hash, "the content address survives");
    assert_eq!(before.canonical(), after.canonical(), "the body survives");
    // Provenance is not transported: a bundle's is the container's claim.
    assert_eq!(after.core_hash, lattice_ast::Hash::zero());
}

#[test]
fn the_bind_table_survives_the_round_trip() {
    let mut program = program();
    program.binds.insert(
        "labs".into(),
        BindFn {
            name: "labs".into(),
            symbol: "labs".into(),
            lib: "c".into(),
            params: vec![LirTy::Int {
                bits: 64,
                signed: true,
            }],
            rets: vec![LirTy::Int {
                bits: 64,
                signed: true,
            }],
        },
    );
    let bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    assert_eq!(decoded.binds, program.binds, "the bind table survives");
    assert_eq!(
        payload::encode(&decoded).expect("re-encode"),
        bytes,
        "one program, one spelling"
    );
}

#[test]
fn the_content_address_is_derived_from_the_body() {
    // Addresses are not transported: the decoder recomputes each function's hash
    // from the bytes it just read. So the round trip must reproduce the addresses
    // the producer had, and any edit to the body must move them — that is what the
    // container's `lir_hash` claim is compared against (`latb.rs`).
    let original = program();
    let bytes = payload::encode(&original).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    assert_eq!(
        decoded.functions[0].hash, original.functions[0].hash,
        "the derived address is the producer's address"
    );

    let mut renamed = program();
    renamed.functions[0].name = "mainx".into();
    renamed.functions[0].compute_hash();
    let other = payload::decode(&payload::encode(&renamed).expect("encode")).expect("decode");
    assert_ne!(
        other.functions[0].hash, original.functions[0].hash,
        "an edited body has a different address"
    );
    assert_ne!(
        other.hash().hex,
        payload::decode(&bytes).expect("decode").hash().hex,
        "and the program it belongs to does too"
    );
}

#[test]
fn a_value_defined_twice_is_refused() {
    let mut program = program();
    program.functions[0].regions[0]
        .instrs
        .push(LirInstr::Const(LitVal::Int(2), u64_ty()));
    // Two instructions, both claiming to define %0.
    program.functions[0].regions[0].results.push(Some(0));
    program.functions[0].compute_hash();
    let bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    assert_eq!(subcode(&bytes, &decoded), "PAYLOAD_FLOW");
}

#[test]
fn a_read_of_a_value_the_region_never_defined_is_refused() {
    let mut program = program();
    program.functions[0].regions[0].term = LirTerm::Ret(vec![7], Vec::new());
    program.functions[0].compute_hash();
    let bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    assert_eq!(subcode(&bytes, &decoded), "PAYLOAD_FLOW");
}

#[test]
fn an_edge_to_a_region_that_is_not_there_is_refused() {
    let mut program = program();
    program.functions[0].regions[0].term = LirTerm::Jmp {
        target: 99,
        args: Vec::new(),
    };
    program.functions[0].compute_hash();
    let bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    assert_eq!(subcode(&bytes, &decoded), "PAYLOAD_FLOW");
}

#[test]
fn a_return_of_the_wrong_arity_is_refused() {
    let mut program = program();
    program.functions[0].rets = Vec::new();
    program.functions[0].compute_hash();
    let bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    assert_eq!(subcode(&bytes, &decoded), "PAYLOAD_FLOW");
}

#[test]
fn an_aggregate_with_no_table_entry_is_refused() {
    let mut program = program();
    let aggregate = LirTy::Struct {
        name: "Point".into(),
        size: 8,
        align: 8,
    };
    // The value is produced by the program and the payload says nothing about what
    // `Point` contains: an executor could not take it apart.
    program.functions[0].regions[0].instrs = vec![LirInstr::Const(LitVal::Int(0), aggregate)];
    program.functions[0].compute_hash();
    let bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    assert_eq!(subcode(&bytes, &decoded), "PAYLOAD_TYPE");
}

#[test]
fn an_aggregate_whose_fields_overrun_its_size_is_refused() {
    let mut program = program();
    let aggregate = LirTy::Struct {
        name: "Point".into(),
        size: 8,
        align: 8,
    };
    program.functions[0].regions[0].instrs = vec![LirInstr::Const(LitVal::Int(0), aggregate)];
    program.aggregates.insert(
        "Point".into(),
        lattice_lir::lir::Agg {
            repr_c: true,
            fields: vec![(0, u64_ty()), (8, u64_ty())],
        },
    );
    program.functions[0].compute_hash();
    let bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    assert_eq!(subcode(&bytes, &decoded), "PAYLOAD_TYPE");
}

#[test]
fn a_payload_with_trailing_bytes_is_refused_as_non_canonical() {
    let program = program();
    let mut bytes = payload::encode(&program).expect("encode");
    let decoded = payload::decode(&bytes).expect("decode");
    // The bytes decode, but a second reading of them exists: exactly what the
    // canonicality check exists to forbid.
    assert_eq!(
        payload::encode(&decoded).expect("re-encode"),
        bytes,
        "the clean payload is canonical"
    );
    bytes.push(0);
    assert!(
        payload::decode(&bytes).is_err(),
        "trailing byte is not a value"
    );
    let error = payload::decode(&bytes).expect_err("refused");
    assert_eq!(error.subcode, Some("PAYLOAD_CANON"));
}

#[test]
fn an_erased_type_cannot_be_encoded() {
    let mut program = program();
    program.functions[0].rets = vec![LirTy::Erased];
    let error = payload::encode(&program).expect_err("an erased type has no representation");
    assert_eq!(error.subcode, Some("PAYLOAD_TYPE"));
}

#[test]
fn a_truncated_body_is_refused_rather_than_read_past_its_end() {
    let program = program();
    let bytes = payload::encode(&program).expect("encode");
    // A body cut anywhere is not a short program: it is not a program.
    for cut in [1usize, 3, 9, bytes.len() / 2, bytes.len() - 1] {
        let error = payload::decode(&bytes[..cut]).expect_err("a prefix is not a program");
        assert_eq!(error.code, ErrorCode::Bundle);
        assert!(
            error.subcode.unwrap_or_default().starts_with("PAYLOAD"),
            "cut at {cut}"
        );
    }
}
