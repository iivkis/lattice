//! End-to-end PCC: erase a Core program to LIR, pack it, sign it, verify it, run it
//! (SPEC §11.4).

use lattice_ast::core::{
    ArithKind, ArithMode, CertRef, CoreFn, CoreInstr, CoreParam, CoreProgram, CoreRegion, FnKind,
    LitVal, Op, PrimTy, Terminator,
};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::Manifest;
use lattice_ast::surface::Mode;
use lattice_ast::Hash;
use lattice_core::cert_check::{Farkas, LiaTree, ProofCert};
use lattice_core::{Constraint, Fraction, Goal, LinExpr};
use lattice_lir::erase::{erase_program, EraseOptions};
use lattice_lir::lir::{LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy};
use lattice_vm::cert_ser::{encode_bundle, receipt_hash};
use lattice_vm::cert_ser::{CertBundleData, CertReceipt};
use lattice_vm::container::{
    check_lir, core_program_hash, manifest_hash, verify, verify_cert_bundle, Claim, Container,
    Trust, VerifiedBy,
};
use lattice_vm::ed25519::SecretKey;
use lattice_vm::machine::{Machine, RecordingRuntime};
use lattice_vm::value::Value;
use std::collections::BTreeMap;

fn ty() -> LirTy {
    LirTy::int(64, true)
}

fn test_type(src: &str) -> lattice_ast::surface::Type {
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

/// `fn add42(n: u64) -> u64 { n + n }`, as Core (a literal plus an `Arith`).
fn core_add42() -> CoreProgram {
    let instr = |result: Option<u32>, op: Op, operands: Vec<u32>, lits: Vec<LitVal>| CoreInstr {
        result,
        op,
        operands,
        lits,
        cert: None,
        trap: false,
        result_ty: None,
        signature: None,
    };
    CoreProgram {
        functions: vec![CoreFn {
            hash: Hash::zero(),
            name: "add42".into(),
            params: vec![CoreParam {
                name: "n".into(),
                ty: test_type("u64"),
                mode: Mode::Elided,
            }],
            rets: vec![test_type("u64")],
            entry: 0u32,
            regions: vec![CoreRegion {
                id: 0,
                label: "entry".into(),
                params: Vec::new(),
                instrs: vec![
                    // A literal-defined value: `n + n` below doubles the input.
                    instr(
                        Some(1),
                        Op::Ghost {
                            note: "const".into(),
                        },
                        vec![],
                        vec![LitVal::Int(21)],
                    ),
                    instr(
                        Some(2),
                        Op::Arith {
                            kind: ArithKind::Add,
                            ty: PrimTy::U64,
                            mode: ArithMode::Wrap,
                        },
                        vec![0, 0],
                        vec![],
                    ),
                ],
                term: Terminator::Ret(vec![2], Vec::new()),
            }],
            kind: FnKind::Sync,
            eff: vec![],
            cost: vec![],
        }],
    }
}

fn lir_from_core() -> LirProgram {
    let (program, _report) = erase_program(&core_add42(), &EraseOptions::default());
    program
}

fn manifest() -> Manifest {
    let mut m = Manifest::default_for("pcc-demo");
    m.capabilities = vec!["sql".into()];
    m
}

fn claim_for(program: &LirProgram, caps: Vec<String>) -> Claim {
    Claim {
        canonical_hash: "00".into(),
        lir_hash: program.hash().hex,
        manifest_hash: manifest_hash(&manifest()),
        caps,
        has_bundle: false,
    }
}

#[test]
fn an_erased_program_packs_verifies_and_runs() {
    let program = lir_from_core();
    let key = SecretKey([9u8; 32]);
    let mut container = Container::new(claim_for(&program, vec![]), b"add42".to_vec());
    container.sign(&key);

    let parsed = Container::parse(&container.encode()).expect("parse");
    let verified =
        verify(&parsed, Trust::Pubkey(key.public_key()), &manifest(), &[]).expect("verify");
    assert_eq!(verified.by, VerifiedBy::Signature);
    check_lir(&verified, &program).expect("the bundle pins this LIR");

    let mut machine = Machine::new(&program);
    let out = machine
        .run("add42", vec![Value::Int(42)])
        .expect("run the verified program");
    assert_eq!(out.rets, vec![Value::Int(84)]);
}

#[test]
fn a_bundle_that_pins_other_lir_is_rejected() {
    let program = lir_from_core();
    let key = SecretKey([1u8; 32]);
    let mut claim = claim_for(&program, vec![]);
    claim.lir_hash = "ff".repeat(32);
    let mut container = Container::new(claim, b"x".to_vec());
    container.sign(&key);
    let verified = verify(
        &container,
        Trust::Pubkey(key.public_key()),
        &manifest(),
        &[],
    )
    .unwrap();
    let d = check_lir(&verified, &program).expect_err("hash mismatch");
    assert_eq!(d.subcode, Some("LIR_MISMATCH"));
}

#[test]
fn a_bundle_that_asks_for_an_undeclared_capability_is_rejected() {
    let program = lir_from_core();
    let key = SecretKey([2u8; 32]);
    let mut container = Container::new(claim_for(&program, vec!["net".into()]), b"x".to_vec());
    container.sign(&key);
    let d = verify(
        &container,
        Trust::Pubkey(key.public_key()),
        &manifest(),
        &[],
    )
    .expect_err("capability denial");
    assert_eq!(d.code.code(), "E8002");
}

#[test]
fn the_vm_refuses_a_capability_call_it_was_not_granted() {
    let f = LirFn {
        name: "query".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: Vec::new(),
        rets: vec![ty()],
        entry: 0,
        regions: vec![LirRegion {
            id: 0,
            label: "entry".into(),
            params: Vec::new(),
            instrs: vec![LirInstr::Call {
                target: "cap:sql".into(),
                args: Vec::new(),
                rets: vec![LirTy::Unit],
                aggregate: false,
            }],
            results: vec![None],
            term: LirTerm::Ret(vec![], Vec::new()),
        }],
        is_poll: false,
        state_slots: Vec::new(),
        calls: vec!["sql".into()],
    };
    let program = LirProgram {
        functions: vec![f],
        exports: Default::default(),
        layouts: Default::default(),
        aggregates: Default::default(),
    };
    let mut machine = Machine::new(&program);
    let d = machine.run("query", vec![]).expect_err("denied");
    assert_eq!(d.code.code(), "E8002");

    let mut machine = Machine::new(&program).with_caps(vec!["sql".into()]);
    machine.run("query", vec![]).expect("granted caps run");
}

#[test]
fn an_untrusted_bundle_without_a_tcb_never_runs() {
    let program = lir_from_core();
    // Certified shape since D-126: a cert-less bundle is refused in
    // `establish_trust` (NO_BUNDLE) before the TCB closure runs; this test
    // exercises the closure's own refusal.
    let mut claim = claim_for(&program, vec![]);
    claim.has_bundle = true;
    let container = Container::new_certified(claim, b"x".to_vec(), vec![1, 2, 3]);
    let halt = |_: &Claim, _: &[u8]| {
        Err(Diagnostic::new(
            ErrorCode::Bundle,
            lattice_ast::Span::dummy(),
            "no TCB verifier available",
        )
        .with_subcode("PCC_UNAVAILABLE"))
    };
    let d = verify(&container, Trust::Tcb(&halt), &manifest(), &[]).expect_err("no verifier");
    assert_eq!(d.code.code(), "E8001");
    assert_eq!(d.subcode, Some("PCC_UNAVAILABLE"));
}

#[test]
fn primitives_go_through_the_runtime() {
    let f = LirFn {
        name: "spawner".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: Vec::new(),
        rets: vec![ty()],
        entry: 0,
        regions: vec![LirRegion {
            id: 0,
            label: "entry".into(),
            params: Vec::new(),
            instrs: vec![LirInstr::Runtime {
                primitive: "task.spawn".into(),
                args: Vec::new(),
            }],
            results: vec![Some(1)],
            term: LirTerm::Ret(vec![1], Vec::new()),
        }],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    };
    let program = LirProgram {
        functions: vec![f],
        exports: Default::default(),
        layouts: Default::default(),
        aggregates: Default::default(),
    };
    let mut machine = Machine::new(&program).with_runtime(Box::new(RecordingRuntime::default()));
    let out = machine.run("spawner", vec![]).expect("run");
    assert_eq!(out.rets, vec![Value::Int(0)]);
}

/// `add42` with its `n + n` discharged: the erased LIR carries `addNocheck`,
/// a cert claim the bundle must justify (D-96).
fn core_add42_certified() -> CoreProgram {
    let mut core = core_add42();
    let f = &mut core.functions[0];
    f.regions[0].instrs[1].op = Op::Arith {
        kind: ArithKind::Add,
        ty: PrimTy::U64,
        mode: ArithMode::Checked,
    };
    f.regions[0].instrs[1].cert = Some(CertRef::new(0, "FarkasLia", "00"));
    f.hash = lattice_ast::hash::canonical_fn(f);
    core
}

fn receipt_goal() -> Goal {
    let mut g = Goal::new("n + n <= 10");
    g.hypotheses.push(Constraint::le(
        LinExpr {
            coeffs: BTreeMap::from([("n".to_string(), 1)]),
            constant: -5,
        },
        "n <= 5",
    ));
    g.conclusion = Constraint::le(
        LinExpr {
            coeffs: BTreeMap::from([("n".to_string(), 2)]),
            constant: -10,
        },
        "goal",
    );
    g
}

fn receipt_cert(scale: i128) -> ProofCert {
    ProofCert::FarkasLia(LiaTree::Leaf(Farkas {
        weights: vec![Fraction { num: scale, den: 1 }],
        goal_weight: Fraction { num: 0, den: 1 },
    }))
}

fn certified_program() -> (LirProgram, String) {
    let core = core_add42_certified();
    let core_hex = core.functions[0].hash.hex.clone();
    let (program, _report) = erase_program(&core, &EraseOptions::default());
    (program, core_hex)
}

fn certified_data(program: &LirProgram, core_hex: &str, cert: ProofCert) -> CertBundleData {
    let goal = receipt_goal();
    CertBundleData {
        core_functions: vec![core_hex.to_string()],
        providers: vec![],
        erased_from: vec![program.functions[0].core_hash.hex.clone()],
        lemmas: vec![],
        receipts: vec![CertReceipt {
            core_function: program.functions[0].core_hash.hex.clone(),
            obligation: 0,
            kind: "FarkasLia".into(),
            goal: goal.clone(),
            cert_hash: receipt_hash(&goal, &cert).expect("hash"),
            cert,
            lir_function: 0,
            lir_region: 0,
            lir_ordinal: 0,
        }],
    }
}

fn certified_claim(program: &LirProgram, core_hex: &str) -> Claim {
    Claim {
        canonical_hash: core_program_hash(&[core_hex.to_string()], &[]),
        lir_hash: program.hash().hex,
        manifest_hash: manifest_hash(&manifest()),
        caps: vec![],
        has_bundle: true,
    }
}

fn nocheck_claimed(program: &LirProgram) -> bool {
    program
        .functions
        .iter()
        .flat_map(|f| f.regions.iter())
        .flat_map(|r| r.instrs.iter())
        .any(|i| matches!(i, LirInstr::Bin { op, .. } if op == "addNocheck"))
}

#[test]
fn a_certified_bundle_verifies_against_its_program() {
    let (program, core_hex) = certified_program();
    assert!(nocheck_claimed(&program), "erasure recorded the discharge");
    let claim = certified_claim(&program, &core_hex);
    let certs =
        encode_bundle(&certified_data(&program, &core_hex, receipt_cert(2))).expect("encode");
    verify_cert_bundle(&claim, &program, &certs).expect("honest bundle verifies");
}

#[test]
fn a_forged_certificate_is_refused() {
    let (program, core_hex) = certified_program();
    let claim = certified_claim(&program, &core_hex);
    // Same goal, same envelope — but the derivation claims 3*(n-5), which does
    // not prove 2n-10. The binding hash is honest; the proof is not.
    let certs =
        encode_bundle(&certified_data(&program, &core_hex, receipt_cert(3))).expect("encode");
    let d = verify_cert_bundle(&claim, &program, &certs).expect_err("forgery must refuse");
    assert_eq!(d.code.code(), "E8001");
    assert!(d.message.contains("does not re-check"), "{}", d.message);
}

#[test]
fn a_missing_receipt_leaves_the_claim_unjustified() {
    let (program, core_hex) = certified_program();
    let claim = certified_claim(&program, &core_hex);
    let mut data = certified_data(&program, &core_hex, receipt_cert(2));
    data.receipts.clear();
    let certs = encode_bundle(&data).expect("encode");
    let d = verify_cert_bundle(&claim, &program, &certs).expect_err("coverage must refuse");
    assert!(d.message.contains("covers"), "{}", d.message);
}

#[test]
fn a_bundle_naming_another_core_program_is_refused() {
    let (program, core_hex) = certified_program();
    let claim = certified_claim(&program, &core_hex);
    let certs = encode_bundle(&certified_data(&program, &"aa".repeat(32), receipt_cert(2)))
        .expect("encode");
    let d = verify_cert_bundle(&claim, &program, &certs).expect_err("chain must refuse");
    assert_eq!(d.subcode, Some("CORE_MISMATCH"));
}

#[test]
fn a_receipt_with_a_weakened_goal_is_refused() {
    let (program, core_hex) = certified_program();
    let claim = certified_claim(&program, &core_hex);
    let mut data = certified_data(&program, &core_hex, receipt_cert(2));
    // Weaken the stated goal without touching the binding hash.
    data.receipts[0].goal.conclusion.expr.constant -= 1;
    let certs = encode_bundle(&data).expect("encode");
    let d = verify_cert_bundle(&claim, &program, &certs).expect_err("binding must refuse");
    assert!(d.message.contains("does not bind"), "{}", d.message);
}
