//! Core → LIR → LLVM IR (§11.2), with the local structural verifier on the result.

use lattice_ast::core::{
    ArithKind, ArithMode, CoreFn, CoreInstr, CoreParam, CoreProgram, CoreRegion, FloatTy, FnKind,
    LitVal, Op, PrimTy, Terminator,
};
use lattice_ast::surface::Mode;
use lattice_ast::Hash;
use lattice_lir::erase::{erase_program, EraseOptions};
use lattice_llvm::driver::{build, BuildTarget};
use lattice_llvm::emit::{emit_module, EmitOptions};
use lattice_llvm::toolchain::Toolchain;
use lattice_llvm::verify::verify_ir;

fn test_type(src: &str) -> lattice_ast::surface::Type {
    let file = lattice_parser::parse_program(0, &format!("fn f(x: {src}) {{}}"));
    assert!(file.diagnostics.is_empty(), "{src}: {:?}", file.diagnostics);
    match &file.program.items[0].kind {
        lattice_ast::surface::ItemKind::Fn(f) => f.params[0].ty().cloned().expect("param"),
        _ => panic!("not a fn"),
    }
}

fn core_program() -> CoreProgram {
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
            name: "double".into(),
            params: vec![CoreParam {
                name: "n".into(),
                ty: test_type("i64"),
                mode: Mode::Elided,
            }],
            rets: vec![test_type("i64")],
            entry: 0,
            regions: vec![CoreRegion {
                id: 0,
                label: "entry".into(),
                params: Vec::new(),
                instrs: vec![
                    instr(
                        Some(1),
                        Op::Arith {
                            kind: ArithKind::Add,
                            ty: PrimTy::I64,
                            mode: ArithMode::Checked,
                        },
                        vec![0, 0],
                        vec![],
                    ),
                    instr(
                        Some(2),
                        Op::Arith {
                            kind: ArithKind::Mul,
                            ty: PrimTy::I64,
                            mode: ArithMode::Wrap,
                        },
                        vec![1, 1],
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

#[test]
fn an_erased_program_emits_verifiable_ir() {
    let (program, _report) = erase_program(&core_program(), &EraseOptions::default());
    let ir = emit_module(&program, &EmitOptions::default()).expect("emission");
    assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    assert!(ir.contains("define i64 @lat_double"));
    // `Checked` arithmetic is the plain operation: the certificate carries the
    // precondition, not a runtime branch.
    assert!(ir.contains("add i64 %v0, %v0"));
    assert!(!ir.contains("with.overflow"));
    assert!(ir.contains("mul i64"));
}

#[test]
fn emission_is_stable_across_runs() {
    let (a, _) = erase_program(&core_program(), &EraseOptions::default());
    let (b, _) = erase_program(&core_program(), &EraseOptions::default());
    assert_eq!(
        emit_module(&a, &EmitOptions::default()).expect("emission"),
        emit_module(&b, &EmitOptions::default()).expect("emission")
    );
}

#[test]
fn the_driver_refuses_native_targets_without_llvm() {
    let (program, _) = erase_program(&core_program(), &EraseOptions::default());
    let empty = Toolchain {
        clang: None,
        opt: None,
        llc: None,
    };
    let dir = std::env::temp_dir().join("lat_emit_core");
    std::fs::create_dir_all(&dir).expect("temp");
    let d = build(
        &program,
        &EmitOptions::default(),
        BuildTarget::Exe,
        &empty,
        dir.join("double").to_str().expect("path"),
    )
    .expect_err("no clang in this environment");
    assert_eq!(d.code.code(), "E5005");
    let _ = std::fs::remove_file(dir.join("double.ll"));
}

#[test]
fn unsupported_lir_is_an_error_not_a_fallback() {
    use lattice_ast::Hash;
    use lattice_lir::lir::{LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy};

    let make = |op: &str, ty: LirTy, ret: LirTy| LirProgram {
        functions: vec![LirFn {
            name: "bad".into(),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params: vec![],
            rets: vec![ret],
            entry: 0,
            regions: vec![LirRegion {
                id: 0,
                label: "entry".into(),
                params: vec![],
                instrs: vec![LirInstr::Bin {
                    op: op.into(),
                    lhs: 0,
                    rhs: 0,
                    ty: ty.clone(),
                }],
                results: vec![Some(0)],
                term: LirTerm::Ret(vec![0], Vec::new()),
            }],
            is_poll: false,
            state_slots: vec![],
            calls: vec![],
        }],
        exports: Default::default(),
        layouts: Default::default(),
        aggregates: Default::default(),
    };
    for (op, ty, ret) in [
        ("cmp:Nope", LirTy::int(64, true), LirTy::Bool),
        (
            "fExp",
            LirTy::float(FloatTy::F64),
            LirTy::float(FloatTy::F64),
        ),
        ("addBogus", LirTy::int(64, true), LirTy::int(64, true)),
    ] {
        let error =
            emit_module(&make(op, ty, ret), &EmitOptions::default()).expect_err("unsupported LIR");
        assert_eq!(error.code.code(), "E5006", "{op}");
        assert!(error.message.contains("unsupported"), "{op}: {error}");
    }
}
