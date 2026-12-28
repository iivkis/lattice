//! The two executors of `docs/JIT.md` §7 must agree.
//!
//! A compiled body is only enabled when the whole loop is in it — the check
//! `fast::plan_function` makes — but "the plan was accepted" is not evidence that
//! the body computes what the interpreter computes. This test is that evidence:
//! one program, one machine interpreting it and one with machine code on, and the
//! two answers compared. It lives here, in the VM, because the JIT crate's own
//! tests exercise the emitter and not the machine that hands it a frame.
//!
//! The shape is the one every result of the JIT has needed so far: a loop spread
//! over more than one region (a compare region and a body region, so the counter
//! crosses an edge on every iteration) with a call inside it (so the body cannot
//! be a single region and the call's answer has to come back into a lane).

use lattice_ast::Hash;
use lattice_lir::lir::{LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy, LirValue};
use lattice_vm::machine::Machine;
use lattice_vm::value::Value;

fn u64ty() -> LirTy {
    LirTy::int(64, false)
}

fn region(
    id: u32,
    params: Vec<(LirValue, LirTy)>,
    instrs: Vec<LirInstr>,
    results: Vec<Option<LirValue>>,
    term: LirTerm,
) -> LirRegion {
    LirRegion {
        id,
        label: format!("r{id}"),
        params,
        instrs,
        results,
        term,
    }
}

/// `fn add42(n: u64) -> u64 { n + n }`: the call the loop carries.
fn add42() -> LirFn {
    LirFn {
        name: "add42".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty())],
        rets: vec![u64ty()],
        entry: 0,
        regions: vec![region(
            0,
            vec![(0, u64ty())],
            vec![LirInstr::Bin {
                op: "addNocheck".into(),
                lhs: 0,
                rhs: 0,
                ty: u64ty(),
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        )],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    }
}

/// `fn main(n: u64) -> u64 { let mut k = n; while k < 1000 { k = add42(k) + 1; } k }`
///
/// Three regions: the compare, the body (call, add, jump back), and the exit. The
/// counter is a region parameter, so it is copied at every edge — r0 → r1 → r0.
fn main_fn() -> LirFn {
    LirFn {
        name: "main".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty())],
        rets: vec![u64ty()],
        entry: 0,
        regions: vec![
            region(
                0,
                vec![(0, u64ty())],
                vec![LirInstr::BinK {
                    op: "cmp:Lt".into(),
                    lhs: 0,
                    k: lattice_ast::core::LitVal::Int(1000),
                    lit_ty: u64ty(),
                    ty: LirTy::Bool,
                }],
                vec![Some(1)],
                LirTerm::Br {
                    cond: 1,
                    then_args: vec![0],
                    then_region: 1,
                    else_args: vec![0],
                    else_region: 2,
                },
            ),
            region(
                1,
                vec![(2, u64ty())],
                vec![
                    LirInstr::Call {
                        target: "add42".into(),
                        args: vec![(2, u64ty())],
                        rets: vec![u64ty()],
                        aggregate: false,
                    },
                    LirInstr::BinK {
                        op: "addNocheck".into(),
                        lhs: 3,
                        k: lattice_ast::core::LitVal::Int(1),
                        lit_ty: u64ty(),
                        ty: u64ty(),
                    },
                ],
                vec![Some(3), Some(4)],
                LirTerm::Jmp {
                    target: 0,
                    args: vec![4],
                },
            ),
            region(
                2,
                vec![(5, u64ty())],
                Vec::new(),
                Vec::new(),
                LirTerm::Ret(vec![5], Vec::new()),
            ),
        ],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    }
}

fn program() -> LirProgram {
    LirProgram {
        functions: vec![add42(), main_fn()],
        ..LirProgram::default()
    }
}

fn run(jit: bool) -> Vec<Value> {
    let program = program();
    let mut machine = Machine::new(&program);
    if jit {
        machine.enable_jit();
    }
    let out = machine
        .run("main", vec![Value::Int(1)])
        .expect("the program runs");
    if jit {
        let stats = machine.jit_stats().expect("counting").clone();
        assert!(
            stats.entries > 0,
            "no region entered machine code, so nothing was compared: {stats:?}"
        );
        assert_eq!(stats.traps, 0, "machine code trapped: {stats:?}");
        assert_eq!(stats.returns, 0, "the loop left the body: {stats:?}");
    }
    out.rets
}

#[test]
fn a_compiled_loop_answers_what_the_interpreter_answers() {
    // 1 → 2+1 → 6+1 → 14+1 → 30+1 → 62+1 → 126+1 → 254+1 → 510+1 → 1022+1 = 1023,
    // which is not < 1000, so the loop stops there.
    let interpreted = run(false);
    let compiled = run(true);
    assert_eq!(interpreted, vec![Value::Int(1023)]);
    assert_eq!(
        compiled, interpreted,
        "the compiled body and the interpreter disagree"
    );
}

/// `fn sink(n: u64) -> ()`: a call that answers nothing, which is what makes
/// region 1 unplannable — and what used to let a body be entered that could not
/// hold the loop.
fn sink() -> LirFn {
    LirFn {
        name: "sink".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty())],
        rets: Vec::new(),
        entry: 0,
        regions: vec![region(
            0,
            vec![(0, u64ty())],
            Vec::new(),
            Vec::new(),
            LirTerm::Ret(Vec::new(), Vec::new()),
        )],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    }
}

/// The same loop, with a region the planner cannot compile *inside* it:
/// `while k < 1000 { sink(k); k = k + 1; }`.
///
/// The compare and the increment still reach each other, so the planned regions
/// alone look like a cycle — and that cycle was a body once. Every iteration then
/// left through the uncompiled region and came back, and the counter, carried
/// across two boundaries per iteration, stopped advancing: the loop printed the
/// same line for ever. A body that does not hold the whole loop is not entered at
/// all (`fast::plan_function`), so this must answer exactly what the interpreter
/// answers, with no region compiled.
#[test]
fn a_loop_that_leaks_into_an_uncompiled_region_is_not_entered() {
    let f = LirFn {
        name: "main".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty())],
        rets: vec![u64ty()],
        entry: 0,
        regions: vec![
            region(
                0,
                vec![(0, u64ty())],
                vec![LirInstr::BinK {
                    op: "cmp:Lt".into(),
                    lhs: 0,
                    k: lattice_ast::core::LitVal::Int(1000),
                    lit_ty: u64ty(),
                    ty: LirTy::Bool,
                }],
                vec![Some(1)],
                LirTerm::Br {
                    cond: 1,
                    then_args: vec![0],
                    then_region: 1,
                    else_args: vec![0],
                    else_region: 4,
                },
            ),
            region(
                1,
                vec![(2, u64ty())],
                vec![LirInstr::Call {
                    target: "sink".into(),
                    args: vec![(2, u64ty())],
                    rets: Vec::new(),
                    aggregate: false,
                }],
                vec![None],
                LirTerm::Jmp {
                    target: 3,
                    args: vec![2],
                },
            ),
            region(
                3,
                vec![(6, u64ty())],
                vec![LirInstr::BinK {
                    op: "addNocheck".into(),
                    lhs: 6,
                    k: lattice_ast::core::LitVal::Int(1),
                    lit_ty: u64ty(),
                    ty: u64ty(),
                }],
                vec![Some(7)],
                LirTerm::Jmp {
                    target: 0,
                    args: vec![7],
                },
            ),
            region(
                4,
                vec![(8, u64ty())],
                Vec::new(),
                Vec::new(),
                LirTerm::Ret(vec![8], Vec::new()),
            ),
        ],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    };
    let program = LirProgram {
        functions: vec![sink(), f],
        ..LirProgram::default()
    };
    let interpreted = {
        let mut machine = Machine::new(&program);
        machine
            .run("main", vec![Value::Int(1)])
            .expect("interpreter")
            .rets
    };
    let mut machine = Machine::new(&program);
    machine.enable_jit();
    let compiled = machine
        .run("main", vec![Value::Int(1)])
        .expect("with machine code available")
        .rets;
    let stats = machine.jit_stats().expect("counting").clone();
    assert_eq!(stats.entries, 0, "a leaking loop was entered: {stats:?}");
    assert_eq!(compiled, interpreted);
    // One per iteration from 1: the first value not below 1000.
    assert_eq!(compiled, vec![Value::Int(1000)]);
}
