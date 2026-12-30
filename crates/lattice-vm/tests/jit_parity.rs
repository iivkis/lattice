//! The two executors of `docs/perf/JIT.md` §7 must agree.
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

use lattice_ast::core::FloatTy;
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

/// `fn down(n: u64, acc: u64) -> u64 { if n == 0 { acc } else { down(n - 1, acc + 1) } }`
///
/// Written so the body has **one** return region: the recursive case computes
/// its two arguments, makes the call and jumps to the same return region the
/// base case jumps to. That is what lets the call stay in machine code (J5): a
/// callee with a second land for its result would have to come back through the
/// interpreter, which knows which region returned.
fn down() -> LirFn {
    LirFn {
        name: "down".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty()), (1, u64ty())],
        rets: vec![u64ty()],
        entry: 0,
        regions: vec![
            region(
                0,
                vec![(0, u64ty()), (1, u64ty())],
                vec![
                    LirInstr::Const(lattice_ast::core::LitVal::Int(0), u64ty()),
                    LirInstr::Bin {
                        op: "cmp:Eq".into(),
                        lhs: 0,
                        rhs: 2,
                        ty: LirTy::Bool,
                    },
                ],
                vec![Some(2), Some(3)],
                LirTerm::Br {
                    cond: 3,
                    then_args: vec![1],
                    then_region: 1,
                    else_args: vec![0, 1],
                    else_region: 2,
                },
            ),
            region(
                1,
                vec![(5, u64ty())],
                Vec::new(),
                Vec::new(),
                LirTerm::Ret(vec![5], Vec::new()),
            ),
            region(
                2,
                vec![(6, u64ty()), (7, u64ty())],
                vec![
                    LirInstr::BinK {
                        op: "subNocheck".into(),
                        lhs: 6,
                        k: lattice_ast::core::LitVal::Int(1),
                        lit_ty: u64ty(),
                        ty: u64ty(),
                    },
                    LirInstr::BinK {
                        op: "addNocheck".into(),
                        lhs: 7,
                        k: lattice_ast::core::LitVal::Int(1),
                        lit_ty: u64ty(),
                        ty: u64ty(),
                    },
                    LirInstr::Call {
                        target: "down".into(),
                        args: vec![(8, u64ty()), (9, u64ty())],
                        rets: vec![u64ty()],
                        aggregate: false,
                    },
                ],
                vec![Some(8), Some(9), Some(10)],
                LirTerm::Jmp {
                    target: 1,
                    args: vec![10],
                },
            ),
        ],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    }
}

/// `fn main(n: u64) -> u64 { down(n, 0) }`: one call, so every frame below it is
/// entered by machine code rather than by this test.
fn main_calls_down() -> LirFn {
    LirFn {
        name: "main".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty())],
        rets: vec![u64ty()],
        entry: 0,
        regions: vec![region(
            0,
            vec![(0, u64ty())],
            vec![
                LirInstr::Const(lattice_ast::core::LitVal::Int(0), u64ty()),
                LirInstr::Call {
                    target: "down".into(),
                    args: vec![(0, u64ty()), (1, u64ty())],
                    rets: vec![u64ty()],
                    aggregate: false,
                },
            ],
            vec![Some(1), Some(2)],
            LirTerm::Ret(vec![2], Vec::new()),
        )],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    }
}

fn call_program() -> LirProgram {
    LirProgram {
        functions: vec![down(), main_calls_down()],
        ..LirProgram::default()
    }
}

/// The depth at which the pool runs out: `MAX_DEPTH` frames, and the call that
/// would take the next one traps instead.
fn call_depth_regions() -> u64 {
    256
}

type CallRun = Result<Vec<Value>, lattice_ast::diag::Diagnostic>;

fn run_call(jit: bool, n: i128) -> CallRun {
    let program = call_program();
    let mut machine = Machine::new(&program);
    if jit {
        machine.enable_jit();
    } else {
        machine.disable_jit();
    }
    machine.run("main", vec![Value::Int(n)]).map(|out| out.rets)
}

fn run(jit: bool) -> Vec<Value> {
    let program = program();
    let mut machine = Machine::new(&program);
    // Machine code is on by default, so the interpreter side has to say so:
    // otherwise this test compares machine code against itself and passes
    // without comparing anything.
    if jit {
        machine.enable_jit();
    } else {
        machine.disable_jit();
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

/// The same loop, with a region the planner cannot compile *inside* it:
/// `while k < 1000 { <a float literal>; k = k + 1; }`.
///
/// The compare and the increment still reach each other, so the planned regions
/// alone look like a cycle — and that cycle was a body once. Every iteration then
/// left through the uncompiled region and came back, and the counter, carried
/// across two boundaries per iteration, stopped advancing: the loop printed the
/// same line for ever. A body that does not hold the whole loop is not entered at
/// all (`fast::plan_function`), so this must answer exactly what the interpreter
/// answers, with no region compiled.
///
/// The refused value used to be a call answering `()`; that is a plan op now, so
/// the region holds a `f64` instead — a value that is not one 64-bit lane
/// (`fast::lane_of`), which the planner will not guess about.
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
                vec![LirInstr::Const(
                    lattice_ast::core::LitVal::Float(2.5),
                    LirTy::float(FloatTy::F64),
                )],
                vec![Some(9)],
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
        functions: vec![f],
        ..LirProgram::default()
    };
    let interpreted = {
        let mut machine = Machine::new(&program);
        machine.disable_jit();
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

/// `fn main() -> u64 { let mut acc = 1u64; let mut i = 0u64; while i < 1000 { acc = acc * 3u64; i = i + 1u64; } acc }`
///
/// `3^41` does not fit in `u64`, so the loop traps inside the compiled body —
/// the one place where "the executors agree" is about a *diagnostic* rather than
/// an answer. A guard that reported "a compiled guard fired without an operation"
/// passed every answer comparison in the tree while telling the user a different
/// thing than the interpreter does, which is exactly the divergence D-70 rules
/// out. The stub now publishes the operands the machine code had, so the trap is
/// rebuilt by the same `fast_int` both executors share.
#[test]
fn a_trap_inside_machine_code_reports_the_interpreters_trap() {
    let f = LirFn {
        name: "main".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty()), (1, u64ty())],
        rets: vec![u64ty()],
        entry: 0,
        regions: vec![
            region(
                0,
                vec![(0, u64ty()), (1, u64ty())],
                vec![LirInstr::BinK {
                    op: "cmp:Lt".into(),
                    lhs: 1,
                    k: lattice_ast::core::LitVal::Int(1000),
                    lit_ty: u64ty(),
                    ty: LirTy::Bool,
                }],
                vec![Some(2)],
                LirTerm::Br {
                    cond: 2,
                    then_args: vec![0, 1],
                    then_region: 1,
                    else_args: vec![0, 1],
                    else_region: 2,
                },
            ),
            region(
                1,
                vec![(3, u64ty()), (4, u64ty())],
                vec![
                    LirInstr::BinK {
                        op: "mulTrap".into(),
                        lhs: 3,
                        k: lattice_ast::core::LitVal::Int(3),
                        lit_ty: u64ty(),
                        ty: u64ty(),
                    },
                    LirInstr::BinK {
                        op: "addNocheck".into(),
                        lhs: 4,
                        k: lattice_ast::core::LitVal::Int(1),
                        lit_ty: u64ty(),
                        ty: u64ty(),
                    },
                ],
                vec![Some(5), Some(6)],
                LirTerm::Jmp {
                    target: 0,
                    args: vec![5, 6],
                },
            ),
            region(
                2,
                vec![(7, u64ty()), (8, u64ty())],
                Vec::new(),
                Vec::new(),
                LirTerm::Ret(vec![7], Vec::new()),
            ),
        ],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    };
    let program = LirProgram {
        functions: vec![f],
        ..LirProgram::default()
    };
    let interpreted = {
        let mut machine = Machine::new(&program);
        machine.disable_jit();
        machine
            .run("main", vec![Value::Int(1), Value::Int(0)])
            .expect_err("the interpreter traps on the overflow")
    };
    let mut machine = Machine::new(&program);
    machine.enable_jit();
    let compiled = machine
        .run("main", vec![Value::Int(1), Value::Int(0)])
        .expect_err("machine code traps on the overflow");
    let stats = machine.jit_stats().expect("jit statistics").clone();
    assert!(
        stats.traps >= 1,
        "the trap must come out of machine code, not the interpreter: {stats:?}"
    );
    assert!(
        stats.steps > 0,
        "no instruction ran in machine code: {stats:?}"
    );
    assert_eq!(
        format!("{compiled:?}"),
        format!("{interpreted:?}"),
        "the two executors report different traps"
    );
}

/// A call from the interpreter into a compiled body (J5, `docs/perf/JIT.md` §6), and
/// the recursion that call starts: both executors answer the same, and the JIT's
/// counters say the *whole* recursion stayed in machine code.
///
/// `entries == 1` is the assertion that matters: `entries` counts the frames this
/// machine handed to generated code, and a recursive call that came back through
/// `run_compiled_function` would have made one entry per level. Steps, by
/// contrast, count what ran — so a body that recursed 100 deep in machine code
/// reports one entry and hundreds of steps.
#[test]
fn a_call_into_a_compiled_body_answers_what_the_interpreter_answers() {
    // Forty levels: enough that the recursion is not a single frame, small
    // enough that the *interpreter* can do it in a test thread's stack
    // (DEVIATIONS D-102 — its frames are Rust frames).
    let interpreted = run_call(false, 40).expect("the interpreter runs it");
    assert_eq!(interpreted, vec![Value::Int(40)]);
    let program = call_program();
    let mut machine = Machine::new(&program);
    machine.enable_jit();
    let compiled = machine
        .run("main", vec![Value::Int(40)])
        .expect("machine code runs it");
    assert_eq!(
        compiled.rets, interpreted,
        "the compiled body and the interpreter disagree"
    );
    let stats = machine.jit_stats().expect("counting").clone();
    assert_eq!(
        stats.entries, 1,
        "the recursion came back through the interpreter: {stats:?}"
    );
    assert!(
        stats.steps > 100,
        "the recursion did not run in machine code: {stats:?}"
    );
    assert_eq!(stats.traps, 0, "machine code trapped: {stats:?}");
    assert_eq!(stats.returns, 1, "one frame, one return: {stats:?}");
}

/// The same recursion past the pool: the call that would take a frame beyond
/// `MAX_DEPTH` traps where the interpreter traps, instead of running off the end
/// of the pool.
///
/// The interpreter's own limit is the same number, but its frames are Rust
/// frames: reaching it in-process would overflow this thread's stack before the
/// limit was checked (DEVIATIONS D-102). So only the compiled side is asserted
/// here — the parity that matters, that the trap is the interpreter's own, is the
/// `Trap::CallDepth` it reports.
/// Smart tier-up (`LAT_JIT` unset, `docs/perf/JIT.md` J4): a loop with a handful
/// of iterations interprets to the same answer and compiles nothing - the
/// compilation would cost more than the loop it could save.
#[test]
fn smart_tier_up_leaves_a_short_loop_interpreted() {
    let program = program();
    let mut machine = Machine::new(&program);
    machine.enable_smart_jit();
    let out = machine
        .run("main", vec![Value::Int(1)])
        .expect("the program runs");
    assert_eq!(out.rets, vec![Value::Int(1023)]);
    let stats = machine.jit_stats().expect("counting").clone();
    assert_eq!(stats.entries, 0, "a short loop was compiled: {stats:?}");
    assert_eq!(stats.compiled, 0, "a short loop was compiled: {stats:?}");
    assert!(stats.tier_deferred > 0, "nothing was deferred: {stats:?}");
}

/// The same loop grown past the threshold: interpretation banks its steps,
/// the chain hands back at a region boundary, and the rest runs compiled -
/// to the interpreter's answer.
#[test]
fn smart_tier_up_compiles_a_long_loop_and_answers_the_same() {
    let f = LirFn {
        name: "main".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty()), (1, u64ty())],
        rets: vec![u64ty()],
        entry: 0,
        regions: vec![
            region(
                0,
                vec![(0, u64ty()), (1, u64ty())],
                vec![LirInstr::BinK {
                    op: "cmp:Lt".into(),
                    lhs: 1,
                    k: lattice_ast::core::LitVal::Int(100_000),
                    lit_ty: u64ty(),
                    ty: LirTy::Bool,
                }],
                vec![Some(2)],
                LirTerm::Br {
                    cond: 2,
                    then_args: vec![0, 1],
                    then_region: 1,
                    else_args: vec![0, 1],
                    else_region: 2,
                },
            ),
            region(
                1,
                vec![(3, u64ty()), (4, u64ty())],
                vec![
                    LirInstr::Bin {
                        op: "addTrap".into(),
                        lhs: 3,
                        rhs: 4,
                        ty: u64ty(),
                    },
                    LirInstr::BinK {
                        op: "addNocheck".into(),
                        lhs: 4,
                        k: lattice_ast::core::LitVal::Int(1),
                        lit_ty: u64ty(),
                        ty: u64ty(),
                    },
                ],
                vec![Some(5), Some(6)],
                LirTerm::Jmp {
                    target: 0,
                    args: vec![5, 6],
                },
            ),
            region(
                2,
                vec![(7, u64ty()), (8, u64ty())],
                Vec::new(),
                Vec::new(),
                LirTerm::Ret(vec![7], Vec::new()),
            ),
        ],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    };
    let program = LirProgram {
        functions: vec![f],
        ..LirProgram::default()
    };
    let interpreted = {
        let mut machine = Machine::new(&program);
        machine.disable_jit();
        machine
            .run("main", vec![Value::Int(0), Value::Int(0)])
            .expect("the interpreter runs it")
            .rets
    };
    let mut machine = Machine::new(&program);
    machine.enable_smart_jit();
    let compiled = machine
        .run("main", vec![Value::Int(0), Value::Int(0)])
        .expect("smart tier-up runs it");
    assert_eq!(compiled.rets, interpreted);
    // 0 + 1 + ... + 99999
    assert_eq!(compiled.rets, vec![Value::Int(4_999_950_000)]);
    let stats = machine.jit_stats().expect("counting").clone();
    assert!(
        stats.tier_compiled >= 1,
        "the long loop never tiered up: {stats:?}"
    );
    assert!(stats.entries > 0, "no step ran compiled: {stats:?}");
    assert_eq!(stats.traps, 0, "machine code trapped: {stats:?}");
}

/// Shallow recursion in smart mode stays interpreted (the bank never clears
/// the threshold, and the depth guard never fires), answering the same.
#[test]
fn smart_tier_up_leaves_shallow_recursion_interpreted() {
    let program = call_program();
    let mut machine = Machine::new(&program);
    machine.enable_smart_jit();
    // Twenty levels: below the depth guard (32) and far below the bank
    // threshold, so nothing compiles.
    let out = machine
        .run("main", vec![Value::Int(20)])
        .expect("the program runs");
    assert_eq!(out.rets, vec![Value::Int(20)]);
    let stats = machine.jit_stats().expect("counting").clone();
    assert_eq!(
        stats.entries, 0,
        "shallow recursion was compiled: {stats:?}"
    );
    assert!(stats.tier_deferred > 0, "nothing was deferred: {stats:?}");
}

/// Deep recursion in smart mode compiles at the depth guard instead of
/// spending hundreds of interpreted frames on the host stack (D-102), and
/// then traps on the frame pool exactly where eager mode does.
#[test]
fn smart_tier_up_compiles_deep_recursion_before_the_host_stack() {
    let program = call_program();
    let mut machine = Machine::new(&program);
    machine.enable_smart_jit();
    let err = machine
        .run("main", vec![Value::Int(300)])
        .expect_err("the depth trap fires");
    let text = format!("{err:?}");
    assert!(
        text.contains("call depth limit exceeded"),
        "the trap is not the interpreter's call-depth trap: {text}"
    );
    let stats = machine.jit_stats().expect("counting").clone();
    assert!(
        stats.tier_compiled >= 1,
        "deep recursion never compiled: {stats:?}"
    );
}

#[test]
fn a_recursion_past_the_pool_traps_instead_of_running_off_it() {
    let limit = call_depth_regions();
    let err = run_call(true, limit as i128 + 44).expect_err("machine code traps on the depth");
    let text = format!("{err:?}");
    assert!(
        text.contains("call depth limit exceeded"),
        "the trap is not the interpreter's call-depth trap: {text}"
    );
}
