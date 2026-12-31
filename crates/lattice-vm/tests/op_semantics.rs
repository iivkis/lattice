//! The per-operation lemma behind `vm == jit`, one row at a time.
//!
//! Whole-program comparison is evidence about *programs*: run nine benchmarks
//! three ways and you know those nine answers. It is not evidence about an
//! *operation*: a template that adds with a carry the interpreter does not have
//! can survive a corpus and die on one input the corpus never tried. So the
//! obligation is factored (`docs/perf/JIT.md` §7.3):
//!
//! * one lemma per operation — the machine code answers what the interpreter
//!   answers on the operands that matter, traps included;
//! * the step count is the same, so "one compiled step = one interpreter step"
//!   can be *counted* rather than assumed;
//! * what stays sampled is the joins (edges, frames, the arena), and that is what
//!   `scripts/tri-check.sh` covers over whole programs.
//!
//! The list of operations comes from `fast::op_table()`, which is `IntOp::ALL`,
//! which is closed by an exhaustive `match` on the enum: the matrix cannot cover
//! a subset by oversight, and it cannot go stale when an operation is added.
//!
//! The operand lattice below is the whole point of doing this per operation. Every
//! one of the fourteen values is a place where a template can differ from the
//! interpreter while agreeing on small numbers: `2^63` (the sign bit and the shift
//! count), `2^64-1` (the carry and the borrow), `2^63-1` (one below the sign bit),
//! `64`/`63` (the shift width), `0` (the divisor), `1`/`2` (the smallest powers).

use lattice_ast::Hash;
use lattice_lir::lir::{LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy, LirValue};
use lattice_vm::fast::op_table;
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

/// `fn main(a: u64, b: u64) -> u64 { let mut acc = 0; let mut i = 0; while i < 1 { acc = a OP b; i = i + 1u64; } acc }`
///
/// A loop on purpose: the planner only *enters* a region that can loop
/// (`fast::plan_function`), so a straight-line body would be compared in the
/// interpreter and the matrix would be comparing the interpreter with itself.
///
/// Three operations per iteration — the compare, the operation under test and the
/// counter — so the machine code must report exactly three steps per iteration.
fn program(op: &str) -> LirProgram {
    let f = LirFn {
        name: "main".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        // Four: the two operands and the loop's own two values. The entry region
        // takes them as parameters, so the interpreter binds them from the call —
        // a value the plan reads but nothing bound is not a comparison.
        params: vec![(0, u64ty()), (1, u64ty()), (2, u64ty()), (3, u64ty())],
        rets: vec![u64ty()],
        entry: 0,
        regions: vec![
            region(
                0,
                vec![(0, u64ty()), (1, u64ty()), (2, u64ty()), (3, u64ty())],
                vec![LirInstr::BinK {
                    op: "cmp:Lt".into(),
                    lhs: 2,
                    k: lattice_ast::core::LitVal::Int(1),
                    lit_ty: u64ty(),
                    ty: LirTy::Bool,
                }],
                vec![Some(4)],
                LirTerm::Br {
                    cond: 4,
                    then_args: vec![0, 1, 2, 3],
                    then_region: 1,
                    else_args: vec![0, 1, 2, 3],
                    else_region: 2,
                },
            ),
            region(
                1,
                vec![(0, u64ty()), (1, u64ty()), (2, u64ty()), (3, u64ty())],
                vec![
                    LirInstr::Bin {
                        op: op.into(),
                        lhs: 0,
                        rhs: 1,
                        ty: u64ty(),
                    },
                    LirInstr::BinK {
                        op: "addNocheck".into(),
                        lhs: 2,
                        k: lattice_ast::core::LitVal::Int(1),
                        lit_ty: u64ty(),
                        ty: u64ty(),
                    },
                ],
                vec![Some(5), Some(6)],
                LirTerm::Jmp {
                    target: 0,
                    args: vec![0, 1, 6, 5],
                },
            ),
            region(
                2,
                vec![(7, u64ty()), (8, u64ty()), (9, u64ty()), (10, u64ty())],
                Vec::new(),
                Vec::new(),
                LirTerm::Ret(vec![10], Vec::new()),
            ),
        ],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    };
    LirProgram {
        functions: vec![f],
        ..LirProgram::default()
    }
}

/// The operands every row is tried on: the edges of `u64` and of the shift width,
/// where a template that agrees on `1 + 1` can still disagree.
const OPERANDS: [u64; 13] = [
    0,
    1,
    2,
    3,
    7,
    63,
    64,
    127,
    (1 << 63) - 1,
    1 << 63,
    u64::MAX - 1,
    u64::MAX,
    1 << 32,
];

/// What one executor answered, as text: the value the program returned, or the
/// trap it raised. The trap's payload is part of the answer — a guard that reports
/// "unsupported" where the interpreter reports "does not fit in u64" has diverged
/// even though both are errors (`docs/perf/JIT.md` §7.1).
fn answer<T: std::fmt::Debug, E: std::fmt::Debug>(answer: Result<T, E>) -> String {
    match answer {
        Ok(outcome) => format!("ok {outcome:?}"),
        Err(trap) => format!("trap {trap:?}"),
    }
}

/// Operations the emitter has no template for, and which `compile` therefore
/// refuses at plan time.
///
/// This is a declared list, not a comment: the matrix fails when an operation
/// starts being refused (a template was lost) *and* when one stops being refused
/// (a template appeared) — the second failure is the useful one, because it makes
/// somebody move the row and say what changed. Neither direction is ever reported
/// as "the executors agree": a refused region means the comparison did not happen
/// (D-70).
///
/// Empty since 2026-12-31: the last two rows were the shifts, and the emitter now
/// has both (`shl`/`shr` with the interpreter's three cases, D-100). The list stays
/// a constant so that a template lost later fails here instead of quietly turning
/// a comparison into the interpreter against itself.
const REFUSED: [&str; 0] = [];

#[test]
fn every_operation_answers_what_the_interpreter_answers_in_machine_code() {
    let ops = op_table();
    assert!(
        ops.len() >= 13,
        "the operation table shrank: {ops:?} — see `IntOp::ALL`"
    );
    let mut compared = 0usize;
    let mut refused = 0usize;
    for op in ops {
        let program = program(op);
        let mut covered = 0u64;
        for x in OPERANDS {
            for y in OPERANDS {
                let params = |_: ()| {
                    vec![
                        Value::Int(i128::from(x)),
                        Value::Int(i128::from(y)),
                        Value::Int(0),
                        Value::Int(0),
                    ]
                };
                let (interpreted, interpreted_steps) = {
                    let mut machine = Machine::new(&program);
                    machine.disable_jit();
                    let answer = answer(machine.run("main", params(())));
                    (answer, machine.steps())
                };
                let mut machine = Machine::new(&program);
                machine.enable_jit();
                let compiled = answer(machine.run("main", params(())));
                let stats = machine.jit_stats().expect("jit statistics").clone();
                assert_eq!(
                    compiled, interpreted,
                    "`{op}` on {x}, {y}: machine code answered {compiled}, the interpreter {interpreted}"
                );
                // "Agreed" is only a verdict about machine code, not about a
                // region the planner refused: the steps are counted, and a trap
                // the interpreter raised must have been raised in machine code.
                // A refused region is the second executor declining, and the
                // comparison above was the interpreter against itself: counted as
                // such, and only for the operations this file declares.
                if stats.entries == 0 {
                    assert!(
                        REFUSED.contains(&op),
                        "`{op}` was refused by `compile` but is not on the declared list: {stats:?}"
                    );
                    continue;
                }
                // A region of three operations runs at least two of them before
                // the operation under test can trap: `steps == 0` means the region
                // was never entered.
                assert!(
                    stats.steps >= 2,
                    "`{op}` on {x}, {y}: the region was entered and nothing ran: {stats:?}"
                );
                // One compiled step is one interpreter step: the same program, the
                // same instructions, so the two counts must be equal — not
                // proportional, equal. This is what makes the per-operation lemma
                // into a statement about whole runs (an induction over steps),
                // instead of a statement about answers that happen to match.
                assert_eq!(
                    stats.steps, interpreted_steps,
                    "`{op}` on {x}, {y}: machine code charged {} steps, the interpreter {interpreted_steps}",
                    stats.steps
                );
                if interpreted.starts_with("trap") {
                    assert!(
                        stats.traps >= 1,
                        "`{op}` on {x}, {y}: the trap came from the interpreter, not the machine code: {stats:?}"
                    );
                }
                covered += 1;
            }
        }
        if covered == 0 {
            refused += 1;
            eprintln!("op_semantics: `{op}` — no machine code, the plan is refused (declared)");
        } else {
            compared += 1;
        }
        assert_eq!(
            covered + u64::from(covered == 0) * (OPERANDS.len() * OPERANDS.len()) as u64,
            (OPERANDS.len() * OPERANDS.len()) as u64,
            "`{op}`: the operand lattice did not run"
        );
    }
    assert_eq!(
        refused,
        REFUSED.len(),
        "the declared refusals and the observed ones disagree"
    );
    assert_eq!(
        compared,
        op_table().len() - REFUSED.len(),
        "every operation must be either compared in machine code or on the declared list"
    );
    eprintln!(
        "op_semantics: {compared} operations compared over {} operand pairs, {refused} refused by the compiler",
        OPERANDS.len() * OPERANDS.len()
    );
}

/// `fn main(a: u64, b: u64, i: u64, acc: bool) -> bool { while i < 1 { acc = a <pred> b; i = i + 1u64; } acc }`
///
/// The same skeleton with the predicate under test where the arithmetic was, and
/// a `bool` lane as the answer. Comparisons get their own matrix because the
/// prediction's signedness is a separate translation step from the operation's
/// type: D-69 was exactly that — `255u8 > 1u8` answered `false` natively while the
/// interpreter answered `true`, and a matrix over small numbers would have kept
/// answering the same thing.
fn program_cmp(pred: &str) -> LirProgram {
    let f = LirFn {
        name: "main".into(),
        core_hash: Hash::zero(),
        hash: Hash::zero(),
        params: vec![(0, u64ty()), (1, u64ty()), (2, u64ty()), (3, LirTy::Bool)],
        rets: vec![LirTy::Bool],
        entry: 0,
        regions: vec![
            region(
                0,
                vec![(0, u64ty()), (1, u64ty()), (2, u64ty()), (3, LirTy::Bool)],
                vec![LirInstr::BinK {
                    op: "cmp:Lt".into(),
                    lhs: 2,
                    k: lattice_ast::core::LitVal::Int(1),
                    lit_ty: u64ty(),
                    ty: LirTy::Bool,
                }],
                vec![Some(4)],
                LirTerm::Br {
                    cond: 4,
                    then_args: vec![0, 1, 2, 3],
                    then_region: 1,
                    else_args: vec![0, 1, 2, 3],
                    else_region: 2,
                },
            ),
            region(
                1,
                vec![(0, u64ty()), (1, u64ty()), (2, u64ty()), (3, LirTy::Bool)],
                vec![
                    LirInstr::Bin {
                        op: pred.into(),
                        lhs: 0,
                        rhs: 1,
                        ty: LirTy::Bool,
                    },
                    LirInstr::BinK {
                        op: "addNocheck".into(),
                        lhs: 2,
                        k: lattice_ast::core::LitVal::Int(1),
                        lit_ty: u64ty(),
                        ty: u64ty(),
                    },
                ],
                vec![Some(5), Some(6)],
                LirTerm::Jmp {
                    target: 0,
                    args: vec![0, 1, 6, 5],
                },
            ),
            region(
                2,
                vec![(7, u64ty()), (8, u64ty()), (9, u64ty()), (10, LirTy::Bool)],
                Vec::new(),
                Vec::new(),
                LirTerm::Ret(vec![10], Vec::new()),
            ),
        ],
        is_poll: false,
        state_slots: Vec::new(),
        calls: Vec::new(),
    };
    LirProgram {
        functions: vec![f],
        ..LirProgram::default()
    }
}

#[test]
fn every_predicate_answers_what_the_interpreter_answers_in_machine_code() {
    // Six predicates: the unsigned ordering is where D-69 lived, and `Eq`/`Ne`
    // are here because they are the two that cannot be wrong about signedness.
    let preds = ["cmp:Eq", "cmp:Ne", "cmp:Lt", "cmp:Le", "cmp:Gt", "cmp:Ge"];
    for pred in preds {
        let program = program_cmp(pred);
        for x in OPERANDS {
            for y in OPERANDS {
                let params = || {
                    vec![
                        Value::Int(i128::from(x)),
                        Value::Int(i128::from(y)),
                        Value::Int(0),
                        Value::Bool(false),
                    ]
                };
                let (interpreted, interpreted_steps) = {
                    let mut machine = Machine::new(&program);
                    machine.disable_jit();
                    let answer = answer(machine.run("main", params()));
                    (answer, machine.steps())
                };
                let mut machine = Machine::new(&program);
                machine.enable_jit();
                let compiled = answer(machine.run("main", params()));
                let stats = machine.jit_stats().expect("jit statistics").clone();
                assert_eq!(
                    compiled, interpreted,
                    "`{pred}` on {x}, {y}: machine code answered {compiled}, the interpreter {interpreted}"
                );
                assert!(
                    stats.entries >= 1 && stats.steps >= 2,
                    "`{pred}` on {x}, {y}: no instruction ran in machine code: {stats:?}"
                );
                assert_eq!(
                    stats.steps, interpreted_steps,
                    "`{pred}` on {x}, {y}: machine code charged {} steps, the interpreter {interpreted_steps}",
                    stats.steps
                );
            }
        }
    }
}
