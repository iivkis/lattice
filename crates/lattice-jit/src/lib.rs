//! A baseline code generator for `lattice-vm`'s unboxed integer chains.
//!
//! This crate exists because `docs/perf/JIT.md` says the honest form of a JIT in this
//! project is a **separate crate outside the TCB**: `lattice-vm` keeps
//! `#![forbid(unsafe_code)]`, and every `unsafe` byte of executable memory, of
//! patched code and of the raw call into it lives here.
//!
//! What it compiles is not LIR. It is the *plan* the VM already builds and
//! already measures (`crates/lattice-vm/src/fast.rs`): a region whose values are
//! all `u64`, whose ops are resolved to an enum, whose operands are indices into
//! a `[u64; 128]` register file. So the JIT is a translation of something already
//! verified, not a second semantics: the arithmetic below is written once here and
//! checked against the interpreter's `bin_u64` by the VM's differential test.
//!
//! Design, in the shape `docs/perf/JIT.md` §6 asks for:
//!
//! * **One region per code unit**, with its self-loop compiled into a jump back
//!   to the entry label. A loop therefore runs entirely in machine code; leaving
//!   the region returns to Rust, which binds the edge exactly as the interpreter
//!   would.
//! * **No speculation and no deoptimisation**, because LIR is statically typed:
//!   the only guards are the ones the semantics has — overflow, a shift amount
//!   out of range, and the step budget. A guard jumps to an out-of-line stub that
//!   reports *which* operation failed; Rust then produces the trap by calling the
//!   same `fast_int`, so the trap's value and text cannot differ.
//! * **No register allocation.** Values live in the register file the VM owns,
//!   which is what the interpreted chain already does; the win comes from
//!   removing the dispatch, the boxing and the per-op match, not from a spill
//!   policy that would have to be debugged.
//!
//! Not implemented, and refused rather than guessed: shifts, calls, aggregates,
//! floats, and any terminator that leaves the region other than through Rust.

#![deny(unsafe_op_in_unsafe_fn)]
#![warn(missing_docs)]

/// How many value ids a compiled region may address.
pub const MAX_REGS: usize = 1024;

/// What a compiled region's values are: `u64` lanes, the only kind a chain has.
pub type Regs = [u64; MAX_REGS];

/// Exit codes returned by generated code.
pub const EXIT_RETURN: u32 = 0;
/// The region left its own body; [`JitState::target`] names where to.
pub const EXIT_EDGE: u32 = 1;
/// A guard fired; [`JitState::trap`] says which and [`JitState::value`] which op.
pub const EXIT_TRAP: u32 = 2;

/// The trap a guard reports, and the operation that raised it.
pub const TRAP_OVERFLOW: u64 = 1;
/// The step budget ran out.
pub const TRAP_BUDGET: u64 = 2;
/// The divisor was zero: `TRAP_OVERFLOW`'s sibling, rebuilt by the caller.
pub const TRAP_DIV_ZERO: u64 = 4;
/// The destination of an instruction that defines no value: a call whose result
/// is `()`. The region runs it for its effects and stores nothing, so the id is a
/// marker the allocator and the emitter skip rather than a slot.
pub const NO_VALUE: u32 = u32::MAX;
/// A call's callee trapped. The trap itself is the VM's to name: it came from the
/// interpreter, not from a guard this crate emitted.
pub const TRAP_CALL: u64 = 3;
/// The call-depth limit was reached. The VM's `MAX_DEPTH` counts interpreter and
/// machine frames in one number, so this trap is the interpreter's own
/// `Trap::CallDepth`, taken at the same call (`docs/perf/JIT.md` §6, J5).
pub const TRAP_DEPTH: u64 = 6;
/// An inline element read (`Op::VecAt`) failed its bound. The stub publishes the
/// handle and the index, and the VM re-answers through the runtime's own
/// `element_at` — so the trap is the interpreter's, including its length, and a
/// read the guard refused but the runtime accepts cannot slip out as a value.
pub const TRAP_VEC_RANGE: u64 = 5;

/// How many arguments one call may pass through the state. A wider call site is
/// refused when the region is compiled, so a region never runs out of room.
pub const CALL_ARGS: usize = 8;

/// The value of [`JitState::child`] when no machine call is running below this
/// frame.
///
/// It cannot be zero: the first frame a body calls sits at offset zero of the
/// pool, so "zero means nothing" would call a trap two frames down this frame's
/// own — which is what the first version of J5 step 2 did, and an overflowing
/// multiplication inside a call reported the caller's operands.
pub const NO_CHILD: usize = usize::MAX;

/// The machine state generated code reads and writes.
///
/// `#[repr(C)]` because the offsets are compiled into the emitted code as
/// constants: `REGS_OFF`, `STEPS_OFF`, `BUDGET_OFF`, `EXIT_OFF`, `TARGET_OFF`,
/// `TRAP_OFF`, `VALUE_OFF`, `ARENA_OFF`, `ARENA_LAST_OFF`.
#[repr(C)]
#[derive(Clone)]
pub struct JitState {
    /// The register file: one `u64` per value id of the frame.
    pub regs: Regs,
    /// Steps executed, in the VM's own unit (`Machine::steps`).
    pub steps: u64,
    /// The step budget, copied in before the call.
    pub budget: u64,
    /// Set by the code on the way out: `EXIT_*`.
    pub exit: u64,
    /// The region an `EXIT_EDGE` goes to.
    pub target: u64,
    /// Which guard fired, for `EXIT_TRAP`.
    pub trap: u64,
    /// The index of the operation that raised the trap.
    pub value: u64,
    /// The VM's own context, opaque to this crate: it is handed back to `call`
    /// unchanged. This is what lets generated code enter the interpreter for a
    /// region's calls without this crate knowing what an interpreter is.
    pub ctx: *mut (),
    /// `extern "C" fn(ctx: *mut (), token: u32, state: *mut JitState) -> u64`, as
    /// an address so the encoder can `call` through it. Zero means no call can be
    /// made, and no region with a `Call` in it was compiled.
    ///
    /// The arguments do not travel through this structure: the code publishes
    /// them into their slots first, which is where the interpreter's own call
    /// path reads them. One source of truth for the values, not two.
    pub call: usize,
    /// The region that is executing: written on entry to every region of the
    /// body, so an exit reports which region it left. A body may hold several
    /// regions (`Program::compile_chain`), and the exit's meaning — which values
    /// are returned, which edge was taken, which operation trapped — is the plan
    /// of *that* region, not of the one the body was entered through.
    pub from: u64,
    /// The arena's first byte, as the address generated code loads through.
    ///
    /// An element of a `Vec[u64]` is a packed eight-byte lane in the arena
    /// (DEVIATIONS D-98 step 3), so a read is `[arena + data + i * 8]` — one
    /// instruction instead of a call into the runtime, which is what made a
    /// document walk cost half a microsecond per element (`docs/perf/BENCH.md` §2.23).
    /// The VM rewrites this **after every callback**: the arena grows inside a
    /// `push` and its buffer moves when it does, so the address is only valid
    /// until the next call out of machine code.
    pub arena: usize,
    /// The last address a lane may start at: `arena + len - 8`.
    ///
    /// The one check the runtime's `block_at` would otherwise do. An element read
    /// compares its address against it and leaves for the trap stub, so a stale or
    /// foreign handle cannot make machine code read outside the arena.
    pub arena_last: usize,
    /// The first byte of the frame pool (`docs/perf/JIT.md` §6, J5).
    ///
    /// A call between compiled functions does not build an interpreter frame: the
    /// caller takes the next [`FRAME_BYTES`] of pooled memory, copies its own
    /// header into it, writes the arguments into the callee's lanes and `call`s
    /// the callee's code. The callee returns through its own epilogue — `ret`,
    /// into machine code — with the exit code in `rax`.
    ///
    /// The pool, not the machine stack: a frame is [`FRAME_BYTES`] (a whole
    /// `JitState`), the VM's call-depth limit is bounded, and `sub rsp` of eight
    /// kilobytes per call is exactly the stack-clash shape that turns a guard page
    /// into a segmentation fault instead of a trap.
    pub frame_base: usize,
    /// The byte offset of the next free frame in the pool.
    ///
    /// Shared by every frame: a caller bumps its own copy, copies the header into
    /// the child, and the child inherits the bumped value. A return moves it back
    /// to the returning frame's own offset.
    pub frame_cur: usize,
    /// How many bytes the pool holds. A frame is never taken past this: the depth
    /// limit below is reached first, and both are checked in that order.
    pub frame_cap: usize,
    /// Interpreter frames plus machine frames, the counter the VM's
    /// `MAX_DEPTH` trap is built on.
    ///
    /// One number for both executors: a program whose recursion is half interpreted
    /// and half compiled must hit the limit at the same call, or the same program
    /// would trap in one executor and return in the other.
    pub depth: u64,
    /// The VM's own limit, copied in so the emitted check compares against the
    /// interpreter's constant rather than a second copy of it.
    pub depth_limit: u64,
    /// Which function's plan the running body belongs to.
    ///
    /// Region ids are per function, so a trap that reports `from` without naming
    /// the function names a plan that may belong to somebody else. Set on entry to
    /// every frame.
    pub body: u64,
    /// The address of the table `Op::FnCall` calls through.
    ///
    /// The VM owns it: one entry per compiled function, filled as bodies are
    /// compiled. Calling through the table rather than through an address baked
    /// into the code is what lets a function call itself and another function call
    /// back — a recursive callee's address is not known while its own body is
    /// being emitted, and a baked address would go stale when the cache evicts the
    /// body it names.
    pub entries: usize,
    /// The byte offset of the innermost frame a trap came out of, or [`NO_CHILD`].
    ///
    /// A trap unwinds every machine frame above it, so by the time the VM sees
    /// `EXIT_TRAP` the published operands are in the most deeply nested frame's
    /// lanes, not in this one. That frame is named here, and the VM — which owns
    /// the pool — reads it as an index.
    pub child: usize,
}

impl Default for JitState {
    fn default() -> JitState {
        JitState {
            regs: [0; MAX_REGS],
            steps: 0,
            budget: u64::MAX,
            exit: 0,
            target: 0,
            trap: 0,
            value: 0,
            ctx: std::ptr::null_mut(),
            call: 0,
            from: 0,
            arena: 0,
            arena_last: 0,
            frame_base: 0,
            frame_cur: 0,
            frame_cap: 0,
            depth: 0,
            depth_limit: 0,
            body: 0,
            entries: 0,
            child: NO_CHILD,
        }
    }
}

const REGS_OFF: i32 = 0;
const STEPS_OFF: i32 = (MAX_REGS * 8) as i32;
const BUDGET_OFF: i32 = STEPS_OFF + 8;
const EXIT_OFF: i32 = BUDGET_OFF + 8;
const TARGET_OFF: i32 = EXIT_OFF + 8;
const TRAP_OFF: i32 = TARGET_OFF + 8;
const VALUE_OFF: i32 = TRAP_OFF + 8;
const CTX_OFF: i32 = VALUE_OFF + 8;
const CALL_OFF: i32 = CTX_OFF + 8;
const FROM_OFF: i32 = CALL_OFF + 8;
const ARENA_OFF: i32 = FROM_OFF + 8;
const ARENA_LAST_OFF: i32 = ARENA_OFF + 8;
const FRAME_BASE_OFF: i32 = ARENA_LAST_OFF + 8;
const FRAME_CUR_OFF: i32 = FRAME_BASE_OFF + 8;
const FRAME_CAP_OFF: i32 = FRAME_CUR_OFF + 8;
const DEPTH_OFF: i32 = FRAME_CAP_OFF + 8;
const DEPTH_LIMIT_OFF: i32 = DEPTH_OFF + 8;
const BODY_OFF: i32 = DEPTH_LIMIT_OFF + 8;
const ENTRIES_OFF: i32 = BODY_OFF + 8;
const CHILD_OFF: i32 = ENTRIES_OFF + 8;

/// How many bytes one pooled frame occupies: a whole [`JitState`], so that a
/// child frame needs no second layout and no emitted code that knows about two.
pub const FRAME_BYTES: usize = std::mem::size_of::<JitState>();

/// The part of the state a child inherits: everything from the step counter on.
/// The lane array in front of it is the child's own and is never copied — its
/// arguments are written into their lanes and its other lanes are written before
/// they are read, because a plan is straight-line SSA.
const HEADER_OFF: i32 = STEPS_OFF;
const HEADER_WORDS: usize = (FRAME_BYTES - HEADER_OFF as usize) / 8;

/// Where a vector object keeps its length and its capacity: `{len, cap, data,
/// elem_size, kind}`, five words, the layout `lattice-vm`'s `vecbuf` owns
/// (`LEN_OFFSET`, `CAP_OFFSET`, `DATA_OFFSET`). The length is at offset zero,
/// which is why `VecLen` loads `[handle]` directly and `VecPush` bumps `[obj]`.
const VEC_CAP_OFF: i32 = 8;
const VEC_DATA_OFF: i32 = 16;

/// A `u64` operation, the code generator's half of the VM's `IntOp`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinKind {
    /// `x + y`, trapping on overflow past `u64::MAX`.
    AddTrap,
    /// `x + y`, wrapping.
    AddWrap,
    /// `x - y`, trapping on borrow.
    SubTrap,
    /// `x - y`, wrapping.
    SubWrap,
    /// `x * y`, trapping when the product does not fit.
    MulTrap,
    /// `x * y`, wrapping.
    MulWrap,
    /// `x / y` on unsigned lanes. A zero divisor is the interpreter's
    /// `DivisionByZero`, not a machine fault: `div` raises `#DE`, so the guard
    /// fires first and the trap is rebuilt on the Rust side.
    Div,
    /// `x % y` on unsigned lanes, same guard.
    Mod,
    /// `x & y`.
    And,
    /// `x | y`.
    Or,
    /// `x ^ y`.
    Xor,
    /// `x << y` on a 64-bit lane.
    ///
    /// Three answers, the interpreter's (`bin_u64`): a count below 64 shifts, a
    /// count from 64 to 127 is `0` — every bit is shifted past the lane, and the
    /// interpreter computes it in `i128` and masks — and 128 or more is its
    /// `Unsupported("shift out of range")`. The machine would instead mask the
    /// count to six bits (so `x << 64` would answer `x`), which is why the two
    /// upper cases are emitted rather than left to the instruction (D-100).
    Shl,
    /// `x >> y` on an unsigned 64-bit lane: logical, and the same three cases.
    Shr,
}

/// A comparison, producing `0` or `1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CmpPred {
    /// `==`
    Eq,
    /// `!=`
    Ne,
    /// `<` (unsigned: the values are `u64`)
    Lt,
    /// `<=`
    Le,
    /// `>`
    Gt,
    /// `>=`
    Ge,
}

/// One operation of a region body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// `regs[dst] = v`
    Const {
        /// Destination value id.
        dst: u32,
        /// The literal.
        v: u64,
    },
    /// `regs[dst] = regs[src]`
    Copy {
        /// Destination value id.
        dst: u32,
        /// Source value id.
        src: u32,
    },
    /// `regs[dst] = regs[a] op regs[b]`
    Bin {
        /// Destination value id.
        dst: u32,
        /// Left operand.
        a: u32,
        /// Right operand.
        b: u32,
        /// The operation.
        kind: BinKind,
    },
    /// `regs[dst] = regs[a] op k`
    BinK {
        /// Destination value id.
        dst: u32,
        /// Left operand.
        a: u32,
        /// The literal.
        k: u64,
        /// The operation.
        kind: BinKind,
    },
    /// `regs[dst] = cmp(regs[a], k)` — the right operand is a literal, which is
    /// what a tag comparison (`t == 2`) lowers to.
    CmpK {
        /// Destination value id.
        dst: u32,
        /// Left operand.
        a: u32,
        /// The literal.
        k: u64,
        /// The comparison.
        pred: CmpPred,
    },
    /// `regs[dst] = cmp(regs[a], regs[b])`
    Cmp {
        /// Destination value id.
        dst: u32,
        /// Left operand.
        a: u32,
        /// Right operand.
        b: u32,
        /// The comparison.
        pred: CmpPred,
    },
    /// `regs[dst] = len(regs[vec])`: the element count of a packed-lane vector,
    /// read from the first word of its object without a call.
    VecLen {
        /// Destination value id.
        dst: u32,
        /// The vector handle, an arena offset.
        vec: u32,
    },
    /// `regs[dst] = arena[data + regs[index] * 8]`: one element of a packed-lane
    /// vector, loaded where it lives. The guard is `regs[index] < len(regs[vec])`
    /// and, for safety, `address <= arena_last`; either failure leaves for the
    /// trap stub, and the VM re-answers through the runtime so the trap is the
    /// interpreter's (`TRAP_VEC_RANGE`).
    VecAt {
        /// Destination value id.
        dst: u32,
        /// The vector handle, an arena offset.
        vec: u32,
        /// The element index.
        index: u32,
    },
    /// `push(regs[vec], regs[value])`: append one packed lane where it lives.
    ///
    /// The common path writes the lane and bumps the length inline; the region
    /// leaves for a call only when the block is full (a growth allocates and
    /// copies, `vecbuf::execute`) or when the address is not inside the arena (a
    /// handle that is not a live vector, where the runtime has to answer). Both
    /// exits go to the same out-of-line call block, which hands the op's `site`
    /// to the VM exactly as a [`Op::Call`] would.
    VecPush {
        /// The vector handle, an arena offset.
        vec: u32,
        /// The lane to append.
        value: u32,
        /// The VM's handle for this call site, for the slow path.
        site: u32,
    },
    /// `vec[index] = value`: store one packed lane where it lives.
    ///
    /// The common path is a store: `regs[index] < len(regs[vec])` and the lane
    /// address inside the arena, then `[data + index * 8] = value`. Everything
    /// else leaves for the runtime through the same out-of-line call block a
    /// [`Op::VecPush`] uses — an index past the length (the interpreter's
    /// `OutOfBounds`, built by `vecbuf::element_at`'s own bound) and a handle that
    /// is not a live vector. The write is not a rebuild of the vector: the handle
    /// it stores through is the one the region already holds, so nothing here
    /// needs a destination.
    VecSet {
        /// The vector handle, an arena offset.
        vec: u32,
        /// The element index.
        index: u32,
        /// The lane to store.
        value: u32,
        /// The VM's handle for this call site, for the slow path.
        site: u32,
    },
    /// A call to a function this crate has *also* compiled: the second frame ABI
    /// (`docs/perf/JIT.md` §6, J5).
    ///
    /// Nothing here goes back to Rust. The caller takes the next frame from the
    /// pool, copies its header into it, writes the arguments into the callee's
    /// lanes and `call`s `entry`; the callee runs and returns through its own
    /// epilogue with its exit code in `rax`. The registers the callee may clobber
    /// are the ones [`Op::Call`] already saves, and the values it writes in its
    /// own lanes are its own: the frames are separate `JitState`s, so a value id
    /// means the same thing in both by never being shared.
    ///
    /// A trap inside the callee unwinds: every frame above it copies the innermost
    /// frame's exit, trap, operation and published operands into its own state and
    /// leaves, so the VM reads the trap from one place — the frame `child` names.
    FnCall {
        /// Destination value id: the callee's single `u64` result.
        dst: u32,
        /// The callee's index in the entry table [`JitState::entries`] names: the
        /// VM fills the table when it compiles bodies, so a recursive callee can
        /// call itself and a recompiled callee only changes a table row.
        callee: u32,
        /// How many of `args` are real.
        argc: u8,
        /// Argument value ids, in the caller's frame.
        args: [u32; CALL_ARGS],
        /// The callee's parameter value ids, in the same order: the lanes the
        /// arguments are written into.
        params: [u32; CALL_ARGS],
        /// The callee's value id for its result.
        ret: u32,
        /// The callee's function index, for a trap's diagnostics: region ids are
        /// per function, so `from` alone does not name a plan.
        body: u32,
    },
    /// A call to another function, whose body the VM executes. `token` is opaque
    /// to this crate: the VM resolves it when it compiles the region and gets it
    /// back unchanged in the callback.
    Call {
        /// Destination value id: the call's single `u64` result.
        dst: u32,
        /// The VM's handle for the callee.
        token: u32,
        /// How many of `args` are real.
        argc: u8,
        /// Argument value ids. A fixed array rather than a `Vec` so that `Op`
        /// stays `Copy`; call sites wider than `CALL_ARGS` are refused.
        args: [u32; CALL_ARGS],
    },
}

/// How a region body ends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Term {
    /// Return to the caller.
    Ret,
    /// Leave for `target`; if it is the region itself, loop.
    Jmp {
        /// Where the edge goes.
        target: u32,
        /// Values the edge passes, one per target parameter.
        args: Vec<u32>,
    },
    /// Two-way branch on `regs[cond] != 0`.
    Br {
        /// The condition value id.
        cond: u32,
        /// Taken arm.
        then_region: u32,
        /// Values the taken arm passes.
        then_args: Vec<u32>,
        /// Fall-through arm.
        else_region: u32,
        /// Values the fall-through arm passes.
        else_args: Vec<u32>,
    },
}

/// A region ready to be compiled.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Region {
    /// The region's own id, so a self-edge becomes a loop instead of an exit.
    pub id: u32,
    /// The region's parameters, in the order an edge fills them. A self-edge
    /// copies its arguments into these before jumping back — without that, a
    /// machine-code loop keeps recomputing from the values it entered with, which
    /// is how the loop counter stopped advancing.
    pub params: Vec<u32>,
    /// Body, in order.
    pub ops: Vec<Op>,
    /// Terminator.
    pub term: Term,
}

/// A compiled region: executable bytes plus the label of its entry.
pub struct Program {
    code: Executable,
    /// `true` when the terminator always leaves or returns (no internal branch),
    /// which the caller does not care about but the tests assert.
    exits: bool,
    /// Value ids whose slot holds a raw lane because an edge *inside* the body
    /// stored it there: the target region's parameters. A slot normally holds a
    /// `Value`, which is what the interpreter reads; these slots hold the 64-bit
    /// lane, and the caller has to turn them back into values on the way out
    /// (they are parameters of a region, so their kind is known).
    written_params: Vec<u32>,
}

/// Where one value of a region lives.
///
/// `Slot` is the state's register file — where the interpreter keeps every value
/// and where anything that leaves the region has to end up. `Reg` is a machine
/// register, which is what J2 is for: a value that is defined and consumed inside
/// the region never has to touch memory at all, and a loop-carried value stays in
/// its register across the loop edge.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Loc {
    Reg(u8),
    Slot,
}

/// Where a value starts and ends, in `[usize; MAX_REGS]` form: the index of the
/// last instruction that reads it, and whether anything reads it at all.
///
/// A region body is a straight line of SSA definitions with no branches, so a live
/// range is just `[def, last use]`. That is what makes linear scan sufficient
/// here: no interference graph, and the only spill decision is "no register was
/// free, so keep it in its slot".
fn live_ranges(region: &Region, keep_defined: bool) -> (Vec<usize>, Vec<bool>) {
    let mut last = vec![0usize; MAX_REGS];
    let mut used = vec![false; MAX_REGS];
    for (i, op) in region.ops.iter().enumerate() {
        for id in reads(op) {
            last[id as usize] = i;
            used[id as usize] = true;
        }
    }
    let end = region.ops.len();
    for id in term_reads(&region.term) {
        last[id as usize] = end;
        used[id as usize] = true;
    }
    // Inside a body of several regions a value this one defines may be read by a
    // later region *by id*, without being passed as an edge argument (the planner
    // knows every id of the function, not only the ones an edge carries). Such a
    // value has to survive to the terminator, where the hand-off publishes it into
    // its slot: left to the region's own liveness it would die, its register would
    // be handed to another value, and the later region would read whatever was in
    // the slot — which is how the document walk stopped advancing its counter.
    if keep_defined {
        for op in &region.ops {
            let dst = defined(op);
            if dst == NO_VALUE {
                continue;
            }
            last[dst as usize] = end;
            used[dst as usize] = true;
        }
    }
    (last, used)
}

/// The values an instruction reads.
fn reads(op: &Op) -> Vec<u32> {
    match *op {
        Op::Const { .. } => Vec::new(),
        Op::Copy { src, .. } => vec![src],
        Op::Bin { a, b, .. } => vec![a, b],
        Op::BinK { a, .. } => vec![a],
        Op::CmpK { a, .. } => vec![a],
        Op::Cmp { a, b, .. } => vec![a, b],
        Op::VecLen { vec, .. } => vec![vec],
        Op::VecAt { vec, index, .. } => vec![vec, index],
        Op::VecPush { vec, value, .. } => vec![vec, value],
        Op::VecSet {
            vec, index, value, ..
        } => vec![vec, index, value],
        Op::Call { args, argc, .. } | Op::FnCall { args, argc, .. } => {
            args[..argc as usize].to_vec()
        }
    }
}

/// The value an instruction defines.
fn defined(op: &Op) -> u32 {
    match *op {
        Op::Const { dst, .. }
        | Op::Copy { dst, .. }
        | Op::Bin { dst, .. }
        | Op::BinK { dst, .. } => dst,
        // `VecPush` and `VecSet` define nothing: they answer `()`, and the region
        // runs them for their effect.
        Op::VecPush { .. } | Op::VecSet { .. } => NO_VALUE,
        Op::CmpK { dst, .. }
        | Op::Cmp { dst, .. }
        | Op::VecLen { dst, .. }
        | Op::VecAt { dst, .. }
        | Op::Call { dst, .. }
        | Op::FnCall { dst, .. } => dst,
    }
}

/// Whether the instruction has a guard, i.e. a path that jumps to a trap stub.
/// A guarded instruction may not write its result over an operand: the stub reads
/// the operands back from their slots, and `machine.rs` reproduces the interpreter's
/// trap from them.
fn guarded(op: &Op) -> bool {
    matches!(
        *op,
        Op::Bin {
            kind: BinKind::AddTrap | BinKind::SubTrap | BinKind::MulTrap,
            ..
        } | Op::BinK {
            kind: BinKind::AddTrap | BinKind::SubTrap | BinKind::MulTrap,
            ..
        } | Op::VecAt { .. }
    )
}

/// The values the terminator reads, including the ones only Rust reads (edge
/// arguments, returned values), because those have to be in their slots.
fn term_reads(term: &Term) -> Vec<u32> {
    match term {
        Term::Ret => Vec::new(),
        Term::Jmp { args, .. } => args.clone(),
        Term::Br {
            cond,
            then_args,
            else_args,
            ..
        } => {
            let mut ids = vec![*cond];
            ids.extend(then_args.iter().copied());
            ids.extend(else_args.iter().copied());
            ids
        }
    }
}

/// The result of allocation: where each value lives, and which values a trap stub
/// has to publish before it reports.
struct Alloc {
    homes: Vec<Loc>,
    spilled: Vec<(u32, u8)>,
    /// `(register, first op, last op)` for every value a register holds: the
    /// interval during which that register carries a value. A register may hold
    /// several values in turn, so a call saves it when **any** interval covers
    /// that operation — which is the precise answer, and the one that stops a
    /// value living across a callback from being clobbered by it.
    spans: Vec<(u8, usize, usize)>,
}

impl Alloc {
    /// The caller-saved registers that hold a value at operation `at`.
    ///
    /// A callback is `extern "C"` and may clobber them, so they are pushed around
    /// the call. `spilled` is the set live at the *terminator*, which is what a
    /// return publishes; a call needs the set live at *itself*, and the two differ
    /// whenever a value dies between the call and the end of the region.
    fn saved_at(&self, at: usize) -> Vec<u8> {
        let mut saved: Vec<u8> = POOL
            .iter()
            .copied()
            .filter(|r| is_caller_saved(*r))
            .filter(|r| {
                self.spans
                    .iter()
                    .any(|(reg, from, to)| reg == r && *from <= at && at <= *to)
            })
            .collect();
        saved.sort_unstable();
        saved
    }
}

/// The second operand of an arithmetic instruction: another value, or a literal.
#[derive(Clone, Copy)]
enum Second {
    Value(u32, Loc),
    Const(u64),
}

/// Assign every value a home: a register when one is free for its whole live
/// range, its slot otherwise.
///
/// Returns the homes and the (value, register) pairs — the latter is what a trap
/// stub spills, so that the Rust side sees exactly what the machine code had.
///
/// Region parameters are pinned: they are the loop's carried state, the edge
/// writes them, and a register freed after its last use inside one pass would be
/// the wrong home for the next pass.
fn allocate(region: &Region, keep_defined: bool) -> Alloc {
    let (last, used) = live_ranges(region, keep_defined);
    let mut loc = vec![Loc::Slot; MAX_REGS];
    let mut free: Vec<u8> = POOL.to_vec();
    let mut live: Vec<(u32, u8)> = Vec::new();

    for &p in &region.params {
        if used[p as usize] {
            if let Some(reg) = free.pop() {
                loc[p as usize] = Loc::Reg(reg);
                live.push((p, reg));
            }
        }
    }
    for i in 0..region.ops.len() {
        // Release what died before this instruction; a parameter never dies.
        let mut k = 0;
        while k < live.len() {
            let (id, reg) = live[k];
            let is_param = region.params.contains(&id);
            if !is_param && (last[id as usize]) < i {
                free.push(reg);
                live.swap_remove(k);
            } else {
                k += 1;
            }
        }
        let op = &region.ops[i];
        let dst = defined(op);
        if dst == NO_VALUE {
            // A call whose answer is `()`: it has no home to give, and it has no
            // register to hand over either.
            continue;
        }
        // A dying operand's register can become the destination (that is what
        // turns `dst = a op b` into one instruction on `a`), but only when the
        // instruction has no guard to reproduce from the slots.
        if !guarded(op) {
            // A parameter never hands its register over: it is the loop's carried
            // state, the edge writes into it, and its slot is what the caller
            // reads back. `region.params.contains` is the same test the release
            // step above uses.
            let dead_operand = live.iter().position(|(id, _)| {
                last[*id as usize] == i && reads(op).contains(id) && !region.params.contains(id)
            });
            if let Some(pos) = dead_operand {
                let (_, reg) = live[pos];
                live[pos].0 = dst;
                loc[dst as usize] = Loc::Reg(reg);
                continue;
            }
        }
        if let Some(reg) = free.pop() {
            loc[dst as usize] = Loc::Reg(reg);
            live.push((dst, reg));
        }
    }
    // The interval each register carries a value over: a call saves a register
    // when one of these covers it (`Alloc::saved_at`).
    let mut def_of = vec![0usize; MAX_REGS];
    for (i, op) in region.ops.iter().enumerate() {
        let dst = defined(op);
        if dst != NO_VALUE {
            def_of[dst as usize] = i;
        }
    }
    let mut spans: Vec<(u8, usize, usize)> = Vec::new();
    for (id, home) in loc.iter().enumerate() {
        if let Loc::Reg(reg) = *home {
            let from = def_of[id];
            let to = last[id].max(from);
            spans.push((reg, from, to));
        }
    }
    Alloc {
        homes: loc,
        spilled: live,
        spans,
    }
}

// ---------------------------------------------------------------------------
// Cache (J4)
// ---------------------------------------------------------------------------

/// A stable fingerprint of a region: everything `compile` reads, hashed.
///
/// Two regions with the same fingerprint compile to the same bytes, which is what
/// makes a process-wide cache sound. The hash is FNV-1a over the fields in a fixed
/// order; it is a cache key, not a security boundary — a collision costs a
/// recompile that returns the wrong code, so the fingerprint also carries the
/// complete contents of every field rather than a summary of them (there is no
/// "signature" that could agree while the region differs).
pub fn fingerprint(region: &Region) -> u64 {
    fn byte(h: &mut u64, b: u8) {
        *h ^= u64::from(b);
        *h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    /// The opcode, its kind and its predicate all change the emitted bytes, so
    /// all three are in the fingerprint: the tags below are disjoint per form, and
    /// the arithmetic kind and comparison predicate are added into the tag.
    fn op_tag(op: &Op) -> u64 {
        match op {
            Op::Const { .. } => 0x10,
            Op::Copy { .. } => 0x20,
            Op::Bin { kind, .. } => 0x30 + (*kind as u64),
            Op::BinK { kind, .. } => 0x40 + (*kind as u64),
            Op::CmpK { pred, .. } => 0x58 + (*pred as u64),
            Op::Cmp { pred, .. } => 0x50 + (*pred as u64),
            Op::VecLen { .. } => 0x90,
            Op::VecAt { .. } => 0x98,
            Op::VecPush { .. } => 0xa0,
            Op::VecSet { .. } => 0xa8,
            Op::Call { token, .. } => 0x60 + u64::from(*token),
            // A machine call's bytes depend on the callee's address, its lane
            // numbers and its body index — all of them in the fingerprint, so a
            // recompiled callee at a new address is a different caller.
            Op::FnCall { callee, .. } => 0xb0 + u64::from(*callee),
        }
    }
    fn term_tag(term: &Term) -> u64 {
        match term {
            Term::Ret => 0x60,
            Term::Jmp { .. } => 0x70,
            Term::Br { .. } => 0x80,
        }
    }
    fn word(h: &mut u64, w: u64) {
        for b in w.to_le_bytes() {
            byte(h, b);
        }
    }
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    word(&mut h, u64::from(region.id));
    word(&mut h, region.params.len() as u64);
    for p in &region.params {
        word(&mut h, u64::from(*p));
    }
    word(&mut h, region.ops.len() as u64);
    for op in &region.ops {
        word(&mut h, op_tag(op));
        match *op {
            Op::Const { dst, v } => {
                word(&mut h, u64::from(dst));
                word(&mut h, v);
            }
            Op::Copy { dst, src } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(src));
            }
            Op::Bin { dst, a, b, .. } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(a));
                word(&mut h, u64::from(b));
            }
            Op::BinK { dst, a, k, .. } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(a));
                word(&mut h, k);
            }
            Op::CmpK { dst, a, k, .. } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(a));
                word(&mut h, k);
            }
            Op::Cmp { dst, a, b, .. } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(a));
                word(&mut h, u64::from(b));
            }
            Op::VecLen { dst, vec } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(vec));
            }
            Op::VecAt { dst, vec, index } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(vec));
                word(&mut h, u64::from(index));
            }
            Op::VecPush { vec, value, site } => {
                word(&mut h, u64::from(vec));
                word(&mut h, u64::from(value));
                word(&mut h, u64::from(site));
            }
            Op::VecSet {
                vec,
                index,
                value,
                site,
            } => {
                word(&mut h, u64::from(vec));
                word(&mut h, u64::from(index));
                word(&mut h, u64::from(value));
                word(&mut h, u64::from(site));
            }
            Op::FnCall {
                dst,
                callee,
                argc,
                args,
                params,
                ret,
                body,
            } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(callee));
                word(&mut h, u64::from(argc));
                word(&mut h, u64::from(ret));
                word(&mut h, u64::from(body));
                for a in &args[..argc as usize] {
                    word(&mut h, u64::from(*a));
                }
                for p in &params[..argc as usize] {
                    word(&mut h, u64::from(*p));
                }
            }
            Op::Call {
                dst,
                token,
                argc,
                args,
            } => {
                word(&mut h, u64::from(dst));
                word(&mut h, u64::from(token));
                word(&mut h, u64::from(argc));
                for a in &args[..argc as usize] {
                    word(&mut h, u64::from(*a));
                }
            }
        }
    }
    word(&mut h, term_tag(&region.term));
    match &region.term {
        Term::Ret => {}
        Term::Jmp { target, args } => {
            word(&mut h, u64::from(*target));
            for a in args {
                word(&mut h, u64::from(*a));
            }
        }
        Term::Br {
            cond,
            then_region,
            then_args,
            else_region,
            else_args,
        } => {
            word(&mut h, u64::from(*cond));
            word(&mut h, u64::from(*then_region));
            for a in then_args {
                word(&mut h, u64::from(*a));
            }
            word(&mut h, u64::from(*else_region));
            for a in else_args {
                word(&mut h, u64::from(*a));
            }
        }
    }
    h
}

/// The fingerprint of a chain: the fingerprint of each region, mixed in order.
/// A chain shares one key space with single regions, so a chain of one region
/// has exactly the key that region had before chains existed.
pub fn fingerprint_chain(regions: &[Region]) -> u64 {
    let mut h: u64 = 0x9e37_79b9_7f4a_7c15;
    h ^= regions.len() as u64;
    for region in regions {
        let one = fingerprint(region);
        for b in one.to_le_bytes() {
            h ^= u64::from(b);
            h = h.wrapping_mul(0x0000_0100_0000_01b3);
        }
    }
    h
}

/// How much executable memory the process may pin. Past this, regions are still
/// compiled but not kept: the run stays correct, and the memory does not grow with
/// the number of programs a long-lived process has seen.
const CACHE_BUDGET: usize = 4 << 20;

/// What the cache did, for `LAT_JIT_STATS`: compiled, reused from another machine
/// in this process, refused (and remembered as refused), and bytes pinned.
#[derive(Clone, Copy, Default, Debug)]
pub struct CacheStats {
    /// Regions compiled (a cache miss).
    pub compiled: u64,
    /// Regions answered from the cache.
    pub reused: u64,
    /// Regions refused, now or earlier (`compile` answered `None`).
    pub refused: u64,
    /// Bytes of executable memory pinned by the cache.
    pub bytes: usize,
    /// Compilations that were not cached because the budget was full.
    pub uncached: u64,
}

thread_local! {
    /// Executable code is per-thread: `Program` owns a raw pointer into a page it
    /// mapped, so it is not `Sync`, and a shared static would have to be. A thread
    /// compiles for itself and reuses its own code — which is where the reuse is:
    /// one process running many programs, each with its own `Machine`.
    static CACHE: std::cell::RefCell<Cache> = std::cell::RefCell::new(Cache::default());
}

#[derive(Default)]
struct Cache {
    entries: std::collections::HashMap<u64, Option<std::rc::Rc<Program>>>,
    stats: CacheStats,
}

/// Compile a region, reusing the code another machine in this thread already
/// produced for the same region. `None` means the region is interpreted, and that
/// answer is remembered too — a refused region is not retried on every entry.
pub fn compile_cached(region: &Region) -> Option<std::rc::Rc<Program>> {
    compile_cached_chain(std::slice::from_ref(region))
}

/// Compile a chain of regions into one executable body, reusing the code another
/// machine in this thread already produced for the same chain.
///
/// A chain is what makes an applied loop pay: a loop spread over several regions
/// is otherwise one entry and one exit per region per iteration, and the
/// hand-over (seed the parameters, publish every value, build the `Value`s, look
/// the next region up) costs more than interpreting the three instructions in
/// between. Inside one body the hand-over is a store of the arguments into the
/// target's parameter slots and a jump.
pub fn compile_cached_chain(regions: &[Region]) -> Option<std::rc::Rc<Program>> {
    let key = fingerprint_chain(regions);
    CACHE.with(|cache| {
        let mut cache = cache.borrow_mut();
        match cache.entries.get(&key) {
            Some(Some(program)) => {
                let program = std::rc::Rc::clone(program);
                cache.stats.reused += 1;
                return Some(program);
            }
            Some(None) => {
                cache.stats.refused += 1;
                return None;
            }
            None => {}
        }
        let compiled = Program::compile_chain(regions).map(std::rc::Rc::new);
        match &compiled {
            Some(program) => {
                cache.stats.compiled += 1;
                if cache.stats.bytes + program.len() <= CACHE_BUDGET {
                    cache.stats.bytes += program.len();
                    cache.entries.insert(key, Some(std::rc::Rc::clone(program)));
                } else {
                    cache.stats.uncached += 1;
                }
            }
            None => {
                cache.stats.refused += 1;
                cache.entries.insert(key, None);
            }
        }
        compiled
    })
}

/// What the cache has done in this thread.
pub fn cache_stats() -> CacheStats {
    CACHE.with(|cache| cache.borrow().stats)
}

/// Whether a value id is inside the register file. An id outside it would be an
/// out-of-bounds access in generated code, so it is refused rather than trusted.
fn fits_in(id: u32) -> bool {
    (id as usize) < MAX_REGS
}

/// Whether a region may be compiled, given which regions are inside the chain.
/// `None` means it uses something this generator does not emit, and the VM
/// interprets that region as it did before this crate existed.
fn check_region(region: &Region, inside: &dyn Fn(u32) -> bool) -> Option<()> {
    let ok_ops = region.ops.iter().all(|op| match *op {
        Op::Const { dst, .. } => fits_in(dst),
        Op::Copy { dst, src } => fits_in(dst) && fits_in(src),
        Op::Bin { dst, a, b, .. } => fits_in(dst) && fits_in(a) && fits_in(b),
        Op::BinK { dst, a, .. } => fits_in(dst) && fits_in(a),
        Op::CmpK { dst, a, .. } => fits_in(dst) && fits_in(a),
        Op::Cmp { dst, a, b, .. } => fits_in(dst) && fits_in(a) && fits_in(b),
        Op::VecLen { dst, vec } => fits_in(dst) && fits_in(vec),
        Op::VecAt { dst, vec, index } => fits_in(dst) && fits_in(vec) && fits_in(index),
        Op::VecPush { vec, value, .. } => fits_in(vec) && fits_in(value),
        Op::VecSet {
            vec, index, value, ..
        } => fits_in(vec) && fits_in(index) && fits_in(value),
        Op::Call {
            dst, argc, args, ..
        } => {
            // `NO_VALUE` is the call that answers `()`: there is no slot to bound.
            (dst == NO_VALUE || fits_in(dst))
                && (argc as usize) <= CALL_ARGS
                && args[..argc as usize].iter().all(|a| fits_in(*a))
        }
        Op::FnCall {
            dst,
            argc,
            args,
            params,
            ret,
            ..
        } => {
            (argc as usize) <= CALL_ARGS
                && fits_in(dst)
                && fits_in(ret)
                && args[..argc as usize].iter().all(|a| fits_in(*a))
                && params[..argc as usize].iter().all(|p| fits_in(*p))
        }
    });
    // An edge inside the chain is checked for arity by the caller; an edge that
    // leaves carries its target in the exit code, so the target must fit the
    // immediate the stub writes.
    let out = |t: u32| inside(t) || fits_in(t);
    let ok_term = match &region.term {
        Term::Ret => true,
        Term::Jmp { target, args } => {
            (*target == region.id
                && args.len() == region.params.len()
                && args.iter().all(|a| fits_in(*a)))
                || (*target != region.id && fits_in(*target))
                || inside(*target)
        }
        Term::Br {
            cond,
            then_region,
            then_args,
            else_region,
            else_args,
        } => {
            fits_in(*cond)
                && (*then_region != region.id
                    || (then_args.len() == region.params.len()
                        && then_args.iter().all(|a| fits_in(*a))))
                && (*else_region != region.id
                    || (else_args.len() == region.params.len()
                        && else_args.iter().all(|a| fits_in(*a))))
                && out(*then_region)
                && out(*else_region)
        }
    };
    if ok_ops && ok_term {
        Some(())
    } else {
        None
    }
}

impl Program {
    /// Compile one region, or answer `None` when the region uses something this
    /// generator does not emit. `None` is not an error: the VM interprets that
    /// region, as it did before this crate existed.
    pub fn compile(region: &Region) -> Option<Program> {
        Program::compile_chain(std::slice::from_ref(region))
    }

    /// Compile a chain of regions into one body.
    ///
    /// The regions share the state's register file, so an edge whose target is in
    /// the chain is not an exit: the arguments are stored into the target's
    /// parameter slots (the target's entry loads them back), every value this
    /// region holds in a register is published first, and control jumps to the
    /// target's entry. An edge out of the chain is an exit, exactly as before.
    pub fn compile_chain(regions: &[Region]) -> Option<Program> {
        if regions.is_empty() {
            return None;
        }
        let ids: Vec<u32> = regions.iter().map(|r| r.id).collect();
        for (i, id) in ids.iter().enumerate() {
            if ids[..i].contains(id) {
                // Two regions with one id: the label map would silently pick one.
                return None;
            }
        }
        let inside = |id: u32| ids.contains(&id);
        // Every in-chain edge must pass exactly the target's parameters: that is
        // what the store-to-slot hand-off does, and a mismatch would leave a
        // parameter holding whatever the last iteration left there.
        let arity_ok = regions.iter().all(|r| {
            let ok = |t: u32, args: &[u32]| {
                let Some(to) = regions.iter().find(|x| x.id == t) else {
                    return true;
                };
                args.len() == to.params.len() && args.iter().all(|a| fits_in(*a))
            };
            match &r.term {
                Term::Ret => true,
                Term::Jmp { target, args } => ok(*target, args),
                Term::Br {
                    then_region,
                    then_args,
                    else_region,
                    else_args,
                    ..
                } => ok(*then_region, then_args) && ok(*else_region, else_args),
            }
        });
        if !arity_ok {
            return None;
        }
        let mut asm = Asm::new();
        // A region with a call needs the eight bytes that keep `rsp` aligned at
        // the call site. An inlined push has one too — its slow path calls the
        // VM when the block is full — so it is a call for this purpose even
        // though the fast path never leaves the body.
        let calls = regions.iter().any(|r| {
            r.ops.iter().any(|op| {
                matches!(
                    op,
                    Op::Call { .. } | Op::FnCall { .. } | Op::VecPush { .. } | Op::VecSet { .. }
                )
            })
        });
        asm.stack = calls;
        asm.prologue(calls);
        // Every region is allocated before any body is emitted: an edge may hand
        // values to a region whose body comes later, and the hand-off needs that
        // region's homes.
        // A body of one region is the old shape exactly. A body of several keeps
        // every value each of its regions defines alive to the region's
        // terminator: a later region may read it by id (`live_ranges`).
        let keep = regions.len() > 1;
        let allocs: Vec<Alloc> = regions.iter().map(|r| allocate(r, keep)).collect();
        // One entry label per region, reserved up front: an edge from the first
        // region may target the last one, whose position is not known yet.
        let entries: Vec<usize> = regions.iter().map(|_| asm.label()).collect();
        let starts: Vec<usize> = regions.iter().map(|_| asm.label()).collect();
        let entry_of: Vec<(u32, usize, usize)> = ids
            .iter()
            .copied()
            .zip(entries.iter().copied())
            .zip(starts.iter().copied())
            .map(|((id, entry), start)| (id, entry, start))
            .collect();
        for (k, region) in regions.iter().enumerate() {
            check_region(region, &inside)?;
            asm.labels[entries[k]] = Some(asm.code.len());
            let alloc = &allocs[k];
            let homes = &alloc.homes;
            // The entry loads the parameters from their slots. A hand-off from
            // another region jumps past these — the inline edge already placed the
            // values — but not past the region marker: an exit's meaning is the
            // plan of the region that took it.
            for &p in &region.params {
                if let Loc::Reg(reg) = homes[p as usize] {
                    asm.mov_r_mem(reg, RBX, REGS_OFF + 8 * p as i32);
                }
            }
            asm.labels[starts[k]] = Some(asm.code.len());
            asm.mov_mem_imm32(RBX, FROM_OFF, region.id as i32);
            for (index, op) in region.ops.iter().enumerate() {
                asm.step();
                asm.op(*op, index as u64, alloc);
            }
            let sib = Siblings {
                labels: &entry_of,
                regions,
            };
            let here = Emitting {
                region,
                alloc,
                start: starts[k],
                entry: entries[k],
            };
            asm.term(&here, &sib)?;
            // The edges this region's terminator made land right here, between it
            // and the next region's body, so a loop reads in the order it runs.
            if !asm.emit_blocks() {
                return None;
            }
        }
        asm.finish()
    }

    /// Run the region with `state`. Returns one of `EXIT_*`.
    ///
    /// # Safety
    ///
    /// The generated code reads and writes only `state`'s register file, so the
    /// only requirement is that `state` outlives the call, which the borrow
    /// guarantees.
    pub fn run(&self, state: &mut JitState) -> u32 {
        let entry: extern "C" fn(*mut JitState) -> u32 = unsafe { self.code.entry() };
        state.exit = u64::from(EXIT_RETURN);
        entry(state as *mut JitState)
    }

    /// Run the region, letting it call out through `call`.
    ///
    /// The callback is the whole of J3: generated code cannot build an
    /// interpreter frame, so a `Call` hands control back here with the arguments
    /// in the state's argument block, and `call` does whatever the VM does for a
    /// call. Everything unsafe stays in this crate — the VM passes an ordinary
    /// closure, and this function is what turns it into the `extern "C"` entry
    /// point the emitted `call` reaches.
    ///
    /// `call` returns 0 on success (having written the result to
    /// [`JitState::value`] and the step count to [`JitState::steps`]) and 1 when
    /// the callee trapped, in which case the region leaves through a
    /// [`TRAP_CALL`] stub and the caller takes the trap from its own context.
    pub fn run_with<F>(&self, state: &mut JitState, call: &mut F) -> u32
    where
        F: FnMut(&mut JitState, u32) -> u64,
    {
        let ctx = call as *mut F as *mut ();
        state.ctx = ctx;
        state.call = trampoline::<F> as *const () as usize;
        let exit = self.run(state);
        state.ctx = std::ptr::null_mut();
        state.call = 0;
        exit
    }

    /// How many bytes of machine code this region occupies. The cache counts
    /// these: the budget is about memory a program can pin, not about time.
    /// Value ids whose slot holds a raw lane because an edge inside the body
    /// stored it there (see `written_params`). Empty for a body of one region.
    pub fn written_params(&self) -> &[u32] {
        &self.written_params
    }

    /// The address of this body's entry point: what an [`Op::FnCall`] names.
    ///
    /// The caller's buffer holds it as an immediate, so a body that a cached
    /// caller points at has to outlive that caller — the VM keeps its own
    /// reference for exactly this reason.
    pub fn entry(&self) -> usize {
        // SAFETY: reading the entry point as an address rather than calling it —
        // the pointer is this body's own mapping, which lives as long as `self`.
        unsafe { self.code.entry() as usize }
    }

    /// The number of machine-code bytes this body owns.
    pub fn len(&self) -> usize {
        self.code.len
    }

    /// Whether the region is empty, for the lint that pairs with `len`.
    pub fn is_empty(&self) -> bool {
        self.code.len == 0
    }

    /// Whether the region's terminator always leaves it (no self-edge), which is
    /// what the caller uses to decide whether a return is final.
    pub fn always_exits(&self) -> bool {
        self.exits
    }
}

/// The displacement of a value's slot in the state's register file.
fn slot(id: u32) -> i32 {
    REGS_OFF + 8 * id as i32
}

fn cc_of(pred: CmpPred) -> u8 {
    match pred {
        // Unsigned, because the values are `u64`.
        CmpPred::Eq => 4,
        CmpPred::Ne => 5,
        CmpPred::Lt => 2,
        CmpPred::Le => 6,
        CmpPred::Gt => 7,
        CmpPred::Ge => 3,
    }
}

// ---------------------------------------------------------------------------
// x86-64 encoding
// ---------------------------------------------------------------------------

const RAX: u8 = 0;
const RCX: u8 = 1;
const RDX: u8 = 2;
const RBX: u8 = 3;
const RBP: u8 = 5;
const RDI: u8 = 7;
const RSI: u8 = 6;
const R8: u8 = 8;
const R9: u8 = 9;
const R10: u8 = 10;
const R11: u8 = 11;
const R12: u8 = 12;
const R13: u8 = 13;
const R14: u8 = 14;
const R15: u8 = 15;

/// The entry point emitted code reaches with `call [state.call]`.
///
/// It rebuilds the closure the VM handed to [`Program::run_with`] and calls it
/// with the arguments the code published. `nargs` is passed as a `u64` because
/// the emitted `mov ecx, imm32` zero-extends; the bound is [`CALL_ARGS`], checked
/// when the region was compiled.
extern "C" fn trampoline<F>(ctx: *mut (), token: u32, state: *mut JitState) -> u64
where
    F: FnMut(&mut JitState, u32) -> u64,
{
    // SAFETY: `run_with` set `ctx` to a `&mut F` that outlives the call, and the
    // emitted code passes it back unchanged; `state` is the value `run_with` was
    // given and is borrowed exclusively for the duration of the run.
    unsafe {
        let call = &mut *(ctx as *mut F);
        let state = &mut *state;
        call(state, token)
    }
}

/// The register the callback's third argument travels in.
fn rdx_reg() -> u8 {
    RDX
}

/// Whether the platform's ABI lets a callee clobber the register. Values living
/// in one of these have to be saved around a call; `r14`/`r15` are callee-saved.
fn is_caller_saved(r: u8) -> bool {
    matches!(r, RSI | RDI | R8 | R9 | R10 | R11)
}

/// The registers a region value may live in. `rax`, `rcx` and `rdx` are the
/// encoder's work registers (`mul` clobbers `rax` and `rdx`), and `rbx`, `r12`,
/// `r13` hold the state pointer, the step count and the budget.
const POOL: [u8; 8] = [RSI, RDI, R8, R9, R10, R11, R14, R15];

/// Scratch for breaking a cycle of register moves on a loop edge. `rbp` is saved
/// by the prologue and used for nothing else.
const SCRATCH: u8 = RBP;
const AL: u8 = 0;

/// A label whose relative target is patched once its position is known.
struct Fixup {
    at: usize,
    label: usize,
}

struct Asm {
    code: Vec<u8>,
    /// Targets of in-body edges: their slots hold lanes, not `Value`s.
    written_params: Vec<u32>,
    labels: Vec<Option<usize>>,
    fixups: Vec<Fixup>,
    stubs: Vec<Stub>,
    /// Out-of-line calls: the slow path of an inlined operation (`Op::VecPush`
    /// when the block is full), which runs the instruction through the VM and
    /// jumps back into the body.
    calls: Vec<SlowCall>,
    blocks: Vec<Block>,
    /// The frame reserved the eight bytes that align a call site (see `prologue`).
    stack: bool,
    /// Where a trap out of a compiled callee is handed up one frame: the child's
    /// exit, trap, operation and published operands are copied into this frame's
    /// state, the registers saved around the call are restored, and the body
    /// leaves through its own epilogue.
    propagations: Vec<Propagate>,
}

/// What a [`Op::FnCall`] says about the callee: where its result goes, which row
/// of the entry table it is, and which lane and body it answers with.
#[derive(Clone, Copy)]
struct FnCallSite {
    dst: u32,
    callee: u32,
    ret: u32,
    body: u32,
}

/// One out-of-line unwind out of a [`Op::FnCall`].
struct Propagate {
    /// Where the block's code goes.
    label: usize,
    /// The registers pushed before the call, restored by the same rule the
    /// normal path uses: the epilogue's pops have to see the stack it expects.
    saved: Vec<u8>,
    /// Whether the call site also reserved the alignment word.
    pad: bool,
}

/// An out-of-line edge. A loop edge moves the arguments into the parameters and
/// jumps back into the body; an exit edge publishes the arguments in their slots
/// and jumps to the stub that leaves the region. Both are out of line so the
/// fall-through path stays a branch, not a copy.
struct Block {
    label: usize,
    /// `(destination, source)` pairs; a self-edge's parameter moves.
    moves: Vec<(Loc, Loc)>,
    /// `(slot displacement, register)` pairs an exit edge publishes first.
    spill: Vec<(i32, u8)>,
    /// `(slot displacement, location)` pairs an in-chain edge stores after the
    /// spill: the target region's parameters, taken from where this region holds
    /// the arguments.
    stores: Vec<(i32, Loc, u32)>,
    /// The label to jump to: the body for a loop, the stub for an exit.
    target: usize,
}

/// The region being emitted: its body, where its values live, and the two labels
/// an edge may jump to — the body (a loop edge has already placed the values) and
/// the entry (an edge through memory re-enters through the parameter loads).
struct Emitting<'a> {
    region: &'a Region,
    alloc: &'a Alloc,
    start: usize,
    entry: usize,
}

/// The rest of the body an edge may hand off to: each region's entry and body
/// labels (the body label skips the parameter loads the hand-off already did),
/// the regions themselves, and where each region's values live.
struct Siblings<'a> {
    labels: &'a [(u32, usize, usize)],
    regions: &'a [Region],
}

/// An out-of-line call: what the slow path of an inlined operation does.
///
/// It publishes its arguments into their slots (where the interpreter's own call
/// path reads them), saves the caller-saved registers values live in, hands the
/// site to the VM's callback, and jumps back to the instruction after the one it
/// stands for. A callee that traps leaves through `trap` instead, which is the
/// same stub a [`Op::Call`] uses.
struct SlowCall {
    /// Where the block starts, once patched.
    label: usize,
    /// The instruction to jump back to.
    cont: usize,
    /// The VM's handle for the call site.
    token: u32,
    /// The stub a trapped callee leaves through: the same `TRAP_CALL` stub a
    /// [`Op::Call`] uses, naming the operation that was inlined.
    trap: usize,
    /// `(slot id, register)` pairs to publish before the call.
    spill: Vec<(u32, u8)>,
    /// Caller-saved registers holding values, pushed around the call.
    saved: Vec<u8>,
}

/// An out-of-line exit: what it reports, and where its code starts once patched.
struct Stub {
    label: usize,
    kind: u64,
    target: u64,
    trap: u64,
    value: u64,
    /// What a trap stub publishes before it reports, so that `machine.rs`
    /// rebuilds the interpreter's trap from the values the machine code had —
    /// the same trap, not a lookalike.
    recover: Recover,
}

/// How a trap stub publishes its operands.
///
/// The interpreter builds `Trap::Overflow { value, .. }` from the operands it
/// read, and `Trap::Overflow` *is* the diagnostic's message, so a machine-code
/// guard that cannot name its operands reports a different message for the same
/// program — a divergence between the executors that no answer comparison would
/// catch.
#[derive(Clone, Default)]
struct Recover {
    /// Registers to store into their value's slot, unchanged.
    publish: Vec<(u32, u8)>,
    /// The register a trapping operation overwrote holds the *result*: undo the
    /// operation (`result - src` for `add`, `result + src` for `sub`) and publish
    /// that as the left operand. Both inverses are exact modulo 2^64, which is
    /// all the reconstruction needs.
    undo: Option<(u32, u8, u8, Undo)>,
}

#[derive(Clone, Copy)]
enum Undo {
    /// The guard fired after `acc += src`: `a = acc - src`.
    Sub,
    /// The guard fired after `acc -= src`: `a = acc + src`.
    Add,
}

impl Recover {
    fn publish(pairs: Vec<(u32, u8)>) -> Recover {
        Recover {
            publish: pairs,
            undo: None,
        }
    }
}

impl Asm {
    fn new() -> Asm {
        Asm {
            code: Vec::new(),
            written_params: Vec::new(),
            labels: vec![None],
            fixups: Vec::new(),
            stubs: Vec::new(),
            calls: Vec::new(),
            blocks: Vec::new(),
            stack: false,
            propagations: Vec::new(),
        }
    }

    fn label(&mut self) -> usize {
        let label = self.labels.len();
        self.labels.push(None);
        label
    }

    /// `stack` reserves the eight bytes that keep `rsp` 16-byte aligned at a call
    /// site (six pushes leave it at 8 mod 16, and the ABI wants 0 before `call`).
    fn prologue(&mut self, stack: bool) {
        // rbx: state pointer. r12: steps. r13: budget. rbp: scratch for a cycle
        // of register moves on a loop edge. r14/r15 are callee-saved and may hold
        // values, so they are saved with the rest.
        self.push_r(RBX);
        self.push_r(R12);
        self.push_r(R13);
        self.push_r(R14);
        self.push_r(R15);
        self.push_r(RBP);
        self.mov_r_r(RBX, RDI);
        if stack {
            self.sub_rsp(8);
        }
        self.mov_r_mem(R12, RBX, STEPS_OFF);
        self.mov_r_mem(R13, RBX, BUDGET_OFF);
    }

    /// One instruction of the source region: charge a step and check the budget,
    /// in the same order the interpreter does (`steps += 1; if steps > budget`).
    fn step(&mut self) {
        self.inc_r(R12);
        self.cmp_r_r(R12, R13);
        let budget = self.stub(EXIT_TRAP, 0, TRAP_BUDGET, 0, Recover::default());
        self.jcc(7, budget); // ja
    }

    /// One instruction, with its operands and its result where the allocator put
    /// them. Every memory reference here is a spill the allocator chose, not the
    /// default: a value that fits in a register never leaves it.
    fn op(&mut self, op: Op, index: u64, alloc: &Alloc) {
        let homes = &alloc.homes[..];
        match op {
            Op::Const { dst, v } => match homes[dst as usize] {
                Loc::Reg(reg) => {
                    if v <= i32::MAX as u64 {
                        // `mov r32, imm32` zero-extends into the full register.
                        self.mov_r_imm32(reg, v as u32);
                    } else {
                        self.mov_r_imm64(reg, v);
                    }
                }
                Loc::Slot => {
                    if v <= i32::MAX as u64 {
                        self.mov_mem_imm32(RBX, slot(dst), v as i32);
                    } else {
                        self.mov_r_imm64(RCX, v);
                        self.mov_mem_r(RBX, slot(dst), RCX);
                    }
                }
            },
            Op::Copy { dst, src } => match (homes[dst as usize], homes[src as usize]) {
                (Loc::Reg(d), Loc::Reg(s)) => {
                    if d != s {
                        self.mov_r_r(d, s);
                    }
                }
                (Loc::Reg(d), Loc::Slot) => self.mov_r_mem(d, RBX, slot(src)),
                (Loc::Slot, Loc::Reg(s)) => self.mov_mem_r(RBX, slot(dst), s),
                (Loc::Slot, Loc::Slot) => {
                    self.mov_r_mem(RCX, RBX, slot(src));
                    self.mov_mem_r(RBX, slot(dst), RCX);
                }
            },
            Op::Bin { dst, a, b, kind } => {
                let second = Second::Value(b, homes[b as usize]);
                self.bin(kind, dst, a, second, index, alloc);
            }
            Op::BinK { dst, a, k, kind } => {
                self.bin(kind, dst, a, Second::Const(k), index, alloc);
            }
            Op::Call {
                dst,
                token,
                argc,
                args,
            } => {
                let args = args[..argc as usize].to_vec();
                self.call(dst, token, &args, index, alloc);
            }
            Op::FnCall {
                dst,
                callee,
                argc,
                args,
                params,
                ret,
                body,
            } => {
                let args = args[..argc as usize].to_vec();
                let params = params[..argc as usize].to_vec();
                let site = FnCallSite {
                    dst,
                    callee,
                    ret,
                    body,
                };
                self.fncall(site, &args, &params, index, alloc);
            }
            Op::VecLen { dst, vec } => {
                // `dst = [arena + handle]`: the object's first word is the length.
                // The arena's address is read here rather than cached in a
                // register, because a callback may have moved it (a `push` grows
                // the arena's buffer).
                self.mov_r_mem(RAX, RBX, ARENA_OFF);
                self.handle(RCX, vec, alloc);
                self.add_r_r(RAX, RCX);
                self.mov_r_mem(RCX, RAX, 0);
                match homes[dst as usize] {
                    Loc::Reg(d) => self.mov_r_r(d, RCX),
                    Loc::Slot => self.mov_mem_r(RBX, slot(dst), RCX),
                }
            }
            Op::VecAt {
                dst,
                vec,
                index: at,
            } => {
                // One load instead of a call: the lane is `[data + i * 8]`, the
                // bound is the object's own length, and the arena's last valid
                // address catches a handle that is not a live vector. A guard
                // publishes its operands (rcx: the handle, rbp: the index, both
                // live until the last check), so the VM rebuilds the trap from the
                // interpreter's own `element_at` — the length in the message is the
                // runtime's, not a copy of it.
                let caught = self.stub(
                    EXIT_TRAP,
                    0,
                    TRAP_VEC_RANGE,
                    index,
                    Recover::publish(vec![(vec, RCX), (at, RBP)]),
                );
                self.mov_r_mem(RAX, RBX, ARENA_OFF);
                self.handle(RCX, vec, alloc);
                match homes[at as usize] {
                    Loc::Reg(r) => self.mov_r_r(RBP, r),
                    Loc::Slot => self.mov_r_mem(RBP, RBX, slot(at)),
                }
                self.mov_r_r(RDX, RAX);
                self.add_r_r(RDX, RCX);
                self.mov_r_mem(RDX, RDX, 0); // len
                self.cmp_r_r(RBP, RDX);
                self.jcc(3, caught); // jae: index >= len
                self.mov_r_r(RDX, RAX);
                self.add_r_r(RDX, RCX);
                self.mov_r_mem(RDX, RDX, VEC_DATA_OFF); // the element block
                self.add_r_r(RDX, RAX);
                self.mov_r_r(RAX, RBP);
                self.shl_r_imm(RAX, 3);
                self.add_r_r(RDX, RAX); // rdx: the address of the lane
                self.mov_r_mem(RAX, RBX, ARENA_LAST_OFF);
                self.cmp_r_r(RDX, RAX);
                self.jcc(7, caught); // ja: the lane would end past the arena
                match homes[dst as usize] {
                    Loc::Reg(d) => self.mov_r_mem(d, RDX, 0),
                    Loc::Slot => {
                        self.mov_r_mem(RAX, RDX, 0);
                        self.mov_mem_r(RBX, slot(dst), RAX);
                    }
                }
            }
            Op::VecPush { vec, value, site } => {
                // A push is a store and an increment while the block has room:
                // `if len < cap { block[len] = v; len += 1 } else { runtime }`.
                // The runtime owns the other branch — it allocates, copies and
                // frees, and it is the only branch that can trap — so the slow
                // path is an ordinary call, out of line, taken `log2(n)` times per
                // vector instead of once per element.
                let cont = self.label();
                let slow = self.label();
                let trapped = self.stub(EXIT_TRAP, 0, TRAP_CALL, index, Recover::default());
                let spill: Vec<(u32, u8)> = [vec, value]
                    .iter()
                    .filter_map(|id| match homes[*id as usize] {
                        Loc::Reg(r) => Some((*id, r)),
                        Loc::Slot => None,
                    })
                    .collect();
                let saved = alloc.saved_at(index as usize);
                self.mov_r_mem(RAX, RBX, ARENA_OFF);
                self.handle(RCX, vec, alloc);
                self.mov_r_r(RDX, RAX);
                self.add_r_r(RDX, RCX); // rdx: the object
                self.mov_r_mem(RBP, RDX, VEC_CAP_OFF);
                self.mov_r_mem(RDX, RDX, 0); // len
                self.cmp_r_r(RDX, RBP);
                self.jcc(3, slow); // jae: no room in the block
                self.mov_r_r(RBP, RAX);
                self.add_r_r(RBP, RCX);
                self.mov_r_mem(RBP, RBP, VEC_DATA_OFF); // the element block
                self.add_r_r(RBP, RAX);
                self.mov_r_r(RAX, RDX);
                self.shl_r_imm(RAX, 3);
                self.add_r_r(RBP, RAX); // rbp: the address of the new lane
                self.mov_r_mem(RAX, RBX, ARENA_LAST_OFF);
                self.cmp_r_r(RBP, RAX);
                self.jcc(7, slow); // ja: not a live vector, the runtime answers
                match homes[value as usize] {
                    Loc::Reg(r) => self.mov_r_r(RAX, r),
                    Loc::Slot => self.mov_r_mem(RAX, RBX, slot(value)),
                }
                self.mov_mem_r(RBP, 0, RAX); // the lane
                self.inc_r(RDX);
                self.mov_r_mem(RAX, RBX, ARENA_OFF);
                self.add_r_r(RAX, RCX);
                self.mov_mem_r(RAX, 0, RDX); // len = len + 1
                self.labels[cont] = Some(self.code.len());
                self.calls.push(SlowCall {
                    label: slow,
                    cont,
                    token: site,
                    trap: trapped,
                    spill,
                    saved,
                });
            }
            Op::VecSet {
                vec,
                index: at,
                value,
                site,
            } => {
                // A store while the index is inside the length: `if i < len { block[i] = v }`.
                // The runtime keeps the other branch — an index past the length is
                // its `OutOfBounds` (with its own length in the message) and a
                // handle that is not a live vector is its `Unsupported` — so both
                // exits are the same out-of-line call a full `VecPush` makes, and
                // the trap the caller sees is the interpreter's.
                let cont = self.label();
                let slow = self.label();
                let trapped = self.stub(EXIT_TRAP, 0, TRAP_CALL, index, Recover::default());
                let spill: Vec<(u32, u8)> = [vec, at, value]
                    .iter()
                    .filter_map(|id| match homes[*id as usize] {
                        Loc::Reg(r) => Some((*id, r)),
                        Loc::Slot => None,
                    })
                    .collect();
                let saved = alloc.saved_at(index as usize);
                self.mov_r_mem(RAX, RBX, ARENA_OFF);
                self.handle(RCX, vec, alloc);
                match homes[at as usize] {
                    Loc::Reg(r) => self.mov_r_r(RBP, r),
                    Loc::Slot => self.mov_r_mem(RBP, RBX, slot(at)),
                }
                self.mov_r_r(RDX, RAX);
                self.add_r_r(RDX, RCX); // rdx: &object
                self.mov_r_mem(RCX, RDX, 0); // len
                self.cmp_r_r(RBP, RCX);
                self.jcc(3, slow); // jae: the index is not a live element
                self.mov_r_mem(RDX, RDX, VEC_DATA_OFF); // the element block
                self.add_r_r(RDX, RAX);
                self.mov_r_r(RCX, RBP);
                self.shl_r_imm(RCX, 3);
                self.add_r_r(RDX, RCX); // rdx: the address of the lane
                self.mov_r_mem(RCX, RBX, ARENA_LAST_OFF);
                self.cmp_r_r(RDX, RCX);
                self.jcc(7, slow); // ja: not a live vector, the runtime answers
                match homes[value as usize] {
                    Loc::Reg(r) => self.mov_r_r(RAX, r),
                    Loc::Slot => self.mov_r_mem(RAX, RBX, slot(value)),
                }
                self.mov_mem_r(rdx_reg(), 0, RAX); // the lane
                self.labels[cont] = Some(self.code.len());
                self.calls.push(SlowCall {
                    label: slow,
                    cont,
                    token: site,
                    trap: trapped,
                    spill,
                    saved,
                });
            }
            Op::CmpK { dst, a, k, pred } => {
                match homes[a as usize] {
                    Loc::Reg(r) => self.cmp_r_r_imm(RCX, r, k),
                    Loc::Slot => {
                        self.mov_r_mem(RCX, RBX, slot(a));
                        self.cmp_r_r_imm(RCX, RCX, k);
                    }
                }
                self.setcc_r(cc_of(pred), AL);
                self.movzx_r_r8(RAX, AL);
                match homes[dst as usize] {
                    Loc::Reg(d) => self.mov_r_r(d, RAX),
                    Loc::Slot => self.mov_mem_r(RBX, slot(dst), RAX),
                }
            }
            Op::Cmp { dst, a, b, pred } => {
                // `cmp` reads one operand from memory in x86-64, but the encoder
                // has only the register form; two work registers are cheaper than
                // a new encoding here.
                match homes[a as usize] {
                    Loc::Reg(r) => self.mov_r_r(RCX, r),
                    Loc::Slot => self.mov_r_mem(RCX, RBX, slot(a)),
                }
                match homes[b as usize] {
                    Loc::Reg(r) => self.mov_r_r(RDX, r),
                    Loc::Slot => self.mov_r_mem(RDX, RBX, slot(b)),
                }
                self.cmp_r_r(RCX, RDX);
                self.setcc_r(cc_of(pred), AL);
                self.movzx_r_r8(RAX, AL);
                match homes[dst as usize] {
                    Loc::Reg(d) => self.mov_r_r(d, RAX),
                    Loc::Slot => self.mov_mem_r(RBX, slot(dst), RAX),
                }
            }
        }
    }

    /// A vector handle, where the allocator put it.
    fn handle(&mut self, work: u8, vec: u32, alloc: &Alloc) {
        match alloc.homes[vec as usize] {
            Loc::Reg(r) => self.mov_r_r(work, r),
            Loc::Slot => self.mov_r_mem(work, RBX, slot(vec)),
        }
    }

    /// `dst = a op b`, `dst = a op k`, computing in `a`'s own register when the
    /// allocator gave `dst` that register and the operation cannot trap.
    fn bin(&mut self, kind: BinKind, dst: u32, a: u32, second: Second, index: u64, alloc: &Alloc) {
        let homes = &alloc.homes[..];
        let dloc = homes[dst as usize];
        let acc = match dloc {
            Loc::Reg(r) => r,
            Loc::Slot => RCX,
        };
        // The allocator hands a dying operand's register to the destination, and
        // that operand may be the *right* one: then `second` is `acc`, and loading
        // the left operand into `acc` (the next step) would overwrite it. `x ^ (x
        // & 31337)` in a loop computed `t ^ t` for this reason — a wrong answer, not
        // a trap, which is the worst kind. `rdx` is a work register and never a
        // home, so the right operand is read out into it first; when it lives
        // elsewhere, nothing is copied.
        let spilled_second = match second {
            Second::Value(id, Loc::Reg(r)) if r == acc && id != a => {
                self.mov_r_r(RDX, r);
                Some(id)
            }
            _ => None,
        };
        match homes[a as usize] {
            Loc::Reg(r) if r == acc && dloc != Loc::Slot => {}
            Loc::Reg(r) => self.mov_r_r(acc, r),
            Loc::Slot => self.mov_r_mem(acc, RBX, slot(a)),
        }
        // `b` names the second operand's value and, when it lives in a register,
        // that register: a trap stub publishes it so the Rust side rebuilds the
        // interpreter's trap from the operands the machine code actually had. A
        // value that is already in its slot needs nothing published, and a
        // literal is in the plan.
        match second {
            Second::Value(id, Loc::Reg(_)) if spilled_second == Some(id) => {
                self.apply(kind, acc, RDX, index, a, Some((id, Some(RDX))))
            }
            Second::Value(id, Loc::Reg(r)) => {
                self.apply(kind, acc, r, index, a, Some((id, Some(r))))
            }
            Second::Value(id, Loc::Slot) => {
                self.mov_r_mem(RDX, RBX, slot(id));
                self.apply(kind, acc, RDX, index, a, Some((id, None)));
            }
            Second::Const(k) => {
                if k <= u32::MAX as u64 {
                    // A literal in a work register: `rdx` is never a home.
                    self.mov_r_imm32(RDX, k as u32);
                } else {
                    self.mov_r_imm64(RDX, k);
                }
                self.apply(kind, acc, RDX, index, a, None);
            }
        }
        if let Loc::Slot = dloc {
            self.mov_mem_r(RBX, slot(dst), acc);
        }
    }

    /// The arithmetic itself, `acc op= src`, with the guard a trapping operation
    /// needs. A guard jumps to a stub that first publishes the operands, so the
    /// Rust side can rebuild the interpreter's trap from them.
    fn apply(
        &mut self,
        kind: BinKind,
        acc: u8,
        src: u8,
        index: u64,
        a: u32,
        b: Option<(u32, Option<u8>)>,
    ) {
        // What the stub publishes: the right operand when it lives in a register.
        let mut publish: Vec<(u32, u8)> = Vec::new();
        if let Some((id, Some(reg))) = b {
            publish.push((id, reg));
        }
        match kind {
            BinKind::AddWrap => self.add_r_r(acc, src),
            BinKind::AddTrap => {
                // `add` leaves the *result* in `acc`, so the left operand is
                // recovered at the stub by the exact inverse (`result - src`,
                // modulo 2^64). When both operands share a register the inverse
                // names 0 instead, so that operand is published first — a store
                // the fast path pays only for `x = x + x`.
                let undo = if acc == src {
                    // One register, two operands: publish the value now, while the
                    // operation has not overwritten it yet.
                    self.mov_mem_r(RBX, slot(a), acc);
                    None
                } else {
                    Some((a, acc, src, Undo::Sub))
                };
                let overflow = self.stub(
                    EXIT_TRAP,
                    0,
                    TRAP_OVERFLOW,
                    index,
                    Recover { publish, undo },
                );
                self.add_r_r(acc, src);
                self.jcc(2, overflow); // jb: carry out of the top bit
            }
            BinKind::SubWrap => self.sub_r_r(acc, src),
            BinKind::SubTrap => {
                let undo = if acc == src {
                    self.mov_mem_r(RBX, slot(a), acc);
                    None
                } else {
                    Some((a, acc, src, Undo::Add))
                };
                let borrow = self.stub(
                    EXIT_TRAP,
                    0,
                    TRAP_OVERFLOW,
                    index,
                    Recover { publish, undo },
                );
                self.sub_r_r(acc, src);
                self.jcc(2, borrow);
            }
            BinKind::MulWrap => self.imul_r_r(acc, src),
            BinKind::MulTrap => {
                // rdx:rax = rax * src; the product fits `u64` exactly when the
                // high half is zero. `rax` and `rdx` are not homes, and `mul`
                // writes neither `acc` nor `src`, so both operands are still
                // where they were when the guard fires.
                self.mov_r_r(RAX, acc);
                self.mul_r(src);
                publish.push((a, acc));
                let wide = self.stub(
                    EXIT_TRAP,
                    0,
                    TRAP_OVERFLOW,
                    index,
                    Recover::publish(publish),
                );
                self.test_r_r(RDX, RDX);
                self.jcc(5, wide); // jne
                self.mov_r_r(acc, RAX);
            }
            BinKind::Div | BinKind::Mod => {
                // `div` takes its dividend in rdx:rax and faults on a zero
                // divisor, which would be a signal rather than the interpreter's
                // `DivisionByZero` trap. The guard fires first, and the stub
                // rebuilds the interpreter's trap; the dividend is zero-extended
                // into rdx:rax, so no quotient can overflow the 64-bit result.
                let zero = self.stub(EXIT_TRAP, 0, TRAP_DIV_ZERO, index, Recover::default());
                self.test_r_r(src, src);
                self.jcc(4, zero); // je
                                   // The divisor cannot stay where it is: `div` reads rdx:rax, so
                                   // rdx must be zeroed, and `src` is rdx whenever the second
                                   // operand is a literal or a spilled value (`bin` loads both into
                                   // it). It moves to rcx — a work register, never a home — and the
                                   // dividend to rax. When `acc` *is* rcx (the destination spilled),
                                   // the two moves swap order so the dividend is read first.
                if acc == RCX {
                    self.mov_r_r(RAX, RCX);
                    self.mov_r_r(RCX, src);
                } else {
                    self.mov_r_r(RCX, src);
                    self.mov_r_r(RAX, acc);
                }
                self.xor_r_r(RDX, RDX);
                self.div_r(RCX);
                // rdx holds the remainder and rax the quotient; neither is a home.
                match kind {
                    BinKind::Div => self.mov_r_r(acc, RAX),
                    _ => self.mov_r_r(acc, RDX),
                }
            }
            BinKind::And => self.and_r_r(acc, src),
            BinKind::Or => self.or_r_r(acc, src),
            BinKind::Xor => self.xor_r_r(acc, src),
            BinKind::Shl | BinKind::Shr => {
                // A count of 128 or more is the interpreter's trap, and the stub
                // rebuilds it through `fast_int` — so the count has to be where
                // the Rust side reads it, which is what `publish` above is for.
                let range = self.stub(
                    EXIT_TRAP,
                    0,
                    TRAP_OVERFLOW,
                    index,
                    Recover::publish(publish),
                );
                // `shl`/`shr` take the count in `cl`, and `rcx` is a work
                // register — except when the destination spilled, where `acc`
                // *is* `rcx`: the value then moves to `rax` for the operation and
                // back, and the count to `rdx` first.
                let (value, count) = if acc == RCX {
                    self.mov_r_r(RAX, RCX);
                    if src != RDX {
                        self.mov_r_r(RDX, src);
                    }
                    (RAX, RDX)
                } else {
                    self.mov_r_r(RCX, src);
                    (acc, RCX)
                };
                self.cmp_r_r_imm(count, count, 128);
                self.jcc(3, range); // jae: past 128 is not a shift at all
                self.cmp_r_r_imm(count, count, 64);
                if count != RCX {
                    // `mov` leaves the flags the `sbb` below reads.
                    self.mov_r_r(RCX, count);
                }
                // `sbb rdx, rdx` is `-(count < 64)`: a mask that turns the
                // machine's six-bit-masked answer into the interpreter's zero when
                // every bit was shifted out.
                self.sbb_r_r(RDX, RDX);
                match kind {
                    BinKind::Shl => self.shl_r_cl(value),
                    _ => self.shr_r_cl(value),
                }
                self.and_r_r(value, RDX);
                if acc == RCX {
                    self.mov_r_r(RCX, value);
                }
            }
        }
    }

    /// A call to another function: publish the arguments, hand control to the
    /// VM's callback, and take the result back.
    ///
    /// The callback is `extern "C"`, so it may clobber every caller-saved
    /// register — including the ones values live in. They are pushed around the
    /// call instead of being spilled to their slots, which keeps the region's
    /// allocation intact and costs two instructions per live register per call.
    /// A call to another compiled body: the second frame ABI (`docs/perf/JIT.md` §6,
    /// J5).
    ///
    /// The frame comes out of the pool the VM owns, the arguments go straight into
    /// the lanes the callee's plan names, and `call` enters the callee's buffer.
    /// The callee returns through its own epilogue — one `ret`, into machine code —
    /// and the caller reads the result out of the frame's lane.
    ///
    /// Nothing is published into slots: the callee's lanes are its own frame, so
    /// there is no join to make. That is the whole point of the second ABI — the
    /// interpreter's frame, its argument binding and its dispatch are not skipped,
    /// they are not there.
    fn fncall(
        &mut self,
        site: FnCallSite,
        args: &[u32],
        params: &[u32],
        index: u64,
        alloc: &Alloc,
    ) {
        let FnCallSite {
            dst,
            callee,
            ret,
            body,
        } = site;
        let homes = &alloc.homes[..];
        let saved = alloc.saved_at(index as usize);
        let pad = saved.len() % 2 == 1;
        // The depth, in the interpreter's unit and against the interpreter's own
        // limit: a program half interpreted and half compiled must trap at the
        // same call. It is checked *before* anything is pushed, because the stub
        // leaves through the epilogue, which unwinds only the prologue's own
        // frame — a stub that jumped with this call's saved registers still on the
        // stack would return to a stale word. The child's depth is `rdx` from here
        // to the header copy — the frame setup uses the other work registers — and
        // the *parent's* depth is never written, so a body that returns leaves the
        // depth where it found it.
        let deep = self.stub(EXIT_TRAP, 0, TRAP_DEPTH, index, Recover::default());
        self.mov_r_mem(RDX, RBX, DEPTH_OFF);
        self.inc_r(RDX);
        self.mov_r_mem(RCX, RBX, DEPTH_LIMIT_OFF);
        self.cmp_r_r(RDX, RCX);
        self.jcc(3, deep); // jae
        if pad {
            self.sub_rsp(8);
        }
        for r in &saved {
            self.push_r(*r);
        }
        // One step is one instruction in both executors, so the count travels.
        self.mov_mem_r(RBX, STEPS_OFF, R12);
        // `rbp` carries the child frame across the call: it is callee-saved, so the
        // callee's prologue puts it back, and it is not a value's home.
        // `frame_cur` is an offset from the start of the pool, in the emitted code
        // as well as in the VM: the child is `base + frame_cur`, and the parent's
        // next free slot is `frame_cur + FRAME_BYTES`. Mixing the units here put a
        // grandchild at `base + base + ...`, which is where the first version of
        // the two-level test broke.
        self.mov_r_mem(RBP, RBX, FRAME_CUR_OFF);
        self.mov_r_imm32(RCX, FRAME_BYTES as u32);
        self.mov_r_r(RAX, RBP);
        self.add_r_r(RAX, RCX);
        self.mov_mem_r(RBX, FRAME_CUR_OFF, RAX);
        self.mov_r_mem(RAX, RBX, FRAME_BASE_OFF);
        self.add_r_r(RBP, RAX);
        // The header — everything from the step counter on — is inherited, so the
        // pool bump, the arena, the budget and the depth travel with the call.
        self.lea_r_mem(RSI, RBX, HEADER_OFF);
        self.lea_r_mem(RDI, RBP, HEADER_OFF);
        self.mov_r_imm32(RCX, HEADER_WORDS as u32);
        self.rep_movsq();
        // What must not be inherited: the exit of whoever ran before this frame.
        self.mov_mem_imm32(RBP, EXIT_OFF, 0);
        self.mov_mem_imm32(RBP, TARGET_OFF, 0);
        self.mov_mem_imm32(RBP, TRAP_OFF, 0);
        self.mov_mem_imm32(RBP, VALUE_OFF, 0);
        self.mov_mem_imm32(RBP, FROM_OFF, 0);
        self.mov_r_imm64(RAX, NO_CHILD as u64);
        self.mov_mem_r(RBP, CHILD_OFF, RAX);
        self.mov_mem_imm32(RBP, BODY_OFF, body as i32);
        // What the copy brought in is the parent's depth; the child's is one more.
        self.mov_mem_r(RBP, DEPTH_OFF, RDX);
        // The arguments, into the lanes the callee's plan names.
        for (arg, param) in args.iter().zip(params) {
            let at = 8 * (*param as i32);
            match homes[*arg as usize] {
                Loc::Reg(r) => self.mov_mem_r(RBP, at, r),
                Loc::Slot => {
                    self.mov_r_mem(RAX, RBX, slot(*arg));
                    self.mov_mem_r(RBP, at, RAX);
                }
            }
        }
        // Every body this crate emits takes its state in the first argument
        // register, which is the same prologue the VM's own entry uses.
        self.mov_r_mem(RCX, RBX, ENTRIES_OFF);
        self.mov_r_mem(RAX, RCX, 8 * (callee as i32));
        self.mov_r_r(RDI, RBP);
        self.call_r(RAX);
        // The callee charged the same counter and used a frame that goes back.
        self.mov_r_mem(R12, RBP, STEPS_OFF);
        self.mov_r_mem(RAX, RBX, FRAME_BASE_OFF);
        self.mov_r_r(RCX, RBP);
        self.sub_r_r(RCX, RAX);
        self.mov_mem_r(RBX, FRAME_CUR_OFF, RCX);
        let unwind = self.label();
        self.propagations.push(Propagate {
            label: unwind,
            saved: saved.clone(),
            pad,
        });
        self.mov_r_mem(RAX, RBP, EXIT_OFF);
        self.test_r_r(RAX, RAX);
        self.jcc(5, unwind); // jne: the callee left for a reason of its own
                             // The saved registers go back before the result is stored: a value this
                             // call defines has a live range that starts *at* the call, so its home is
                             // in the saved set, and popping after the store would put the pre-call
                             // zero back — which is exactly what the first version of this test caught.
        for r in saved.iter().rev() {
            self.pop_r(*r);
        }
        if pad {
            self.add_rsp(8);
        }
        if dst != NO_VALUE {
            match homes[dst as usize] {
                Loc::Reg(r) => {
                    self.mov_r_mem(r, RBP, 8 * (ret as i32));
                }
                Loc::Slot => {
                    self.mov_r_mem(RAX, RBP, 8 * (ret as i32));
                    self.mov_mem_r(RBX, slot(dst), RAX);
                }
            }
        }
    }

    fn call(&mut self, dst: u32, token: u32, args: &[u32], index: u64, alloc: &Alloc) {
        let homes = &alloc.homes[..];
        // The arguments go to their slots: that is where the interpreter's own
        // call path reads them, and this crate never invents a second place for a
        // value to live.
        for id in args {
            if let Loc::Reg(r) = homes[*id as usize] {
                self.mov_mem_r(RBX, slot(*id), r);
            }
        }
        // Caller-saved homes have to survive the call; callee-saved ones
        // (r14, r15) do not. `rax`/`rcx`/`rdx` are work registers, never homes.
        let saved = alloc.saved_at(index as usize);
        let pad = saved.len() % 2 == 1;
        if pad {
            self.sub_rsp(8);
        }
        for r in &saved {
            self.push_r(*r);
        }
        // The step count lives in `r12` for the length of a run and only reaches
        // memory at an exit. The callee charges the same counter, so it has to see
        // the region's own count — and the region has to keep what the callee added.
        self.mov_mem_r(RBX, STEPS_OFF, R12);
        self.mov_r_mem(RDI, RBX, CTX_OFF);
        self.mov_r_imm32(RSI, token);
        self.mov_r_r(rdx_reg(), RBX);
        self.call_mem(RBX, CALL_OFF);
        for r in saved.iter().rev() {
            self.pop_r(*r);
        }
        if pad {
            self.add_rsp(8);
        }
        // The callee ran in the interpreter and charged the same step counter.
        self.mov_r_mem(R12, RBX, STEPS_OFF);
        self.test_r_r(RAX, RAX);
        let trapped = self.stub(EXIT_TRAP, 0, TRAP_CALL, index, Recover::default());
        self.jcc(5, trapped); // jne
        if dst != NO_VALUE {
            match homes[dst as usize] {
                Loc::Reg(r) => self.mov_r_mem(r, RBX, VALUE_OFF),
                Loc::Slot => {
                    self.mov_r_mem(RAX, RBX, VALUE_OFF);
                    self.mov_mem_r(RBX, slot(dst), RAX);
                }
            }
        }
    }

    /// Jump to `target`, emitting the edge's work out of line. Returns the label
    /// the caller's jump should use.
    /// The control-transfer for one edge, out of line: either a hand-off to
    /// another region of this body, an exit, or a loop back into this region.
    /// `None` when the hand-off cannot be emitted safely; the whole body is then
    /// refused and the VM interprets those regions.
    fn edge(
        &mut self,
        here: &Emitting<'_>,
        target: u32,
        args: &[u32],
        sib: &Siblings<'_>,
    ) -> Option<usize> {
        let region = here.region;
        let homes = &here.alloc.homes[..];
        let spilled = &here.alloc.spilled[..];
        if target != region.id {
            if let Some(at) = sib.labels.iter().position(|(id, _, _)| *id == target) {
                // An in-chain edge is one parallel assignment: every parameter of
                // the target receives its argument at once.
                let pairs: Vec<(u32, u32)> = sib.regions[at]
                    .params
                    .iter()
                    .copied()
                    .zip(args.iter().copied())
                    .collect();
                // The hand-off goes through memory: the arguments are published
                // into the target region's parameter slots and control re-enters at
                // the entry label, so the parameter loads run and the target reads
                // its parameters from its own allocation.
                //
                // A register-to-register hand-off was measured against this one and
                // is not faster here: the walk's regions carry seven to nine
                // parameters, the pool is eight registers, so most edges could not
                // take it anyway — and the walk is now a sixth of what the same
                // loop costs out of machine code, so there is nothing to buy
                // (`docs/perf/BENCH.md` §2.23). One shape, proven by the parity tests,
                // is worth more than a second one nobody measured.
                for (param, _) in &pairs {
                    if !self.written_params.contains(param) {
                        self.written_params.push(*param);
                    }
                }
                // Otherwise the hand-off goes through memory: the arguments are
                // published into the target region's parameter slots and control
                // re-enters at the entry label, so the parameter loads run and the
                // target reads its parameters from its own allocation.
                let spill: Vec<(i32, u8)> = Vec::new();
                let stores: Vec<(i32, Loc, u32)> = pairs
                    .iter()
                    .map(|(param, arg)| (slot(*param), homes[*arg as usize], *arg))
                    .collect();
                // A slot this edge writes may not be one it still has to read: a
                // permutation of the target's parameters would lose a value. That
                // is not a body to guess at.
                let written: Vec<i32> = stores.iter().map(|(d, _, _)| *d).collect();
                if stores
                    .iter()
                    .any(|(_, src, arg)| matches!(src, Loc::Slot) && written.contains(&slot(*arg)))
                {
                    return None;
                }
                let label = self.label();
                self.blocks.push(Block {
                    label,
                    moves: Vec::new(),
                    spill,
                    stores,
                    target: sib.labels[at].1,
                });
                return Some(label);
            }
            // An exit: the caller binds the next region's parameters from slots,
            // so every argument is published before the stub runs. Every allocated
            // value is published, not only the arguments: the caller writes back
            // the plan's defined values, and it reads them from these slots.
            let spill: Vec<(i32, u8)> = spilled.iter().map(|(id, reg)| (slot(*id), *reg)).collect();
            let stub = self.stub(EXIT_EDGE, u64::from(target), 0, 0, Recover::default());
            let label = self.label();
            self.blocks.push(Block {
                label,
                moves: Vec::new(),
                spill,
                stores: Vec::new(),
                target: stub,
            });
            return Some(label);
        }
        if args.is_empty() {
            return Some(here.start);
        }
        let moves: Vec<(Loc, Loc)> = region
            .params
            .iter()
            .copied()
            .zip(args.iter().copied())
            .map(|(param, arg)| (homes[param as usize], homes[arg as usize]))
            .collect();
        // A move with a memory end cannot be resolved register-to-register, so
        // the edge publishes every value into its slot and re-enters through the
        // parameter loads — the same shape J1 had, and correct by construction,
        // because after the spill the parameter loads are the only reader.
        let (moves, spill, target) = if moves
            .iter()
            .all(|(d, s)| matches!(d, Loc::Reg(_)) && matches!(s, Loc::Reg(_)))
        {
            (moves, Vec::new(), here.start)
        } else {
            let spill = spilled.iter().map(|(id, reg)| (slot(*id), *reg)).collect();
            (Vec::new(), spill, here.entry)
        };
        let label = self.label();
        self.blocks.push(Block {
            label,
            moves,
            spill,
            stores: Vec::new(),
            target,
        });
        Some(label)
    }

    fn term(&mut self, here: &Emitting<'_>, sib: &Siblings<'_>) -> Option<()> {
        let region = here.region;
        let homes = &here.alloc.homes[..];
        let spilled = &here.alloc.spilled[..];
        match &region.term {
            Term::Ret => {
                // The caller reads the returned values and the write-backs from
                // the register file, so a return publishes every allocated value.
                for (id, reg) in spilled {
                    self.mov_mem_r(RBX, slot(*id), *reg);
                }
                let exit = self.stub(EXIT_RETURN, 0, 0, 0, Recover::default());
                self.jmp(exit);
            }
            Term::Jmp { target, args } => {
                let to = self.edge(here, *target, args, sib)?;
                self.jmp(to);
            }
            Term::Br {
                cond,
                then_region,
                then_args,
                else_region,
                else_args,
            } => {
                match homes[*cond as usize] {
                    Loc::Reg(r) => self.test_r_r(r, r),
                    Loc::Slot => {
                        self.mov_r_mem(RCX, RBX, slot(*cond));
                        self.test_r_r(RCX, RCX);
                    }
                }
                let then_label = self.edge(here, *then_region, then_args, sib)?;
                let else_label = self.edge(here, *else_region, else_args, sib)?;
                self.jcc(5, then_label); // jne
                self.jmp(else_label);
            }
        }
        Some(())
    }

    fn finish(mut self) -> Option<Program> {
        // Epilogue: publish the step count, restore what the ABI saved, return
        // the exit code the stub wrote.
        let epilogue = self.code.len();
        if self.stack {
            self.add_rsp(8);
        }
        self.mov_mem_r(RBX, STEPS_OFF, R12);
        self.mov_r_mem(RAX, RBX, EXIT_OFF);
        self.pop_r(RBP);
        self.pop_r(R15);
        self.pop_r(R14);
        self.pop_r(R13);
        self.pop_r(R12);
        self.pop_r(RBX);
        self.ret();
        // Edges left over: `compile_chain` drains them next to the body that made
        // them; the single-region path pushes one and leaves it here.
        if !self.emit_blocks() {
            return None;
        }
        // Stubs.
        for i in 0..self.stubs.len() {
            let at = self.code.len();
            let label = self.stubs[i].label;
            self.labels[label] = Some(at);
            let (kind, target, trap, value) = (
                self.stubs[i].kind,
                self.stubs[i].target,
                self.stubs[i].trap,
                self.stubs[i].value,
            );
            // A trap stub publishes the values the machine code had, so `machine.rs`
            // can rebuild the interpreter's trap from them.
            let recover = self.stubs[i].recover.clone();
            if let Some((id, reg, other, undo)) = recover.undo {
                // A work register: `rcx` never holds a value of its own here.
                self.mov_r_r(RCX, reg);
                match undo {
                    Undo::Sub => self.sub_r_r(RCX, other),
                    Undo::Add => self.add_r_r(RCX, other),
                }
                self.mov_mem_r(RBX, slot(id), RCX);
            }
            for (id, reg) in recover.publish.clone() {
                self.mov_mem_r(RBX, slot(id), reg);
            }
            // `exit` is not set for TRAP/RETURN/EDGE alike: the code writes the
            // kind, and the trap stub also writes which guard fired.
            self.mov_mem_imm32(RBX, EXIT_OFF, kind as i32);
            if trap != 0 {
                self.mov_mem_imm32(RBX, TRAP_OFF, trap as i32);
                self.mov_mem_imm32(RBX, VALUE_OFF, value as i32);
            }
            if target != 0 {
                self.mov_mem_imm32(RBX, TARGET_OFF, target as i32);
            }
            self.jmp_abs(epilogue);
        }
        // Unwinds out of compiled calls: the child's exit is handed up one frame.
        for i in 0..self.propagations.len() {
            let at = self.code.len();
            let label = self.propagations[i].label;
            self.labels[label] = Some(at);
            let saved = self.propagations[i].saved.clone();
            let pad = self.propagations[i].pad;
            self.mov_r_mem(R12, RBP, STEPS_OFF);
            for r in saved.iter().rev() {
                self.pop_r(*r);
            }
            if pad {
                self.add_rsp(8);
            }
            // The child's exit is this frame's exit, down to the operation that
            // trapped: the VM rebuilds one trap from one place.
            for off in [
                EXIT_OFF, TARGET_OFF, TRAP_OFF, VALUE_OFF, FROM_OFF, BODY_OFF,
            ] {
                self.mov_r_mem(RAX, RBP, off);
                self.mov_mem_r(RBX, off, RAX);
            }
            // `child` names the pooled frame the trap came out of, as an offset
            // from the start of the pool — the VM owns the pool and reads it as an
            // index. A child that unwound from a grandchild already wrote that
            // one's offset, which is relative to the same pool.
            self.mov_r_mem(RAX, RBP, CHILD_OFF);
            self.mov_r_imm64(RCX, NO_CHILD as u64);
            self.cmp_r_r(RAX, RCX);
            let named = self.label();
            self.jcc(5, named); // jne: a deeper frame is already named
            self.mov_r_r(RAX, RBP);
            self.mov_r_mem(RCX, RBX, FRAME_BASE_OFF);
            self.sub_r_r(RAX, RCX);
            self.labels[named] = Some(self.code.len());
            self.mov_mem_r(RBX, CHILD_OFF, RAX);
            self.jmp_abs(epilogue);
        }
        // Slow paths of inlined operations: an ordinary call out to the
        // interpreter, then back into the body. Out of line, so the fast path is
        // a compare and a branch.
        for i in 0..self.calls.len() {
            let at = self.code.len();
            self.labels[self.calls[i].label] = Some(at);
            let cont = self.calls[i].cont;
            let token = self.calls[i].token;
            let trap = self.calls[i].trap;
            let spill = self.calls[i].spill.clone();
            let saved = self.calls[i].saved.clone();
            for (id, reg) in spill {
                self.mov_mem_r(RBX, slot(id), reg);
            }
            let pad = saved.len() % 2 == 1;
            if pad {
                self.sub_rsp(8);
            }
            for r in &saved {
                self.push_r(*r);
            }
            self.mov_mem_r(RBX, STEPS_OFF, R12);
            self.mov_r_mem(RDI, RBX, CTX_OFF);
            self.mov_r_imm32(RSI, token);
            self.mov_r_r(rdx_reg(), RBX);
            self.call_mem(RBX, CALL_OFF);
            for r in saved.iter().rev() {
                self.pop_r(*r);
            }
            if pad {
                self.add_rsp(8);
            }
            self.mov_r_mem(R12, RBX, STEPS_OFF);
            self.test_r_r(RAX, RAX);
            self.jcc(5, trap); // jne: the callee trapped
            self.jmp(cont);
        }
        self.patch();
        let code = Executable::new(&self.code).ok()?;
        Some(Program {
            code,
            exits: true,
            written_params: self.written_params,
        })
    }

    /// Emit the pending edge blocks where they stand: right after the region that
    /// made them.
    ///
    /// Not at the end of the buffer, which is where they used to go. A body of a
    /// walk is a dozen small regions; every edge was a jump to the end of the code,
    /// a jump back to a region in the middle, and the same again next iteration —
    /// two taken branches and two runs through ~12 KB of instruction cache per
    /// edge, per element. Emitted in place, an edge falls through into the region
    /// after it and the loop reads as the loop it is.
    fn emit_blocks(&mut self) -> bool {
        let blocks = std::mem::take(&mut self.blocks);
        for block in blocks {
            let at = self.code.len();
            self.labels[block.label] = Some(at);
            for (disp, reg) in block.spill {
                self.mov_mem_r(RBX, disp, reg);
            }
            // An in-chain hand-off: the arguments into the target's parameter
            // slots. A source in memory goes through the scratch register.
            for (disp, loc, src) in block.stores {
                match loc {
                    Loc::Reg(r) => self.mov_mem_r(RBX, disp, r),
                    Loc::Slot => {
                        self.mov_r_mem(SCRATCH, RBX, slot(src));
                        self.mov_mem_r(RBX, disp, SCRATCH);
                    }
                }
            }
            if !self.emit_moves(&block.moves) {
                // A cycle of register moves that the scratch registers could not
                // resolve: the region is interpreted instead of guessed at.
                return false;
            }
            // `target` is a *label*, not an offset: resolving it here and jumping
            // to the resolved number was the bug that sent the loop to address -5
            // (before the buffer) and overflowed the stack.
            self.jmp(block.target);
        }
        true
    }

    /// Move the arguments of a loop edge into the parameters.
    ///
    /// Register-to-register moves are a parallel assignment, so a move may not
    /// clobber a source another pending move still needs. Emit the moves whose
    /// destination nothing else reads; when none is left, the remainder is a cycle
    /// and one source is parked in a scratch register (`rbp`, then `rax`/`rdx`/`rcx`,
    /// which hold nothing between two instructions). Only register moves get here:
    /// an edge with a memory end re-enters through the parameter loads instead.
    fn emit_moves(&mut self, moves: &[(Loc, Loc)]) -> bool {
        let mut pending: Vec<(u8, u8)> = Vec::new();
        for (dst, src) in moves {
            if let (Loc::Reg(d), Loc::Reg(s)) = (dst, src) {
                if d != s {
                    pending.push((*d, *s));
                }
            }
        }
        let mut scratch: Vec<u8> = vec![SCRATCH, RAX, RDX, RCX];
        while !pending.is_empty() {
            let ready = pending
                .iter()
                .position(|(d, _)| !pending.iter().any(|(_, src)| src == d));
            match ready {
                Some(at) => {
                    let (d, src) = pending.remove(at);
                    self.mov_r_r(d, src);
                }
                None => {
                    let Some(park) = scratch.pop() else {
                        // More cycles than scratch registers: refuse the region
                        // rather than emit a move that loses a value.
                        return false;
                    };
                    let src = pending[0].1;
                    self.mov_r_r(park, src);
                    for (_, s) in pending.iter_mut() {
                        if *s == src {
                            *s = park;
                        }
                    }
                }
            }
        }
        true
    }

    fn stub(&mut self, kind: u32, target: u64, trap: u64, value: u64, recover: Recover) -> usize {
        let label = self.label();
        self.stubs.push(Stub {
            label,
            kind: u64::from(kind),
            target,
            trap,
            value,
            recover,
        });
        label
    }

    fn patch(&mut self) {
        for fixup in &self.fixups {
            let Some(at) = self.labels[fixup.label] else {
                continue;
            };
            let next = fixup.at + 4;
            let rel = (at as isize - next as isize) as i32;
            self.code[fixup.at..fixup.at + 4].copy_from_slice(&rel.to_le_bytes());
        }
    }

    // --- primitive encodings ------------------------------------------------

    fn rex(&mut self, w: bool, r: u8, b: u8) {
        let rex = 0x40 | ((w as u8) << 3) | (((r >> 3) & 1) << 2) | ((b >> 3) & 1);
        if rex != 0x40 {
            self.code.push(rex);
        }
    }

    fn push_r(&mut self, r: u8) {
        if r >= 8 {
            self.code.push(0x41);
        }
        self.code.push(0x50 + (r & 7));
    }

    fn pop_r(&mut self, r: u8) {
        if r >= 8 {
            self.code.push(0x41);
        }
        self.code.push(0x58 + (r & 7));
    }

    fn mov_r_imm64(&mut self, r: u8, imm: u64) {
        self.rex(true, r, r);
        self.code.push(0xB8 + (r & 7));
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    fn sub_rsp(&mut self, n: i32) {
        self.rex(true, 0, 4);
        self.code.push(0x83);
        self.code.push(0xEC);
        self.code.push(n as u8);
    }

    fn add_rsp(&mut self, n: i32) {
        self.rex(true, 0, 4);
        self.code.push(0x83);
        self.code.push(0xC4);
        self.code.push(n as u8);
    }

    /// `lea dst, [base + disp]`: the address of a frame's header, without touching
    /// the frame.
    fn lea_r_mem(&mut self, dst: u8, base: u8, disp: i32) {
        self.rex(true, dst, base);
        self.code.push(0x8D);
        self.code.push(0x80 | ((dst & 7) << 3) | (base & 7));
        self.code.extend_from_slice(&disp.to_le_bytes());
    }

    /// `rep movsq`: copy `rcx` words from `[rsi]` to `[rdi]` and advance both. One
    /// instruction for the header a child frame inherits, and the encoder for it
    /// is four bytes that `Program`'s own tests exercise.
    fn rep_movsq(&mut self) {
        self.code.extend_from_slice(&[0xF3, 0x48, 0xA5]);
    }

    /// `call r`: into another compiled body, at an address this crate was given.
    fn call_r(&mut self, r: u8) {
        self.rex(false, 0, r);
        self.code.push(0xFF);
        self.code.push(0xD0 | (r & 7));
    }

    fn call_mem(&mut self, base: u8, disp: i32) {
        self.rex(false, 0, base);
        self.code.push(0xFF);
        self.code.push(0x80 | (2 << 3) | (base & 7));
        self.code.extend_from_slice(&disp.to_le_bytes());
    }

    fn mov_r_imm32(&mut self, r: u8, imm: u32) {
        // No REX.W: a 32-bit write zero-extends into the 64-bit register, which is
        // the same value for an immediate that fits in 32 bits.
        self.rex(false, 0, r);
        self.code.push(0xB8 + (r & 7));
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    fn mov_r_r(&mut self, dst: u8, src: u8) {
        self.rex(true, src, dst);
        self.code.push(0x89);
        self.code.push(0xC0 | ((src & 7) << 3) | (dst & 7));
    }

    fn mov_r_mem(&mut self, dst: u8, base: u8, disp: i32) {
        self.rex(true, dst, base);
        self.code.push(0x8B);
        self.code.push(0x80 | ((dst & 7) << 3) | (base & 7));
        self.code.extend_from_slice(&disp.to_le_bytes());
    }

    fn mov_mem_r(&mut self, base: u8, disp: i32, src: u8) {
        self.rex(true, src, base);
        self.code.push(0x89);
        self.code.push(0x80 | ((src & 7) << 3) | (base & 7));
        self.code.extend_from_slice(&disp.to_le_bytes());
    }

    fn mov_mem_imm32(&mut self, base: u8, disp: i32, imm: i32) {
        self.rex(true, 0, base);
        self.code.push(0xC7);
        self.code.push(0x80 | (base & 7));
        self.code.extend_from_slice(&disp.to_le_bytes());
        self.code.extend_from_slice(&imm.to_le_bytes());
    }

    fn add_r_r(&mut self, dst: u8, src: u8) {
        self.rex(true, src, dst);
        self.code.push(0x01);
        self.code.push(0xC0 | ((src & 7) << 3) | (dst & 7));
    }

    fn sub_r_r(&mut self, dst: u8, src: u8) {
        self.rex(true, src, dst);
        self.code.push(0x29);
        self.code.push(0xC0 | ((src & 7) << 3) | (dst & 7));
    }

    fn and_r_r(&mut self, dst: u8, src: u8) {
        self.rex(true, src, dst);
        self.code.push(0x21);
        self.code.push(0xC0 | ((src & 7) << 3) | (dst & 7));
    }

    fn or_r_r(&mut self, dst: u8, src: u8) {
        self.rex(true, src, dst);
        self.code.push(0x09);
        self.code.push(0xC0 | ((src & 7) << 3) | (dst & 7));
    }

    fn xor_r_r(&mut self, dst: u8, src: u8) {
        self.rex(true, src, dst);
        self.code.push(0x31);
        self.code.push(0xC0 | ((src & 7) << 3) | (dst & 7));
    }

    /// `shl dst, imm8` (`REX.W C1 /4 ib`). Used to turn an element index into a
    /// byte offset; there is no `lea`, and adding a scale to an address is not
    /// what this encoder does.
    fn shl_r_imm(&mut self, dst: u8, imm: u8) {
        self.rex(true, 0, dst);
        self.code.push(0xC1);
        self.code.push(0xE0 | (dst & 7));
        self.code.push(imm);
    }

    /// `shl dst, cl` (`D3 /4`): the count comes from `rcx`, which is what the
    /// shift instruction reads.
    fn shl_r_cl(&mut self, dst: u8) {
        self.rex(true, 0, dst);
        self.code.push(0xD3);
        self.code.push(0xE0 | (dst & 7));
    }

    /// `shr dst, cl` (`D3 /5`), logical: the lanes are unsigned.
    fn shr_r_cl(&mut self, dst: u8) {
        self.rex(true, 0, dst);
        self.code.push(0xD3);
        self.code.push(0xE8 | (dst & 7));
    }

    /// `sbb dst, src` (`19 /r`): `dst - src - CF`. Used as `sbb rdx, rdx`, which
    /// turns the carry flag into a mask (`-(CF)`).
    fn sbb_r_r(&mut self, dst: u8, src: u8) {
        self.rex(true, src, dst);
        self.code.push(0x19);
        self.code.push(0xC0 | ((src & 7) << 3) | (dst & 7));
    }

    fn imul_r_r(&mut self, dst: u8, src: u8) {
        self.rex(true, dst, src);
        self.code.push(0x0F);
        self.code.push(0xAF);
        self.code.push(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    fn mul_r(&mut self, src: u8) {
        self.rex(true, 0, src);
        self.code.push(0xF7);
        self.code.push(0xC0 | (4 << 3) | (src & 7));
    }

    /// `div src`: rdx:rax / src, quotient in rax, remainder in rdx (`F7 /6`).
    fn div_r(&mut self, src: u8) {
        self.rex(true, 0, src);
        self.code.push(0xF7);
        self.code.push(0xC0 | (6 << 3) | (src & 7));
    }

    /// `cmp dst, k` where `dst` already holds the left operand.
    ///
    /// `cmp r/m64, imm32` sign-extends the literal, so a value above `i32::MAX`
    /// would compare against a negative number; those go through `rdx` instead,
    /// which is a work register and free here.
    fn cmp_r_r_imm(&mut self, dst: u8, src: u8, k: u64) {
        if dst != src {
            self.mov_r_r(dst, src);
        }
        if k <= i32::MAX as u64 {
            // REX.W 81 /7 id
            let rex = 0x48 | u8::from(dst >= 8);
            self.code.push(rex);
            self.code.push(0x81);
            self.code.push(0xF8 | (dst & 7));
            self.code.extend_from_slice(&(k as i32).to_le_bytes());
        } else {
            self.mov_r_imm64(RDX, k);
            self.cmp_r_r(dst, RDX);
        }
    }

    fn cmp_r_r(&mut self, a: u8, b: u8) {
        self.rex(true, b, a);
        self.code.push(0x39);
        self.code.push(0xC0 | ((b & 7) << 3) | (a & 7));
    }

    fn test_r_r(&mut self, a: u8, b: u8) {
        self.rex(true, b, a);
        self.code.push(0x85);
        self.code.push(0xC0 | ((b & 7) << 3) | (a & 7));
    }

    fn inc_r(&mut self, r: u8) {
        self.rex(true, 0, r);
        self.code.push(0xFF);
        self.code.push(0xC0 | (r & 7));
    }

    fn setcc_r(&mut self, cc: u8, r: u8) {
        self.rex(false, 0, r);
        self.code.push(0x0F);
        self.code.push(0x90 + cc);
        self.code.push(0xC0 | (r & 7));
    }

    fn movzx_r_r8(&mut self, dst: u8, src: u8) {
        self.rex(true, dst, src);
        self.code.push(0x0F);
        self.code.push(0xB6);
        self.code.push(0xC0 | ((dst & 7) << 3) | (src & 7));
    }

    fn jcc(&mut self, cc: u8, label: usize) {
        self.code.push(0x0F);
        self.code.push(0x80 + cc);
        self.fixups.push(Fixup {
            at: self.code.len(),
            label,
        });
        self.code.extend_from_slice(&0i32.to_le_bytes());
    }

    fn jmp(&mut self, label: usize) {
        self.code.push(0xE9);
        self.fixups.push(Fixup {
            at: self.code.len(),
            label,
        });
        self.code.extend_from_slice(&0i32.to_le_bytes());
    }

    fn jmp_abs(&mut self, at: usize) {
        let next = self.code.len() + 5;
        let rel = (at as isize - next as isize) as i32;
        self.code.push(0xE9);
        self.code.extend_from_slice(&rel.to_le_bytes());
    }

    fn ret(&mut self) {
        self.code.push(0xC3);
    }
}

// ---------------------------------------------------------------------------
// Executable memory
// ---------------------------------------------------------------------------

/// A block of executable memory: `mmap(PROT_READ|PROT_WRITE)`, `mprotect` to
/// execute it, and never both at once.
struct Executable {
    ptr: *mut u8,
    len: usize,
}

#[cfg(unix)]
mod sys {
    use std::os::raw::{c_int, c_void};

    pub const PROT_READ: c_int = 1;
    pub const PROT_WRITE: c_int = 2;
    pub const PROT_EXEC: c_int = 4;
    pub const MAP_PRIVATE: c_int = 2;
    pub const MAP_ANONYMOUS: c_int = 0x20;

    extern "C" {
        pub fn mmap(
            addr: *mut c_void,
            len: usize,
            prot: c_int,
            flags: c_int,
            fd: c_int,
            off: i64,
        ) -> *mut c_void;
        pub fn mprotect(addr: *mut c_void, len: usize, prot: c_int) -> c_int;
        pub fn munmap(addr: *mut c_void, len: usize) -> c_int;
    }
}

impl Executable {
    fn new(code: &[u8]) -> Result<Executable, ()> {
        #[cfg(unix)]
        {
            let page = 4096usize;
            let len = code.len().div_ceil(page) * page;
            let ptr = unsafe {
                sys::mmap(
                    std::ptr::null_mut(),
                    len,
                    sys::PROT_READ | sys::PROT_WRITE,
                    sys::MAP_PRIVATE | sys::MAP_ANONYMOUS,
                    -1,
                    0,
                )
            };
            if ptr == usize::MAX as *mut std::os::raw::c_void || ptr.is_null() {
                return Err(());
            }
            let ptr = ptr as *mut u8;
            unsafe {
                std::ptr::copy_nonoverlapping(code.as_ptr(), ptr, code.len());
                // W^X: writable until here, executable from here, never both.
                if sys::mprotect(
                    ptr as *mut std::os::raw::c_void,
                    len,
                    sys::PROT_READ | sys::PROT_EXEC,
                ) != 0
                {
                    sys::munmap(ptr as *mut std::os::raw::c_void, len);
                    return Err(());
                }
            }
            Ok(Executable { ptr, len })
        }
        #[cfg(not(unix))]
        {
            let _ = code;
            Err(())
        }
    }

    /// The entry point. The signature is the ABI of [`Program::run`]: the state
    /// pointer in, the exit code out.
    unsafe fn entry(&self) -> extern "C" fn(*mut JitState) -> u32 {
        // SAFETY: `self.ptr` is a page-aligned mapping filled with code emitted
        // for exactly this signature, made executable in `new` and never written
        // again.
        unsafe { std::mem::transmute::<*mut u8, extern "C" fn(*mut JitState) -> u32>(self.ptr) }
    }
}

impl Drop for Executable {
    fn drop(&mut self) {
        #[cfg(unix)]
        unsafe {
            sys::munmap(self.ptr as *mut std::os::raw::c_void, self.len);
        }
    }
}

// A guard for the unsafe above: the memory it hands out is only ever executed,
// never written after `Executable::new` returns, and it is unmapped on drop.
unsafe impl Send for Executable {}

#[cfg(test)]
mod tests {
    use super::*;

    /// The Rust function each comparison and each arithmetic operation is
    /// checked against: the same table shape `docs/perf/JIT.md` §7 asks for, written
    /// as aliases so the tables stay readable.
    type PredFn = fn(u64, u64) -> bool;
    type BinFn = fn(u64, u64) -> Option<u64>;

    fn state() -> Box<JitState> {
        let mut s = Box::new(JitState {
            regs: [0; MAX_REGS],
            steps: 0,
            // Finite on purpose: a region whose jump back to its entry is
            // mispatched loops forever, and an unbounded budget turns that bug
            // into a hung test suite instead of a failed assertion. Every test
            // below executes fewer than a thousand steps, and the budget test
            // sets its own.
            budget: 1_000_000,
            exit: 0,
            target: 0,
            trap: 0,
            value: 0,
            ctx: std::ptr::null_mut(),
            call: 0,
            from: 0,
            arena: 0,
            arena_last: 0,
            frame_base: 0,
            frame_cur: 0,
            frame_cap: 0,
            depth: 0,
            depth_limit: 0,
            body: 0,
            entries: 0,
            child: NO_CHILD,
        });
        s.regs[0] = 7;
        s.regs[1] = 5;
        s
    }

    /// The same state with a vector object and a packed element block reachable
    /// through `arena`: the arena `sync_arena` would publish, laid out the way
    /// `vecbuf` lays a vector out (`{len, cap, data, elem_size, kind}` and eight
    /// bytes per lane). The buffer must outlive the state, so the test holds it
    /// and the caller keeps the `Vec` alive until the program has run.
    fn state_with_lanes(arena: &mut [u8]) -> Box<JitState> {
        let mut s = state();
        s.arena = arena.as_ptr() as usize;
        s.arena_last = s.arena + arena.len() - 8;
        s
    }

    /// Lay a three-element packed vector out at arena offset `object` and return
    /// the handle. `data` is where the element block goes.
    fn put_lanes(arena: &mut [u8], object: u32, data: u32, lanes: &[u64]) {
        let object = object as usize;
        arena[object..object + 8].copy_from_slice(&(lanes.len() as u64).to_le_bytes());
        arena[object + 8..object + 16].copy_from_slice(&(lanes.len() as u64).to_le_bytes());
        arena[object + 16..object + 24].copy_from_slice(&u64::from(data).to_le_bytes());
        arena[object + 24..object + 32].copy_from_slice(&8u64.to_le_bytes());
        for (i, lane) in lanes.iter().enumerate() {
            let at = data as usize + i * 8;
            arena[at..at + 8].copy_from_slice(&lane.to_le_bytes());
        }
    }

    /// Something a callback can do that a register cannot survive: a real call
    /// with its own locals and loop. The point is not the arithmetic.
    #[inline(never)]
    fn noisy(seed: u64) -> u64 {
        let mut acc = seed;
        for i in 0..64u64 {
            acc = acc.wrapping_mul(i | 1).wrapping_add(i);
        }
        acc
    }

    /// An element read is one load: `regs[3] = lanes[1]`, with the arena's
    /// address taken from the state at the access — not held in a register across
    /// a call, which a `push` would invalidate.
    #[test]
    fn an_inline_element_read_loads_the_lane() {
        // object at 64, element block at 128: the arena the VM would publish.
        let mut arena = vec![0u8; 512];
        put_lanes(&mut arena, 64, 128, &[11, 22, 33]);
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![
                Op::VecLen { dst: 2, vec: 0 },
                Op::VecAt {
                    dst: 3,
                    vec: 0,
                    index: 1,
                },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a lane read compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64; // the handle
        s.regs[1] = 1; // the index
        assert_eq!(program.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[3], 22, "the lane at `data + 1 * 8`");
        assert_eq!(s.steps, 2, "two instructions, two steps");
        // The length is the object's first word. A value that dies before the
        // terminator is not published (the caller reads the returned values, not
        // every slot), so the length is checked on its own.
        let only = Region {
            id: 1,
            params: vec![0],
            ops: vec![Op::VecLen { dst: 1, vec: 0 }],
            term: Term::Ret,
        };
        let program = Program::compile(&only).expect("a length read compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64;
        assert_eq!(program.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[1], 3, "three elements");
    }

    /// A push with room in the block is a store and an increment, in the body:
    /// the callback is never reached.
    #[test]
    fn an_inline_push_writes_the_lane_and_bumps_the_length() {
        let mut arena = vec![0u8; 512];
        // Three lanes of room, two of them used.
        put_lanes(&mut arena, 64, 128, &[11, 22, 0]);
        let object = 64usize;
        arena[object..object + 8].copy_from_slice(&2u64.to_le_bytes()); // len = 2
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::VecPush {
                vec: 0,
                value: 1,
                site: 0,
            }],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a push compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64;
        s.regs[1] = 44;
        let mut calls = 0;
        let mut call = |_: &mut JitState, _: u32| {
            calls += 1;
            0u64
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_RETURN);
        assert_eq!(calls, 0, "the block had room: no call");
        assert_eq!(s.regs[0], 64, "the handle is not a value of the push");
        let len = u64::from_le_bytes(arena[object..object + 8].try_into().unwrap());
        assert_eq!(len, 3, "the length moved");
        let lane = u64::from_le_bytes(arena[128 + 2 * 8..128 + 3 * 8].try_into().unwrap());
        assert_eq!(lane, 44, "the lane went where the length pointed");
    }

    /// A full block leaves for the runtime: the slow path publishes the handle
    /// and the value, calls the VM, and jumps back into the body — the operation
    /// after the push runs, and it sees what it would have seen.
    #[test]
    fn a_full_vector_calls_out_and_comes_back() {
        let mut arena = vec![0u8; 512];
        put_lanes(&mut arena, 64, 128, &[11, 22]); // len = cap = 2
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![
                Op::VecPush {
                    vec: 0,
                    value: 1,
                    site: 0,
                },
                Op::BinK {
                    dst: 2,
                    a: 1,
                    k: 1,
                    kind: BinKind::AddWrap,
                },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a push compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64;
        s.regs[1] = 44;
        let mut seen: Vec<(u32, u64, u64)> = Vec::new();
        let mut call = |state: &mut JitState, token: u32| {
            // The slow path publishes its arguments into their slots, which is
            // where the interpreter's own call path reads them.
            seen.push((token, state.regs[0], state.regs[1]));
            0u64
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_RETURN);
        assert_eq!(seen, vec![(0, 64, 44)], "the site and both arguments");
        assert_eq!(s.regs[2], 45, "the operation after the push still ran");
        let len = u64::from_le_bytes(arena[64..72].try_into().unwrap());
        assert_eq!(len, 2, "the runtime owns the growth: nothing was stored");
    }

    /// An element write is one store: `lanes[1] = 44`, with the bound taken from
    /// the object's own length and the callback never reached.
    #[test]
    fn an_inline_element_write_stores_the_lane() {
        // object at 64, element block at 128, three lanes live.
        let mut arena = vec![0u8; 512];
        put_lanes(&mut arena, 64, 128, &[11, 22, 33]);
        let region = Region {
            id: 1,
            params: vec![0, 1, 2],
            ops: vec![Op::VecSet {
                vec: 0,
                index: 1,
                value: 2,
                site: 0,
            }],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("an element write compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64; // the handle
        s.regs[1] = 1; // the index
        s.regs[2] = 44; // the lane
        let mut calls = 0;
        let mut call = |_: &mut JitState, _: u32| {
            calls += 1;
            0u64
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_RETURN);
        assert_eq!(calls, 0, "the index was inside the length: no call");
        let lane = |arena: &[u8], i: usize| {
            u64::from_le_bytes(arena[128 + i * 8..128 + i * 8 + 8].try_into().unwrap())
        };
        assert_eq!(lane(&arena, 0), 11, "the neighbours are untouched");
        assert_eq!(lane(&arena, 1), 44, "the lane at `data + 1 * 8`");
        assert_eq!(lane(&arena, 2), 33);
        // The length is the runtime's: a store is not a push.
        assert_eq!(
            u64::from_le_bytes(arena[64..72].try_into().unwrap()),
            3,
            "the length did not move"
        );
    }

    /// An index past the length leaves for the runtime — which is where the trap
    /// comes from — and the operation after the write still runs.
    #[test]
    fn an_element_write_past_the_length_calls_out() {
        let mut arena = vec![0u8; 512];
        put_lanes(&mut arena, 64, 128, &[11, 22, 33]);
        let region = Region {
            id: 1,
            params: vec![0, 1, 2],
            ops: vec![
                Op::VecSet {
                    vec: 0,
                    index: 1,
                    value: 2,
                    site: 7,
                },
                Op::BinK {
                    dst: 3,
                    a: 2,
                    k: 1,
                    kind: BinKind::AddWrap,
                },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("an element write compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64;
        s.regs[1] = 3; // == len: not a live element
        s.regs[2] = 44;
        let mut seen: Vec<(u32, u64, u64, u64)> = Vec::new();
        let mut call = |state: &mut JitState, token: u32| {
            // The slow path publishes the handle, the index and the lane, which is
            // where the interpreter's own call path reads them.
            seen.push((token, state.regs[0], state.regs[1], state.regs[2]));
            0u64
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_RETURN);
        assert_eq!(
            seen,
            vec![(7, 64, 3, 44)],
            "the site and all three arguments"
        );
        assert_eq!(s.regs[3], 45, "the operation after the write still ran");
        assert_eq!(
            u64::from_le_bytes(arena[128 + 3 * 8..128 + 4 * 8].try_into().unwrap()),
            0,
            "nothing was stored past the length"
        );
    }

    /// The registers a call saves are the ones occupied **at the call**, not the
    /// ones published at the return. The two differ whenever a value dies between
    /// the call and the terminator, and a callback is `extern "C"`: an unsaved
    /// register is a corrupted value, not a slow one.
    ///
    /// The pool takes `r15`, `r14` (callee-saved) and then `r11` (caller-saved),
    /// so two parameters and one temporary put the temporary in `r11` — exactly
    /// the case this test pins.
    #[test]
    fn a_call_saves_the_registers_that_hold_a_value_at_it() {
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![
                Op::Const { dst: 2, v: 7 },
                Op::VecPush {
                    vec: 0,
                    value: 1,
                    site: 0,
                },
                Op::BinK {
                    dst: 3,
                    a: 2,
                    k: 1,
                    kind: BinKind::AddWrap,
                },
            ],
            term: Term::Ret,
        };
        let alloc = allocate(&region, false);
        let Loc::Reg(temp) = alloc.homes[2] else {
            panic!("the temporary has a register");
        };
        assert!(is_caller_saved(temp), "and the pool gave it r11");
        assert!(
            !alloc.spilled.iter().any(|(id, _)| *id == 2),
            "the temporary dies before the terminator, so a return does not publish it"
        );
        assert!(
            alloc.saved_at(1).contains(&temp),
            "the call at the push saves it anyway: {:?}",
            alloc.spans
        );
        // A call at an op that no register covers saves nothing: the interval is
        // per value, so a region of arithmetic has no work to do at a call.
        assert!(
            alloc
                .saved_at(region.ops.len())
                .iter()
                .all(|r| is_caller_saved(*r)),
            "the saved set is caller-saved registers only"
        );
    }

    /// The same shape, run: the answer is the one the interpreter gives, with a
    /// callback that really is a call.
    #[test]
    fn a_value_living_across_the_slow_path_survives_it() {
        let mut arena = vec![0u8; 512];
        put_lanes(&mut arena, 64, 128, &[11, 22]); // full
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![
                Op::Const { dst: 2, v: 7 },
                Op::VecPush {
                    vec: 0,
                    value: 1,
                    site: 0,
                },
                Op::BinK {
                    dst: 3,
                    a: 2,
                    k: 1,
                    kind: BinKind::AddWrap,
                },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a push compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64;
        s.regs[1] = 44;
        // A callback is a real call: it may clobber every caller-saved register,
        // and that is what this test is about. `noisy` is not inlined, so the
        // registers this closure uses are the ones the ABI lets it destroy.
        let mut call = |state: &mut JitState, _: u32| {
            noisy(state.regs[1]);
            0u64
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_RETURN);
        assert_eq!(s.regs[3], 8, "7 + 1, from the value that lived across it");
    }

    /// The bound is the object's own length, and a read past it leaves for the
    /// trap stub with its operands published — the VM rebuilds the interpreter's
    /// `OutOfBounds` from them, so the machine code reports no length of its own.
    #[test]
    fn an_element_read_past_the_end_traps_and_publishes_its_operands() {
        let mut arena = vec![0u8; 512];
        put_lanes(&mut arena, 64, 128, &[11, 22, 33]);
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::VecAt {
                dst: 2,
                vec: 0,
                index: 1,
            }],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a lane read compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64;
        s.regs[1] = 3; // one past the last lane
        assert_eq!(program.run(&mut s), EXIT_TRAP);
        assert_eq!(s.trap, TRAP_VEC_RANGE);
        assert_eq!(s.value, 0, "the op that trapped");
        assert_eq!(s.regs[0], 64, "the handle, published for the re-run");
        assert_eq!(s.regs[1], 3, "the index, published for the re-run");
        assert_eq!(s.regs[2], 0, "a refused read writes nothing");
    }

    /// A handle that is not a live vector cannot make the code read outside the
    /// arena: the address check catches it and leaves for the same stub, so the VM
    /// answers with the runtime's own trap instead of a value from nowhere.
    #[test]
    fn a_lane_read_outside_the_arena_traps() {
        let mut arena = vec![0u8; 512];
        // A length of three and a data block one byte from the end: the third
        // lane would end past the arena.
        put_lanes(&mut arena, 64, 128, &[11, 22, 33]);
        let object = 64usize;
        arena[object + 16..object + 24].copy_from_slice(&504u64.to_le_bytes());
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::VecAt {
                dst: 2,
                vec: 0,
                index: 1,
            }],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a lane read compiles");
        let mut s = state_with_lanes(&mut arena);
        s.regs[0] = 64;
        s.regs[1] = 1; // inside the length, outside the arena
        assert_eq!(program.run(&mut s), EXIT_TRAP);
        assert_eq!(s.trap, TRAP_VEC_RANGE);
        assert_eq!(s.regs[2], 0, "nothing was loaded");
    }

    /// The arena's address is read at every element, not cached in a register:
    /// the VM rewrites it after each callback because a `push` grows the buffer,
    /// and a region that kept the old address would read a buffer that moved.
    #[test]
    fn a_second_run_uses_the_arena_address_the_state_now_holds() {
        let mut first = vec![0u8; 512];
        put_lanes(&mut first, 64, 128, &[1, 2, 3]);
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::VecAt {
                dst: 2,
                vec: 0,
                index: 1,
            }],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a lane read compiles");
        let mut s = state_with_lanes(&mut first);
        s.regs[0] = 64;
        s.regs[1] = 1;
        assert_eq!(program.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[2], 2);
        // The same handle, a different buffer: what a growth looks like from the
        // state's side.
        let mut second = vec![0u8; 512];
        put_lanes(&mut second, 64, 128, &[4, 5, 6]);
        s.arena = second.as_ptr() as usize;
        s.arena_last = s.arena + second.len() - 8;
        assert_eq!(program.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[2], 5, "the lane in the buffer the state names now");
    }

    /// The second frame ABI, end to end: one compiled body calls another, both
    /// run in machine code, and the result comes back in a lane of the caller's
    /// frame (`docs/perf/JIT.md` §6, J5).
    ///
    /// Three things are asserted, and the third is the one that matters: the
    /// answer, the step count (one instruction, one step, in both frames — the
    /// simulation argument needs no exception for a call), and that the pool was
    /// handed back exactly as it was taken.
    #[test]
    fn a_compiled_body_calls_another_in_machine_code() {
        let callee = Program::compile(&Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::Bin {
                dst: 2,
                a: 0,
                b: 1,
                kind: BinKind::AddWrap,
            }],
            term: Term::Ret,
        })
        .expect("the callee compiles");
        let caller = Program::compile(&Region {
            id: 2,
            params: vec![0, 1],
            ops: vec![Op::FnCall {
                dst: 3,
                callee: 0,
                argc: 2,
                args: [0, 1, 0, 0, 0, 0, 0, 0],
                params: [0, 1, 0, 0, 0, 0, 0, 0],
                ret: 2,
                body: 9,
            }],
            term: Term::Ret,
        })
        .expect("the caller compiles");
        // The pool the VM owns: four frames, and the caller is outside it.
        let pool: Vec<JitState> = (0..4).map(|_| JitState::default()).collect();
        let mut entries = vec![callee.entry()];
        let mut s = JitState {
            frame_base: pool.as_ptr() as usize,
            frame_cap: 4 * FRAME_BYTES,
            depth_limit: 4,
            body: 1,
            entries: entries.as_mut_ptr() as usize,
            ..Default::default()
        };
        s.regs[0] = 20;
        s.regs[1] = 22;
        assert_eq!(caller.run(&mut s), EXIT_RETURN);
        assert_eq!(
            s.regs[3], 42,
            "the callee's answer, back in the caller's lane"
        );
        assert_eq!(s.steps, 2, "one instruction in each frame, one step each");
        // The child ran at depth one; the caller's own depth is where it was, or a
        // body that returns would leave the count one higher each time and the
        // limit would arrive early.
        assert_eq!(s.depth, 0, "the depth came back with the frame");
        assert_eq!(s.frame_cur, 0, "the frame went back to the pool");
        assert_eq!(pool[0].exit, 0);
    }

    /// A call out of a frame that is itself a machine frame: the pool hands out
    /// three frames deep, and what a child inherits (the table of entries, the
    /// base, the capacity) has to survive being copied header to header.
    #[test]
    fn a_machine_frame_calls_too() {
        // B(0) = 0 + 1
        let b = Program::compile(&Region {
            id: 1,
            params: vec![0],
            ops: vec![Op::BinK {
                dst: 1,
                a: 0,
                k: 1,
                kind: BinKind::AddWrap,
            }],
            term: Term::Ret,
        })
        .expect("b compiles");
        // A(0) = B(0), through a call made from inside a machine frame
        let a = Program::compile(&Region {
            id: 2,
            params: vec![0],
            ops: vec![Op::FnCall {
                dst: 1,
                callee: 0,
                argc: 1,
                args: [0, 0, 0, 0, 0, 0, 0, 0],
                params: [0, 0, 0, 0, 0, 0, 0, 0],
                ret: 1,
                body: 1,
            }],
            term: Term::Ret,
        })
        .expect("a compiles");
        let top = Program::compile(&Region {
            id: 3,
            params: vec![0],
            ops: vec![Op::FnCall {
                dst: 2,
                callee: 1,
                argc: 1,
                args: [0, 0, 0, 0, 0, 0, 0, 0],
                params: [0, 0, 0, 0, 0, 0, 0, 0],
                ret: 1,
                body: 2,
            }],
            term: Term::Ret,
        })
        .expect("top compiles");
        let pool: Vec<JitState> = (0..4).map(|_| JitState::default()).collect();
        let mut entries = vec![b.entry(), a.entry()];
        let mut s = JitState {
            frame_base: pool.as_ptr() as usize,
            frame_cap: 4 * FRAME_BYTES,
            depth_limit: 4,
            body: 3,
            entries: entries.as_mut_ptr() as usize,
            ..Default::default()
        };
        s.regs[0] = 10;
        assert_eq!(top.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[2], 11, "10 + 1, two frames down");
        assert_eq!(s.depth, 0, "the depth came back with the frames");
        assert_eq!(s.frame_cur, 0);
    }

    /// Two calls in a row out of one body: the second one takes the same frame the
    /// first one gave back, which is where a pool bump that is restored at the
    /// wrong moment shows up as a segfault instead of a wrong number.
    #[test]
    fn a_body_calls_twice_and_reuses_the_frame() {
        let callee = Program::compile(&Region {
            id: 1,
            params: vec![0],
            ops: vec![Op::BinK {
                dst: 1,
                a: 0,
                k: 1,
                kind: BinKind::AddWrap,
            }],
            term: Term::Ret,
        })
        .expect("the callee compiles");
        let caller = Program::compile(&Region {
            id: 2,
            params: vec![0],
            ops: vec![
                Op::FnCall {
                    dst: 1,
                    callee: 0,
                    argc: 1,
                    args: [0, 0, 0, 0, 0, 0, 0, 0],
                    params: [0, 0, 0, 0, 0, 0, 0, 0],
                    ret: 1,
                    body: 9,
                },
                Op::FnCall {
                    dst: 2,
                    callee: 0,
                    argc: 1,
                    args: [1, 0, 0, 0, 0, 0, 0, 0],
                    params: [0, 0, 0, 0, 0, 0, 0, 0],
                    ret: 1,
                    body: 9,
                },
            ],
            term: Term::Ret,
        })
        .expect("the caller compiles");
        let pool: Vec<JitState> = (0..4).map(|_| JitState::default()).collect();
        let mut entries = vec![callee.entry()];
        let mut s = JitState {
            frame_base: pool.as_ptr() as usize,
            frame_cap: 4 * FRAME_BYTES,
            depth_limit: 4,
            body: 1,
            entries: entries.as_mut_ptr() as usize,
            ..Default::default()
        };
        s.regs[0] = 40;
        assert_eq!(caller.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[2], 42, "40 + 1 + 1, through two calls");
        // Four instructions ran: the two calls and the callee's one op each.
        assert_eq!(s.steps, 4);
        assert_eq!(s.frame_cur, 0, "both frames went back to the pool");
    }

    /// A trap two frames down reaches the top as the same trap, and it names the
    /// frame it came out of: that is what lets the VM rebuild one trap from one
    /// place instead of inventing a message per frame.
    #[test]
    fn a_trap_two_frames_down_reaches_the_top() {
        let callee = Program::compile(&Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::Bin {
                dst: 2,
                a: 0,
                b: 1,
                kind: BinKind::AddTrap,
            }],
            term: Term::Ret,
        })
        .expect("the callee compiles");
        let caller = Program::compile(&Region {
            id: 2,
            params: vec![0, 1],
            ops: vec![Op::FnCall {
                dst: 3,
                callee: 0,
                argc: 2,
                args: [0, 1, 0, 0, 0, 0, 0, 0],
                params: [0, 1, 0, 0, 0, 0, 0, 0],
                ret: 2,
                body: 9,
            }],
            term: Term::Ret,
        })
        .expect("the caller compiles");
        let pool: Vec<JitState> = (0..4).map(|_| JitState::default()).collect();
        let mut entries = vec![callee.entry()];
        let mut s = JitState {
            frame_base: pool.as_ptr() as usize,
            frame_cap: 4 * FRAME_BYTES,
            depth_limit: 4,
            body: 1,
            entries: entries.as_mut_ptr() as usize,
            ..Default::default()
        };
        s.regs[0] = u64::MAX;
        s.regs[1] = 1;
        assert_eq!(caller.run(&mut s), EXIT_TRAP);
        assert_eq!(
            s.trap, TRAP_OVERFLOW,
            "the guard that fired, two frames down"
        );
        assert_eq!(s.body, 9, "the callee's body, not the caller's");
        assert_eq!(s.from, 1, "the callee's region, not the caller's");
        assert_eq!(s.child, 0, "the frame the trap came out of, by pool offset");
        assert_eq!(pool[0].trap, TRAP_OVERFLOW);
        assert_eq!(
            pool[0].regs[2],
            u64::MAX.wrapping_add(1),
            "the operands are in the frame the trap came out of"
        );
    }

    /// The smallest thing that proves the ABI, the prologue and the epilogue: a
    /// body that computes one operation and returns.
    #[test]
    fn a_compiled_region_computes_and_returns() {
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::Bin {
                dst: 2,
                a: 0,
                b: 1,
                kind: BinKind::AddWrap,
            }],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a one-op region compiles");
        let mut s = state();
        assert_eq!(program.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[2], 12);
        assert_eq!(s.steps, 1, "one instruction, one step");
    }

    /// A loop whose body is compiled once runs entirely in machine code: the
    /// count is in the register file at the end and the budget was never touched.
    #[test]
    fn a_self_loop_accumulates_in_machine_code() {
        // The shape `arith` has, which is why this test exists: parameters are
        // (limit, accumulator, index), the body computes the next accumulator and
        // the next index, and the self-edge passes them back as arguments.
        let region = Region {
            id: 3,
            params: vec![0, 1, 2],
            ops: vec![
                Op::Bin {
                    dst: 3,
                    a: 1,
                    b: 2,
                    kind: BinKind::AddWrap,
                },
                Op::BinK {
                    dst: 4,
                    a: 2,
                    k: 1,
                    kind: BinKind::AddWrap,
                },
                Op::Cmp {
                    dst: 5,
                    a: 4,
                    b: 0,
                    pred: CmpPred::Lt,
                },
            ],
            term: Term::Br {
                cond: 5,
                then_region: 3,
                then_args: vec![0, 3, 4],
                else_region: 9,
                else_args: vec![3, 4],
            },
        };
        let program = Program::compile(&region).expect("the loop compiles");
        let mut s = state();
        s.regs[0] = 100;
        s.regs[1] = 0;
        s.regs[2] = 0;
        assert_eq!(program.run(&mut s), EXIT_EDGE);
        assert_eq!(s.target, 9, "the loop left through the else arm");
        // The last iteration's results are the values the else arm passes on;
        // the parameters still hold the state of the iteration before it.
        assert_eq!(s.regs[3], 4950, "0 + 1 + … + 99");
        assert_eq!(s.regs[4], 100, "the counter after the last iteration");
        assert_eq!(
            s.regs[1], 4851,
            "the parameter the edge carried before that"
        );
        assert_eq!(s.steps, 300, "three instructions per iteration");
    }

    #[test]
    fn a_trap_names_the_operation_that_raised_it() {
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::BinK {
                dst: 2,
                a: 0,
                k: 2,
                kind: BinKind::MulTrap,
            }],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("compiles");
        let mut s = state();
        s.regs[0] = u64::MAX;
        assert_eq!(program.run(&mut s), EXIT_TRAP);
        assert_eq!(s.trap, TRAP_OVERFLOW);
        assert_eq!(s.value, 0, "the failing op is op 0");
    }

    #[test]
    fn an_exhausted_budget_is_reported_rather_than_run() {
        let region = Region {
            id: 1,
            params: vec![0, 1],
            ops: vec![Op::Const { dst: 1, v: 1 }, Op::Const { dst: 2, v: 2 }],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("compiles");
        let mut s = state();
        s.budget = 1;
        assert_eq!(program.run(&mut s), EXIT_TRAP);
        assert_eq!(s.trap, TRAP_BUDGET);
        assert_eq!(
            s.steps, 2,
            "the interpreter also increments before it checks"
        );
    }

    /// J3's whole ABI in one region: a call site, the value the code published in
    /// its lane, the answer coming back, and the region carrying on with it.
    #[test]
    fn a_call_reaches_the_callback_and_its_answer_comes_back() {
        let region = Region {
            id: 1,
            params: vec![0],
            ops: vec![
                Op::Call {
                    dst: 1,
                    token: 0,
                    argc: 1,
                    args: [0; CALL_ARGS],
                },
                Op::Bin {
                    dst: 2,
                    a: 1,
                    b: 0,
                    kind: BinKind::AddWrap,
                },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a region with a call compiles");
        let mut s = state();
        s.regs[0] = 7;
        let mut seen = None;
        // The contract: the callback answers whether it trapped, and the value
        // travels in the state — the same shape as `TRAP_OVERFLOW`, where the
        // failing op is in the state rather than in the register.
        let mut call = |state: &mut JitState, token: u32| -> u64 {
            seen = Some((token, state.regs[0]));
            state.value = 41;
            0
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_RETURN);
        assert_eq!(seen, Some((0, 7)), "the argument was in its lane");
        assert_eq!(s.regs[2], 48, "41 from the callback plus 7 in the region");
        assert_eq!(s.call, 0, "and the callback is unhooked again");
        assert!(s.ctx.is_null(), "as is the context pointer");
    }

    /// A callee that traps leaves through the trap stub, and the code after the
    /// call does not run: the region is over, exactly as an overflow ends it.
    #[test]
    fn a_call_that_traps_leaves_through_the_trap_stub() {
        let region = Region {
            id: 1,
            params: vec![0],
            ops: vec![
                Op::Call {
                    dst: 1,
                    token: 3,
                    argc: 0,
                    args: [0; CALL_ARGS],
                },
                Op::Const { dst: 2, v: 99 },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("compiles");
        let mut s = state();
        let mut call = |_state: &mut JitState, _token: u32| -> u64 { 1 };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_TRAP);
        assert_eq!(s.trap, TRAP_CALL);
        assert_eq!(s.regs[2], 0, "the op after a trapped call never ran");
    }

    /// A call whose answer is `()` — `Vec::push` — has no lane: the region runs
    /// it for its effects and stores nothing, and the ops after it carry on.
    #[test]
    fn a_call_that_answers_nothing_stores_nothing() {
        let region = Region {
            id: 1,
            params: vec![0],
            ops: vec![
                Op::Call {
                    dst: NO_VALUE,
                    token: 2,
                    argc: 1,
                    args: [0; CALL_ARGS],
                },
                Op::BinK {
                    dst: 1,
                    a: 0,
                    k: 2,
                    kind: BinKind::AddWrap,
                },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("a void call compiles");
        let mut s = state();
        s.regs[0] = 7;
        let mut seen = None;
        let mut call = |state: &mut JitState, token: u32| -> u64 {
            seen = Some((token, state.regs[0]));
            // A void call's answer is `()`, which the VM renders as "no value";
            // putting something in `value` anyway must change nothing.
            state.value = 41;
            0
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_RETURN);
        assert_eq!(seen, Some((2, 7)), "the argument was in its lane");
        assert_eq!(s.regs[1], 9, "7 from the region, plus 2 after the call");
    }

    /// A call that answers `()` and traps still traps: the trap is the whole
    /// answer, not something a missing destination can swallow.
    #[test]
    fn a_void_call_that_traps_leaves_through_the_trap_stub() {
        let region = Region {
            id: 1,
            params: vec![0],
            ops: vec![
                Op::Call {
                    dst: NO_VALUE,
                    token: 1,
                    argc: 0,
                    args: [0; CALL_ARGS],
                },
                Op::BinK {
                    dst: 3,
                    a: 0,
                    k: 1,
                    kind: BinKind::AddWrap,
                },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("compiles");
        let mut s = state();
        let mut call = |state: &mut JitState, _token: u32| -> u64 {
            state.value = 41;
            1
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_TRAP);
        assert_eq!(s.trap, TRAP_CALL);
        assert_eq!(s.regs[3], 0, "the op after a trapped void call never ran");
    }

    /// The step counter crosses the boundary in both directions: the callee sees
    /// what the region has charged, and what the callee charges survives the
    /// region's own cached copy. Without the flush the budget leaks; a leaked
    /// budget is a program that runs past its limit (`docs/perf/JIT.md` §9).
    #[test]
    fn the_step_counter_crosses_the_call_boundary() {
        let region = Region {
            id: 1,
            params: vec![0],
            ops: vec![
                Op::Const { dst: 1, v: 1 },
                Op::Call {
                    dst: 2,
                    token: 0,
                    argc: 0,
                    args: [0; CALL_ARGS],
                },
            ],
            term: Term::Ret,
        };
        let program = Program::compile(&region).expect("compiles");
        let mut s = state();
        let mut at_call = None;
        let mut call = |state: &mut JitState, _token: u32| -> u64 {
            at_call = Some(state.steps);
            state.steps += 100;
            state.value = 5;
            0
        };
        assert_eq!(program.run_with(&mut s, &mut call), EXIT_RETURN);
        assert_eq!(
            at_call,
            Some(2),
            "the region charged both ops before handing over"
        );
        assert_eq!(s.steps, 102, "and the callee's charge is kept");
        assert_eq!(s.regs[2], 5);
    }

    /// The cache is sound only if two regions that emit different bytes get
    /// different fingerprints, so the fields that decide the bytes are checked one
    /// at a time: a predicate, a literal, an argument, a target.
    #[test]
    fn the_fingerprint_separates_regions_that_differ() {
        let base = Region {
            id: 1,
            params: vec![0],
            ops: vec![Op::Cmp {
                dst: 1,
                a: 0,
                b: 0,
                pred: CmpPred::Lt,
            }],
            term: Term::Ret,
        };
        assert_eq!(fingerprint(&base), fingerprint(&base.clone()));

        let mut other = base.clone();
        other.ops[0] = Op::Cmp {
            dst: 1,
            a: 0,
            b: 0,
            pred: CmpPred::Le,
        };
        assert_ne!(fingerprint(&base), fingerprint(&other), "a predicate");

        let mut other = base.clone();
        other.ops[0] = Op::Cmp {
            dst: 1,
            a: 0,
            b: 0,
            pred: CmpPred::Lt,
        };
        other.ops.push(Op::Const { dst: 2, v: 7 });
        assert_ne!(fingerprint(&base), fingerprint(&other), "a literal");

        let mut other = base.clone();
        other.params = vec![3];
        assert_ne!(fingerprint(&base), fingerprint(&other), "a parameter");

        let mut other = base.clone();
        other.term = Term::Jmp {
            target: 4,
            args: vec![1],
        };
        assert_ne!(fingerprint(&base), fingerprint(&other), "a target");
    }

    /// Compiling the same region twice must not encode it twice: the second call
    /// is a cache hit that returns the very same code.
    #[test]
    fn a_second_compile_is_a_cache_hit() {
        let region = Region {
            id: 7,
            params: vec![0, 1],
            ops: vec![Op::Bin {
                dst: 2,
                a: 0,
                b: 1,
                kind: BinKind::AddWrap,
            }],
            term: Term::Ret,
        };
        let before = cache_stats();
        let first = compile_cached(&region).expect("the region compiles");
        let second = compile_cached(&region).expect("and is cached");
        assert!(std::rc::Rc::ptr_eq(&first, &second), "the same program");
        let after = cache_stats();
        assert_eq!(after.compiled - before.compiled, 1, "compiled once");
        assert_eq!(after.reused - before.reused, 1, "reused once");
        assert!(after.bytes >= first.len(), "the bytes are counted");
    }

    #[test]
    fn every_comparison_matches_rust() {
        let preds: [(CmpPred, PredFn); 6] = [
            (CmpPred::Eq, |x: u64, y: u64| x == y),
            (CmpPred::Ne, |x: u64, y: u64| x != y),
            (CmpPred::Lt, |x: u64, y: u64| x < y),
            (CmpPred::Le, |x: u64, y: u64| x <= y),
            (CmpPred::Gt, |x: u64, y: u64| x > y),
            (CmpPred::Ge, |x: u64, y: u64| x >= y),
        ];
        for (pred, f) in preds {
            let region = Region {
                id: 1,
                params: vec![0, 1],
                ops: vec![Op::Cmp {
                    dst: 2,
                    a: 0,
                    b: 1,
                    pred,
                }],
                term: Term::Ret,
            };
            let program = Program::compile(&region).expect("compiles");
            for (x, y) in [
                (0, 0),
                (1, 0),
                (0, 1),
                (u64::MAX, 1),
                (1, u64::MAX),
                (1 << 63, (1 << 63) - 1),
            ] {
                let mut s = state();
                s.regs[0] = x;
                s.regs[1] = y;
                program.run(&mut s);
                assert_eq!(
                    s.regs[2],
                    u64::from(f(x, y)),
                    "{pred:?} on {x}, {y} disagrees"
                );
            }
        }
    }

    /// The arithmetic and the guards, over the boundary values of `u64`, against
    /// Rust — which is the same statement the VM's differential test makes about
    /// the interpreted chain, so both halves answer alike by construction.
    #[test]
    fn arithmetic_matches_rust_including_overflow() {
        let values = [
            0,
            1,
            2,
            3,
            63,
            64,
            u64::MAX / 2,
            u64::MAX - 1,
            u64::MAX,
            u64::MAX - 3,
        ];
        let cases: [(BinKind, BinFn); 13] = [
            (BinKind::AddTrap, |x: u64, y: u64| x.checked_add(y)),
            (BinKind::AddWrap, |x: u64, y: u64| Some(x.wrapping_add(y))),
            (BinKind::SubTrap, |x: u64, y: u64| x.checked_sub(y)),
            (BinKind::SubWrap, |x: u64, y: u64| Some(x.wrapping_sub(y))),
            (BinKind::MulTrap, |x: u64, y: u64| x.checked_mul(y)),
            (BinKind::MulWrap, |x: u64, y: u64| Some(x.wrapping_mul(y))),
            (BinKind::And, |x: u64, y: u64| Some(x & y)),
            (BinKind::Or, |x: u64, y: u64| Some(x | y)),
            (BinKind::Xor, |x: u64, y: u64| Some(x ^ y)),
            // Division and remainder trap on a zero divisor, which is the
            // interpreter's `DivisionByZero` rather than an overflow: the guard
            // fires before `div` could raise a machine fault.
            (BinKind::Div, |x: u64, y: u64| x.checked_div(y)),
            (BinKind::Mod, |x: u64, y: u64| x.checked_rem(y)),
            // A shift answers a `u64` well below 128, three answers, and a trap at
            // 128 — the interpreter's, not the machine's masked count.
            (BinKind::Shl, |x: u64, y: u64| {
                (y < 128).then(|| if y >= 64 { 0 } else { x << y })
            }),
            (BinKind::Shr, |x: u64, y: u64| {
                (y < 128).then(|| if y >= 64 { 0 } else { x >> y })
            }),
        ];
        for (kind, f) in cases {
            let region = Region {
                id: 1,
                params: vec![0, 1],
                ops: vec![Op::Bin {
                    dst: 2,
                    a: 0,
                    b: 1,
                    kind,
                }],
                term: Term::Ret,
            };
            let program = Program::compile(&region).expect("compiles");
            for x in values {
                for y in values {
                    let mut s = state();
                    s.regs[0] = x;
                    s.regs[1] = y;
                    let exit = program.run(&mut s);
                    match f(x, y) {
                        Some(want) => {
                            assert_eq!(exit, EXIT_RETURN, "{kind:?} on {x}, {y} trapped");
                            assert_eq!(s.regs[2], want, "{kind:?} on {x}, {y}");
                        }
                        None => {
                            assert_eq!(exit, EXIT_TRAP, "{kind:?} on {x}, {y} did not trap");
                            let want = if matches!(kind, BinKind::Div | BinKind::Mod) {
                                TRAP_DIV_ZERO
                            } else {
                                TRAP_OVERFLOW
                            };
                            assert_eq!(s.trap, want, "{kind:?} on {x}, {y}");
                        }
                    }
                }
            }
        }
    }

    /// The allocator hands a dying operand's register to the destination — that is
    /// what makes `dst = a op b` one instruction on `a`. The right operand is one of
    /// the two that can die, and reading it *after* the left operand lands in `acc`
    /// computes `b op b`: `x ^ (x & 31337)` in a loop answered 0, not the xor
    /// (D-133). The hand-over is asserted so the test cannot quietly stop covering
    /// the shape.
    #[test]
    fn a_dying_right_operand_is_read_before_the_left_one_lands() {
        let region = Region {
            id: 1,
            params: vec![0],
            ops: vec![
                Op::BinK {
                    dst: 1,
                    a: 0,
                    k: 31337,
                    kind: BinKind::And,
                },
                Op::Bin {
                    dst: 2,
                    a: 0,
                    b: 1,
                    kind: BinKind::Xor,
                },
            ],
            term: Term::Ret,
        };
        let alloc = allocate(&region, false);
        assert_eq!(
            alloc.homes[2], alloc.homes[1],
            "`dst` must have taken the dying operand's register"
        );
        let program = Program::compile(&region).expect("compiles");
        let mut s = state();
        s.regs[0] = 2_463_534_242;
        assert_eq!(program.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[2], 2_463_534_242 ^ (2_463_534_242 & 31337));
    }

    /// A body of two regions: the loop is spread over a counter region and a
    /// test region, so the loop edge leaves one region and comes back through
    /// another. The hand-off stores the argument into the target's parameter
    /// slot and jumps into its body, and the loop runs without leaving the body.
    #[test]
    fn a_body_holds_a_loop_spread_over_two_regions() {
        let counter = Region {
            id: 1,
            params: vec![0],
            ops: vec![Op::BinK {
                dst: 1,
                a: 0,
                k: 1,
                kind: BinKind::AddWrap,
            }],
            term: Term::Jmp {
                target: 2,
                args: vec![1],
            },
        };
        let test = Region {
            id: 2,
            params: vec![2],
            ops: vec![Op::CmpK {
                dst: 3,
                a: 2,
                k: 5,
                pred: CmpPred::Lt,
            }],
            term: Term::Br {
                cond: 3,
                then_region: 1,
                then_args: vec![2],
                else_region: 9,
                else_args: vec![2],
            },
        };
        let program = Program::compile_chain(&[counter, test]).expect("the chain compiles");
        let mut s = state();
        s.regs[0] = 0;
        assert_eq!(program.run(&mut s), EXIT_EDGE);
        assert_eq!(s.target, 9, "the test region left through its else arm");
        assert_eq!(s.regs[2], 5, "the counter reached the bound");
        assert_eq!(s.steps, 10, "five iterations, two steps each");
        assert_eq!(s.from, 2, "the exit names the region that took it");
    }

    /// A body of one region is the shape the VM enters today; it must behave
    /// exactly like the single-region compile it replaced.
    #[test]
    fn a_chain_of_one_region_is_a_region() {
        let region = Region {
            id: 4,
            params: vec![0],
            ops: vec![Op::Const { dst: 1, v: 5 }],
            term: Term::Ret,
        };
        let program = Program::compile_chain(&[region]).expect("one region compiles");
        let mut s = state();
        assert_eq!(program.run(&mut s), EXIT_RETURN);
        assert_eq!(s.regs[1], 5);
        assert_eq!(s.from, 4);
    }
}
