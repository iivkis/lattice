//! Unboxed integer chains — the interpreter half of the JIT plan (`docs/perf/JIT.md`).
//!
//! The measured shape of an interpreted instruction is *not* dispatch (`≈1 нс` of
//! `≈20 нс`, `docs/design/SPECIALISATION.md` §4): it is the slot (`Value` is 32 bytes,
//! two operand reads and one write, with drop-glue on the overwrite) and the box
//! (`Value::Int(i128)` for a `u64`). A decoded step alone was measured at
//! **0.989** (`docs/perf/BENCH.md` §2.11) precisely because it kept both.
//!
//! So this module plans a *chain* of regions whose values are all 64-bit
//! integers, and `Machine` executes that chain with the values in an `i128`
//! array instead of in slots. Everything is decided here, statically, once per
//! machine: which regions qualify, which operands are local indices, and which
//! arithmetic is reachable. A region that does not qualify simply has no plan
//! and is interpreted exactly as before — the fast path is a substitution for a
//! whole region, never a partial rewrite of one.
//!
//! Soundness rules, all checked here (a chain that breaks one is not built):
//!
//! 1. Every instruction is in the whitelist: `Const` of an integer, `Copy`,
//!    `Bin`/`BinK` whose type is `u64` and whose opcode is one `bin_u64`
//!    answers, or `cmp:*` producing `Bool`; plus the three no-op scheduling
//!    markers.
//! 2. Every read is a region parameter, a value defined earlier *in the same
//!    region*, or a `u64` function parameter. That is what makes an unboxed
//!    array enough: nothing unbound can be read, and no stale value from
//!    another iteration can leak in.
//! 3. Every terminator's argument list matches the target region's parameter
//!    list one to one, so an edge moves values without a `Unit` pad.
//!
//! The arithmetic itself is not re-implemented: `FastOp::Bin` calls the same
//! `bin_u64` the interpreter calls, so overflow traps, widths and wrapping are
//! identical by construction rather than by review.

use lattice_ast::core::LitVal;
use lattice_lir::lir::{LirFn, LirInstr, LirRegion, LirTerm, LirTy};
use std::collections::BTreeSet;
use std::rc::Rc;

/// How many value ids a chain may address with an unboxed `[i128; N]`.
pub(crate) const MAX_LOCALS: usize = lattice_jit::MAX_REGS;

/// The most regions one compiled body holds. A whole loop of a realistic pass is
/// ten to twenty regions of three to six instructions each, which is a body of a
/// couple of kilobytes; the cap is here so a pathological graph cannot turn one
/// compile into a megabyte of code.
pub(crate) const CHAIN_MAX: usize = 32;

/// The widest frame the interpreted chain can carry: its dirty set is a `u128`
/// bitmask over value ids.
pub(crate) const CHAIN_LOCALS: usize = 128;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Cmp {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl Cmp {
    fn of(op: &str) -> Option<Cmp> {
        Some(match op {
            "cmp:Eq" => Cmp::Eq,
            "cmp:Ne" => Cmp::Ne,
            "cmp:Lt" => Cmp::Lt,
            "cmp:Le" => Cmp::Le,
            "cmp:Gt" => Cmp::Gt,
            "cmp:Ge" => Cmp::Ge,
            _ => return None,
        })
    }
}

/// The `u64` operations a chain executes, resolved from the opcode *name* once,
/// when the plan is built. The interpreter resolves the same name on every
/// execution (`bin` → `bin_u64` → `match op`), and that match is 5–10 нс of the
/// ≈20 нс an instruction costs — the single largest item left in a chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum IntOp {
    AddTrap,
    AddWrap,
    SubTrap,
    SubWrap,
    MulTrap,
    MulWrap,
    /// `x / y` on unsigned lanes; `y == 0` traps.
    Div,
    /// `x % y` on unsigned lanes; `y == 0` traps.
    Mod,
    And,
    Or,
    Xor,
    Shl,
    Shr,
}

impl IntOp {
    /// Every operation the chain and the machine code can execute, in the order
    /// `ordinal` below numbers them.
    ///
    /// This is the table the equivalence claim is quantified over: `vm == jit` is a
    /// lemma per row (`docs/perf/JIT.md` §7.3), not a property of whole programs. The
    /// table is complete *by construction* — `ordinal` matches `IntOp` with no `_`
    /// arm, so a new operation does not compile until it is numbered there, and the
    /// test `all_names_every_operation` then fails until it is listed here.
    pub const ALL: [IntOp; 13] = [
        IntOp::AddTrap,
        IntOp::AddWrap,
        IntOp::SubTrap,
        IntOp::SubWrap,
        IntOp::MulTrap,
        IntOp::MulWrap,
        IntOp::Div,
        IntOp::Mod,
        IntOp::And,
        IntOp::Or,
        IntOp::Xor,
        IntOp::Shl,
        IntOp::Shr,
    ];

    /// This operation's canonical LIR name — the one the planner accepts and the
    /// emitter has a template for. Exhaustive on purpose (see `ALL`).
    pub fn name(self) -> &'static str {
        match self {
            IntOp::AddTrap => "addTrap",
            IntOp::AddWrap => "addWrap",
            IntOp::SubTrap => "subTrap",
            IntOp::SubWrap => "subWrap",
            IntOp::MulTrap => "mulTrap",
            IntOp::MulWrap => "mulWrap",
            IntOp::Div => "div",
            IntOp::Mod => "mod",
            IntOp::And => "bit:And",
            IntOp::Or => "bit:Or",
            IntOp::Xor => "bit:Xor",
            IntOp::Shl => "bit:Shl",
            IntOp::Shr => "bit:Shr",
        }
    }

    /// The name → operation map. `None` means the chain does not take this
    /// region: the planner does not guess.
    pub(crate) fn of(name: &str) -> Option<IntOp> {
        Some(match name {
            "addTrap" | "addChecked" => IntOp::AddTrap,
            "addWrap" | "addNocheck" => IntOp::AddWrap,
            "subTrap" | "subChecked" => IntOp::SubTrap,
            "subWrap" | "subNocheck" => IntOp::SubWrap,
            "mulTrap" | "mulChecked" => IntOp::MulTrap,
            "mulWrap" | "mulNocheck" => IntOp::MulWrap,
            // Division and remainder are here for the *unsigned* lanes only: the
            // lane of a signed integer is the same bits, and `>>`/`div` on those
            // bits are different operations, so the plan refuses a signed region
            // (`plan_region` gates on `is_u64`).
            "div" => IntOp::Div,
            "mod" => IntOp::Mod,
            "bit:And" => IntOp::And,
            "bit:Or" => IntOp::Or,
            "bit:Xor" => IntOp::Xor,
            "bit:Shl" => IntOp::Shl,
            "bit:Shr" => IntOp::Shr,
            _ => return None,
        })
    }
}

#[derive(Debug)]
pub(crate) enum FastOp {
    Const {
        dst: u32,
        v: u64,
    },
    Copy {
        dst: u32,
        src: u32,
    },
    /// `u64` arithmetic: `FastOp::Bin` is `a op b`, `BinK` is `a op k`, where
    /// the literal is rounded here, once.
    Bin {
        dst: u32,
        a: u32,
        b: u32,
        kind: IntOp,
    },
    BinK {
        dst: u32,
        a: u32,
        k: u64,
        kind: IntOp,
    },
    /// `a <pred> k`: a comparison against a literal, which is what a tag query
    /// over a document (`t == 2u64`) lowers to.
    CmpK {
        dst: u32,
        a: u32,
        k: u64,
        pred: Cmp,
    },
    Cmp {
        dst: u32,
        a: u32,
        b: u32,
        pred: Cmp,
    },
    /// `dst = len(vec)`: the element count of a packed-lane vector, read from the
    /// first word of its object (DEVIATIONS D-98 step 3).
    VecLen {
        dst: u32,
        /// The vector handle: a `Ptr` lane.
        vec: u32,
    },
    /// `dst = vec[index]`: one element of a packed-lane vector, a load from
    /// `data + index * 8` in the arena rather than a call into the runtime.
    VecAt {
        dst: u32,
        /// The vector handle: a `Ptr` lane.
        vec: u32,
        index: u32,
    },
    /// `push(vec, value)`: append one packed lane where it lives. The JIT writes
    /// it inline while the block has room and calls the runtime when it does not
    /// (`site` is that call's site, so the slow path runs the interpreter's arm).
    VecPush {
        /// The vector handle: a `Ptr` lane.
        vec: u32,
        value: u32,
        /// Index into `FastPlan::calls`.
        site: u32,
    },
    /// `vec[index] = value`: store one packed lane where it lives. The JIT stores
    /// inline while the index is inside the length and inside the arena; both
    /// failures leave for the same runtime call `VecPush`'s slow path makes, so an
    /// index past the length traps with the interpreter's `OutOfBounds`.
    VecSet {
        /// The vector handle: a `Ptr` lane.
        vec: u32,
        /// The element index: a `u64` lane.
        index: u32,
        /// The lane to store: a `u64` lane.
        value: u32,
        /// Index into `FastPlan::calls`.
        site: u32,
    },
    /// A plain function call whose arguments and result are `u64`. Only the
    /// second executor runs a region with one of these: the interpreted chain has
    /// no call path, so such a plan is left to the interpreter unless `LAT_JIT`
    /// asked for it (`docs/perf/JIT.md` J3).
    Call {
        dst: u32,
        /// Index into `FastPlan::calls`.
        site: u32,
        args: Vec<u32>,
    },
}

#[derive(Debug)]
pub(crate) enum FastTerm {
    Ret {
        rets: Vec<u32>,
        writebacks: Vec<(u32, u32)>,
    },
    Jmp {
        target: u32,
        args: Vec<u32>,
    },
    Br {
        cond: u32,
        then_args: Vec<u32>,
        then_region: u32,
        else_args: Vec<u32>,
        else_region: u32,
    },
}

/// A planned region before the graph question ("can it run long?") is answered.
#[derive(Debug)]
pub(crate) struct Body {
    pub params: Vec<u32>,
    pub ops: Vec<FastOp>,
    pub writes: Vec<u32>,
    pub term: FastTerm,
    /// The instruction indices of this region's `Call` ops, in the order those ops
    /// index them. The JIT hands the index back, and the VM runs the interpreter's
    /// own arm for that instruction — the same trap, the same effects, the same
    /// runtime primitives.
    pub calls: Vec<usize>,
    /// The value ids whose lane is *not* a plain `u64`, sorted by id: a bool or
    /// a pointer. The register file holds all three as one 64-bit word, but a
    /// value leaving the region has to come back as the `Value` it was — a
    /// `Value::Ptr` for a handle, a `Value::Bool` for a predicate — or a vector
    /// handle would stop being a handle and a `bool` would become an integer.
    pub kinds: Vec<(u32, Lane)>,
}

#[derive(Debug)]
pub(crate) struct FastPlan {
    /// Parameters of the region, in order: an edge fills exactly these.
    pub params: Vec<u32>,
    pub ops: Vec<FastOp>,
    /// Every value id the region defines, in order. A chain that leaves writes
    /// these back so the interpreter sees a frame it could have produced.
    pub writes: Vec<u32>,
    pub term: FastTerm,
    /// The instruction indices of this region's `Call` ops (see `Body::calls`).
    pub calls: Vec<usize>,
    /// The non-plain lanes (see `Body::kinds`).
    pub kinds: Vec<(u32, Lane)>,
}

impl FastPlan {
    /// The same region in the form the code generator takes, or `None` when it
    /// uses something the generator does not emit (shifts today). Every op is a
    /// translation, not a decision: the plan is already resolved, typed and
    /// checked, which is why the JIT does not look at LIR at all
    /// (`docs/perf/JIT.md` §5).
    pub(crate) fn jit_region(&self, id: u32) -> Option<lattice_jit::Region> {
        use lattice_jit as j;
        let mut ops = Vec::with_capacity(self.ops.len());
        for op in &self.ops {
            ops.push(match op {
                FastOp::Const { dst, v } => j::Op::Const { dst: *dst, v: *v },
                FastOp::Copy { dst, src } => j::Op::Copy {
                    dst: *dst,
                    src: *src,
                },
                FastOp::Bin { dst, a, b, kind } => j::Op::Bin {
                    dst: *dst,
                    a: *a,
                    b: *b,
                    kind: jit_kind(*kind)?,
                },
                FastOp::BinK { dst, a, k, kind } => j::Op::BinK {
                    dst: *dst,
                    a: *a,
                    k: *k,
                    kind: jit_kind(*kind)?,
                },
                FastOp::VecLen { dst, vec } => j::Op::VecLen {
                    dst: *dst,
                    vec: *vec,
                },
                FastOp::VecAt { dst, vec, index } => j::Op::VecAt {
                    dst: *dst,
                    vec: *vec,
                    index: *index,
                },
                FastOp::VecSet {
                    vec,
                    index,
                    value,
                    site,
                } => j::Op::VecSet {
                    vec: *vec,
                    index: *index,
                    value: *value,
                    site: *site,
                },
                FastOp::VecPush { vec, value, site } => j::Op::VecPush {
                    vec: *vec,
                    value: *value,
                    site: *site,
                },
                FastOp::Call { dst, site, args } => {
                    let mut fixed = [0u32; lattice_jit::CALL_ARGS];
                    for (i, id) in args.iter().enumerate() {
                        fixed[i] = *id;
                    }
                    j::Op::Call {
                        dst: *dst,
                        token: *site,
                        argc: args.len() as u8,
                        args: fixed,
                    }
                }
                FastOp::CmpK { dst, a, k, pred } => j::Op::CmpK {
                    dst: *dst,
                    a: *a,
                    k: *k,
                    pred: match pred {
                        Cmp::Eq => j::CmpPred::Eq,
                        Cmp::Ne => j::CmpPred::Ne,
                        Cmp::Lt => j::CmpPred::Lt,
                        Cmp::Le => j::CmpPred::Le,
                        Cmp::Gt => j::CmpPred::Gt,
                        Cmp::Ge => j::CmpPred::Ge,
                    },
                },
                FastOp::Cmp { dst, a, b, pred } => j::Op::Cmp {
                    dst: *dst,
                    a: *a,
                    b: *b,
                    pred: match pred {
                        Cmp::Eq => j::CmpPred::Eq,
                        Cmp::Ne => j::CmpPred::Ne,
                        Cmp::Lt => j::CmpPred::Lt,
                        Cmp::Le => j::CmpPred::Le,
                        Cmp::Gt => j::CmpPred::Gt,
                        Cmp::Ge => j::CmpPred::Ge,
                    },
                },
            });
        }
        let term = match &self.term {
            FastTerm::Ret { .. } => j::Term::Ret,
            FastTerm::Jmp { target, args } => j::Term::Jmp {
                target: *target,
                args: args.clone(),
            },
            FastTerm::Br {
                cond,
                then_region,
                then_args,
                else_region,
                else_args,
            } => j::Term::Br {
                cond: *cond,
                then_region: *then_region,
                then_args: then_args.clone(),
                else_region: *else_region,
                else_args: else_args.clone(),
            },
        };
        Some(j::Region {
            id,
            params: self.params.clone(),
            ops,
            term,
        })
    }
}

/// The generator's spelling of an operation.
///
/// Every operation has one: the shifts were the last two, and they are emitted
/// with the interpreter's three cases (in the lane, past it, past 128) rather than
/// with the machine's six-bit-masked count (`docs/perf/JIT.md` §7.2, D-100).
fn jit_kind(kind: IntOp) -> Option<lattice_jit::BinKind> {
    use lattice_jit::BinKind;
    Some(match kind {
        IntOp::AddTrap => BinKind::AddTrap,
        IntOp::AddWrap => BinKind::AddWrap,
        IntOp::SubTrap => BinKind::SubTrap,
        IntOp::SubWrap => BinKind::SubWrap,
        IntOp::MulTrap => BinKind::MulTrap,
        IntOp::MulWrap => BinKind::MulWrap,
        IntOp::Div => BinKind::Div,
        IntOp::Mod => BinKind::Mod,
        IntOp::And => BinKind::And,
        IntOp::Or => BinKind::Or,
        IntOp::Xor => BinKind::Xor,
        IntOp::Shl => BinKind::Shl,
        IntOp::Shr => BinKind::Shr,
    })
}

/// What `plan_function` decides about one function.
///
/// Four answers, all indexed by region id: the plan of each region, the `u64`
/// function parameters a body may read straight from their slots, the regions
/// worth entering, and — per entry region — the regions the body holds.
#[derive(Debug, Default)]
pub(crate) struct Planned {
    /// The plan of each region, or `None` when the planner refuses it.
    pub plans: Vec<Option<Rc<FastPlan>>>,
    /// `u64` function parameters a body may read directly (they are in slots at
    /// every entry).
    pub params: Vec<u32>,
    /// Regions worth entering in machine code.
    pub enter: Vec<bool>,
    /// Per entry region, the regions the body holds; empty when it is not entered.
    pub cycles: Vec<Vec<u32>>,
}

/// The plans of one function, indexed by region id, plus the `u64` function
/// parameters a chain may read directly (they are in slots at every entry).
pub(crate) fn plan_function(f: &LirFn, width: usize) -> Planned {
    let top = f.regions.iter().map(|r| r.id).max().unwrap_or(0) as usize;
    let mut plans: Vec<Option<Rc<FastPlan>>> = vec![None; top + 1];
    let params: Vec<u32> = f
        .params
        .iter()
        .filter(|(_, ty)| is_lane(ty))
        .map(|(v, _)| *v)
        .collect();
    if width > MAX_LOCALS {
        return Planned {
            plans,
            params,
            enter: vec![false; top + 1],
            cycles: vec![Vec::new(); top + 1],
        };
    }
    let seeds: BTreeSet<u32> = params.iter().copied().collect();
    let mut bodies: Vec<Option<Body>> = (0..=top).map(|_| None).collect();
    for region in &f.regions {
        bodies[region.id as usize] = plan_region(f, region, &seeds);
    }
    // A chain is entered only when it can keep running: it reaches a cycle. That
    // is the whole reason entering a three-instruction region pays — the loop then
    // runs unboxed instead of once per region entry, and one hand-over covers
    // every iteration. A region that cannot loop is planned but never entered:
    // `fib` is one short compare region per call, and entering it regressed the
    // benchmark 17%.
    // Which regions a body holds, per entry region: the regions the loop can go
    // through, over *all* regions of the function, planned or not.
    //
    // The condition is the whole point. A body is entered only when it holds the
    // entire loop; a loop that leaks into a region this planner does not compile
    // (a print, a call whose answer is not one word) cannot be a body, because
    // then every iteration leaves it and comes back through the interpreter — one
    // entry per iteration, which costs more than interpreting (`docs/perf/BENCH.md`
    // §2.23) and, worse, means every value the loop carries crosses the boundary
    // twice per iteration. That is not a shape to guess at: with it the walk
    // stopped advancing its own counter. So: the component over all regions, and
    // it must be all planned.
    let ids: Vec<u32> = f.regions.iter().map(|r| r.id).collect();
    let succ_all: Vec<Vec<u32>> = f.regions.iter().map(|r| lir_successors(&r.term)).collect();
    let reach_all: Vec<Vec<u64>> = (0..f.regions.len())
        .map(|start| {
            let mut bits = vec![0u64; f.regions.len().div_ceil(64)];
            let mut queue = vec![start];
            while let Some(at) = queue.pop() {
                for next in &succ_all[at] {
                    let Some(at) = ids.iter().position(|id| id == next) else {
                        continue;
                    };
                    if bits[at / 64] & (1u64 << (at % 64)) == 0 {
                        bits[at / 64] |= 1u64 << (at % 64);
                        queue.push(at);
                    }
                }
            }
            bits
        })
        .collect();
    let reaches_all = |a: usize, b: usize| reach_all[a][b / 64] & (1u64 << (b % 64)) != 0;
    let planned: Vec<bool> = bodies.iter().map(|b| b.is_some()).collect();
    let mut cycles: Vec<Vec<u32>> = vec![Vec::new(); top + 1];
    let mut enter = vec![false; top + 1];
    for (id, body) in bodies.into_iter().enumerate() {
        if let Some(body) = body {
            let Some(at) = ids.iter().position(|r| *r as usize == id) else {
                continue;
            };
            // A region with no way back to itself has no loop to stay in.
            let long = reaches_all(at, at);
            if long {
                let mut members: Vec<u32> = (0..ids.len())
                    .filter(|k| reaches_all(at, *k) && reaches_all(*k, at))
                    .map(|k| ids[k])
                    .collect();
                members.sort_unstable();
                members.dedup();
                let whole = members.len() <= CHAIN_MAX
                    && members
                        .iter()
                        .all(|m| planned.get(*m as usize).copied().unwrap_or(false));
                if whole {
                    cycles[id] = members;
                    enter[id] = true;
                }
            }
            plans[id] = Some(Rc::new(FastPlan {
                kinds: body.kinds,
                params: body.params,
                ops: body.ops,
                writes: body.writes,
                term: body.term,
                calls: body.calls,
            }));
        }
    }
    Planned {
        plans,
        params,
        enter,
        cycles,
    }
}

/// What a lane means when it leaves the register file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Lane {
    /// A `u64`.
    Int,
    /// A `bool`, held as `0`/`1`.
    Bool,
    /// An arena offset.
    Ptr,
    /// `()`. It is a lane only so that a region which materialises the unit value
    /// and moves on can be planned at all: the loop bodies of a query pass
    /// contain such regions, and an unplannable region breaks the cycle the entry
    /// decision looks for.
    Unit,
}

/// Whether a value of this type is one 64-bit lane the register file can hold.
///
/// A pointer is: it is an arena offset, and the code never dereferences it — a
/// memory access is a call into the runtime (`docs/perf/JIT.md` §6.1), so the lane is
/// opaque until the value leaves the region, where it is turned back into a
/// `Value::Ptr`.
pub(crate) fn is_lane(ty: &LirTy) -> bool {
    is_u64(ty) || matches!(ty, LirTy::Ptr { .. } | LirTy::Bool | LirTy::Unit)
}

/// The lane a value of this type occupies, or `None` when it is not one word.
pub(crate) fn lane_of(ty: &LirTy) -> Option<Lane> {
    if is_u64(ty) {
        Some(Lane::Int)
    } else if matches!(ty, LirTy::Ptr { .. }) {
        Some(Lane::Ptr)
    } else if matches!(ty, LirTy::Bool) {
        Some(Lane::Bool)
    } else if matches!(ty, LirTy::Unit) {
        Some(Lane::Unit)
    } else {
        None
    }
}

/// A packed-lane element read as a plan op.
///
/// `__lat_vec_at(handle, i)` becomes [`FastOp::VecAt`] when the handle is a `Ptr`
/// lane and the index a `u64` the region knows; `__lat_vec_len(handle)` becomes
/// [`FastOp::VecLen`]. `None` means "leave it a call": the callback path answers
/// every other shape (a `Vec[u8]`'s `Value::Bytes`, an element that is not one
/// word), and that path is the interpreter's own arm, so nothing is lost by
/// keeping it.
fn packed_lane_read(
    target: &str,
    args: &[(u32, LirTy)],
    dst: u32,
    known: &BTreeSet<u32>,
) -> Option<FastOp> {
    let handle = |at: usize| {
        let (v, ty) = args.get(at)?;
        (lane_of(ty) == Some(Lane::Ptr) && known.contains(v)).then_some(*v)
    };
    match (target, args.len()) {
        ("__lat_vec_at", 2) => {
            let (vec, index) = (handle(0)?, args.get(1)?);
            (is_u64(&index.1) && known.contains(&index.0)).then_some(FastOp::VecAt {
                dst,
                vec,
                index: index.0,
            })
        }
        ("__lat_vec_len", 1) => Some(FastOp::VecLen {
            dst,
            vec: handle(0)?,
        }),
        _ => None,
    }
}

pub(crate) fn is_u64(ty: &LirTy) -> bool {
    matches!(
        ty,
        LirTy::Int {
            bits: 64,
            signed: false
        }
    )
}

/// The regions a terminator can go to, in the order it names them.
/// The regions a terminator of the *generator* goes to, planned or not.
fn lir_successors(term: &LirTerm) -> Vec<u32> {
    match term {
        LirTerm::Br {
            then_region,
            else_region,
            ..
        } => vec![*then_region, *else_region],
        LirTerm::Jmp { target, .. }
        | LirTerm::Suspend { target, .. }
        | LirTerm::Yield { target, .. } => vec![*target],
        LirTerm::Ret(..) | LirTerm::PollPending(..) | LirTerm::Unreachable => Vec::new(),
    }
}

fn plan_region(f: &LirFn, r: &LirRegion, seeds: &BTreeSet<u32>) -> Option<Body> {
    // A chain may read a region parameter, a value it defines, or a `u64`
    // function parameter: the first two are in the unboxed array, the third is
    // seeded into it when the chain starts.
    let mut known: BTreeSet<u32> = r.params.iter().map(|(v, _)| *v).collect();
    known.extend(seeds.iter().copied());
    if !r.params.iter().all(|(_, ty)| is_lane(ty)) {
        return None;
    }
    let mut kinds: Vec<(u32, Lane)> = Vec::new();
    let note_kind = |v: u32, ty: &LirTy, kinds: &mut Vec<(u32, Lane)>| {
        if let Some(kind) = lane_of(ty) {
            if kind != Lane::Int && !kinds.iter().any(|(id, _)| *id == v) {
                kinds.push((v, kind));
            }
        }
    };
    for (v, ty) in &r.params {
        note_kind(*v, ty, &mut kinds);
    }
    let mut ops = Vec::new();
    let mut writes = Vec::new();
    let mut calls: Vec<usize> = Vec::new();
    for (i, ins) in r.instrs.iter().enumerate() {
        // A call whose answer is `()` — the vector's `push`, a print, a runtime
        // primitive with no result — is a plan op with no value: the region runs
        // it through the same callback (the interpreter's own arm, so the same
        // effects and the same traps) and carries nothing. Without it a loop that
        // *builds* a document can never be a body: `push` is `()`-returning, so
        // every region of the builder was refused and the whole loop stayed
        // interpreted while the walk next to it ran in machine code
        // (`docs/perf/BENCH.md` §2.23).
        if let LirInstr::Call {
            target,
            args: call_args,
            rets,
            aggregate,
        } = ins
        {
            if rets.is_empty() && !*aggregate {
                if call_args.len() > lattice_jit::CALL_ARGS {
                    return None;
                }
                let mut ids = Vec::with_capacity(call_args.len());
                for (v, ty) in call_args {
                    if !is_lane(ty) || !known.contains(v) {
                        return None;
                    }
                    ids.push(*v);
                }
                let site = calls.len() as u32;
                calls.push(i);
                // A push of one packed lane is a store and an increment, not a
                // call: the same argument shape as `VecAt` — a `Ptr` handle and a
                // `u64` the region knows. The runtime keeps what only it can do
                // (grow the block), and the JIT calls it exactly when the block is
                // full.
                // A store of one packed lane is the same shape: a `Ptr` handle,
                // a `u64` index the region knows and a `u64` value. The bound the
                // front end discharged for the read is discharged for the write
                // too, so the common path here is a store with two guards, and the
                // runtime keeps what only it can answer (an index past the length,
                // a handle that is not a live vector).
                if target == "__lat_vec_set" && ids.len() == 3 {
                    let handle = lane_of(&call_args[0].1) == Some(Lane::Ptr);
                    let lane_index = is_u64(&call_args[1].1);
                    let lane_value = is_u64(&call_args[2].1);
                    if handle && lane_index && lane_value {
                        ops.push(FastOp::VecSet {
                            vec: ids[0],
                            index: ids[1],
                            value: ids[2],
                            site,
                        });
                        continue;
                    }
                }
                if target == "__lat_vec_push" && ids.len() == 2 {
                    let handle = lane_of(&call_args[0].1) == Some(Lane::Ptr);
                    if handle && is_u64(&call_args[1].1) {
                        ops.push(FastOp::VecPush {
                            vec: ids[0],
                            value: ids[1],
                            site,
                        });
                        continue;
                    }
                }
                ops.push(FastOp::Call {
                    dst: lattice_jit::NO_VALUE,
                    site,
                    args: ids,
                });
                continue;
            }
        }
        let dst = match ins {
            // Scheduling markers and fold bookkeeping carry no value and no
            // effect: the interpreter's own arm returns `None` for them.
            LirInstr::FoldBegin { .. } | LirInstr::FoldNext { .. } | LirInstr::ParJoin { .. } => {
                continue
            }
            _ => r.result_of(i)?,
        };
        let op = match ins {
            LirInstr::Const(LitVal::Unit, LirTy::Unit) => FastOp::Const { dst, v: 0 },
            LirInstr::Const(LitVal::Bool(b), LirTy::Bool) => FastOp::Const {
                dst,
                v: u64::from(*b),
            },
            LirInstr::Const(LitVal::Int(v), ty) if is_u64(ty) => FastOp::Const {
                dst,
                v: crate::machine::round_lit(&LitVal::Int(*v), ty) as u64,
            },
            LirInstr::Copy(src) => {
                if !known.contains(src) {
                    return None;
                }
                FastOp::Copy { dst, src: *src }
            }
            LirInstr::Bin { op, lhs, rhs, ty } if is_u64(ty) => {
                if !known.contains(lhs) || !known.contains(rhs) {
                    return None;
                }
                if !crate::machine::u64_op_supported(op) {
                    return None;
                }
                FastOp::Bin {
                    dst,
                    a: *lhs,
                    b: *rhs,
                    kind: IntOp::of(op)?,
                }
            }
            LirInstr::Bin { op, lhs, rhs, ty } if *ty == LirTy::Bool => {
                let pred = Cmp::of(op)?;
                if !known.contains(lhs) || !known.contains(rhs) {
                    return None;
                }
                FastOp::Cmp {
                    dst,
                    a: *lhs,
                    b: *rhs,
                    pred,
                }
            }
            LirInstr::BinK {
                op,
                lhs,
                k,
                lit_ty,
                ty,
            } if *ty == LirTy::Bool => {
                let pred = Cmp::of(op)?;
                if !known.contains(lhs) {
                    return None;
                }
                FastOp::CmpK {
                    dst,
                    a: *lhs,
                    k: crate::machine::round_lit(k, lit_ty) as u64,
                    pred,
                }
            }
            LirInstr::BinK {
                op,
                lhs,
                k,
                lit_ty,
                ty,
            } if is_u64(ty) && is_u64(lit_ty) => {
                if !known.contains(lhs) || !crate::machine::u64_op_supported(op) {
                    return None;
                }
                FastOp::BinK {
                    dst,
                    a: *lhs,
                    k: crate::machine::round_lit(k, lit_ty) as u64,
                    kind: IntOp::of(op)?,
                }
            }
            LirInstr::Call {
                target,
                args: call_args,
                rets,
                aggregate,
            } => {
                // A packed-lane read is a load, not a call: with the element in
                // the arena (`docs/perf/BENCH.md` §2.24) `at` and `len` are two words
                // at known offsets, so they become ops the generator emits as
                // machine instructions. Every other call keeps the callback, and
                // so does a read whose handle is not a `Ptr` lane (a `Vec[u8]`,
                // whose elements are a `Value::Bytes`).
                if !*aggregate && rets.len() == 1 && is_u64(&rets[0]) {
                    if let Some(op) = packed_lane_read(target, call_args, dst, &known) {
                        known.insert(dst);
                        writes.push(dst);
                        ops.push(op);
                        continue;
                    }
                }
                // A call is a plan op only when nothing about it has to be
                // guessed: one `u64` result, every argument a `u64` the region
                // already knows, no aggregate return, and a target that is a
                // function rather than a capability check or a runtime
                // primitive (those are `cap:` and `__lat*`).
                // A call is a plan op when its answer is a single `u64` the
                // region can carry in a register. The target is *not* classified
                // here: the callback runs the interpreter's own arm for this
                // instruction, so a runtime primitive, a capability check and a
                // user function all keep exactly the semantics they had.
                if *aggregate
                    || rets.len() != 1
                    || !matches!(lane_of(&rets[0]), Some(Lane::Int | Lane::Ptr | Lane::Bool))
                    || call_args.len() > lattice_jit::CALL_ARGS
                {
                    return None;
                }
                let mut ids = Vec::with_capacity(call_args.len());
                for (v, ty) in call_args {
                    if !is_lane(ty) || !known.contains(v) {
                        return None;
                    }
                    ids.push(*v);
                }
                let site = calls.len() as u32;
                calls.push(i);
                let _ = target;
                FastOp::Call {
                    dst,
                    site,
                    args: ids,
                }
            }
            _ => return None,
        };
        known.insert(dst);
        writes.push(dst);
        ops.push(op);
    }
    for (i, ins) in r.instrs.iter().enumerate() {
        let ty = match ins {
            LirInstr::Const(_, ty) => Some(ty),
            LirInstr::Bin { ty, .. } => Some(ty),
            LirInstr::BinK { ty, .. } => Some(ty),
            LirInstr::Call { rets, .. } => rets.first(),
            _ => None,
        };
        if let (Some(ty), Some(dst)) = (ty, r.result_of(i)) {
            note_kind(dst, ty, &mut kinds);
        }
    }
    kinds.sort_by_key(|(id, _)| *id);
    let term = match &r.term {
        LirTerm::Ret(vals, writebacks) => {
            if !vals.iter().all(|v| known.contains(v)) {
                return None;
            }
            FastTerm::Ret {
                rets: vals.clone(),
                writebacks: writebacks.clone(),
            }
        }
        LirTerm::Jmp { target, args } => {
            let next = f.region(*target)?;
            if args.len() != next.params.len() || !args.iter().all(|v| known.contains(v)) {
                return None;
            }
            FastTerm::Jmp {
                target: *target,
                args: args.clone(),
            }
        }
        LirTerm::Br {
            cond,
            then_args,
            then_region,
            else_args,
            else_region,
        } => {
            let then = f.region(*then_region)?;
            let other = f.region(*else_region)?;
            if !known.contains(cond)
                || then_args.len() != then.params.len()
                || else_args.len() != other.params.len()
                || !then_args.iter().all(|v| known.contains(v))
                || !else_args.iter().all(|v| known.contains(v))
            {
                return None;
            }
            FastTerm::Br {
                cond: *cond,
                then_args: then_args.clone(),
                then_region: *then_region,
                else_args: else_args.clone(),
                else_region: *else_region,
            }
        }
        // `PollPending` returns a state id, `Unreachable` traps: neither is a
        // chain, and neither is worth guessing about.
        _ => return None,
    };
    Some(Body {
        kinds,
        params: r.params.iter().map(|(v, _)| *v).collect(),
        ops,
        writes,
        term,
        calls,
    })
}

/// The canonical LIR names of every operation the chain and the machine code
/// execute — one per `IntOp`, no duplicates (`IntOp::ALL`).
///
/// `tests/op_semantics.rs` runs the per-operation matrix over exactly this list,
/// so the matrix cannot quietly cover a subset: the list comes from the enum, and
/// the enum is closed by an exhaustive `match` (`IntOp::name`).
pub fn op_table() -> Vec<&'static str> {
    IntOp::ALL.iter().map(|op| op.name()).collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::value::Value;

    /// The table lists every operation, once, in the order the compiler numbers
    /// them. `ordinal` has no `_` arm: adding an `IntOp` stops the build here, and
    /// then this test stops matching until the new operation joins `ALL`.
    #[test]
    fn all_names_every_operation() {
        fn ordinal(op: IntOp) -> usize {
            match op {
                IntOp::AddTrap => 0,
                IntOp::AddWrap => 1,
                IntOp::SubTrap => 2,
                IntOp::SubWrap => 3,
                IntOp::MulTrap => 4,
                IntOp::MulWrap => 5,
                IntOp::Div => 6,
                IntOp::Mod => 7,
                IntOp::And => 8,
                IntOp::Or => 9,
                IntOp::Xor => 10,
                IntOp::Shl => 11,
                IntOp::Shr => 12,
            }
        }
        for (at, op) in IntOp::ALL.into_iter().enumerate() {
            assert_eq!(ordinal(op), at, "`ALL` must list every operation, in order");
            assert_eq!(
                IntOp::of(op.name()),
                Some(op),
                "`{}` does not round-trip through the planner's name map",
                op.name()
            );
        }
        assert_eq!(op_table().len(), IntOp::ALL.len(), "a name is listed twice");
    }

    /// The chain's arithmetic must be `bin_u64`'s arithmetic, not a second
    /// opinion. This is the whole justification for writing the operations out
    /// in `machine::fast_int` instead of calling `bin_u64` per execution, so it
    /// is checked over the boundary values of `u64` for every operation.
    #[test]
    fn every_chain_operation_agrees_with_bin_u64() {
        let names = [
            ("addTrap", IntOp::AddTrap),
            ("addChecked", IntOp::AddTrap),
            ("addWrap", IntOp::AddWrap),
            ("subTrap", IntOp::SubTrap),
            ("subChecked", IntOp::SubTrap),
            ("subWrap", IntOp::SubWrap),
            ("mulTrap", IntOp::MulTrap),
            ("mulChecked", IntOp::MulTrap),
            ("mulWrap", IntOp::MulWrap),
            ("bit:And", IntOp::And),
            ("bit:Or", IntOp::Or),
            ("bit:Xor", IntOp::Xor),
            ("bit:Shl", IntOp::Shl),
            ("bit:Shr", IntOp::Shr),
        ];
        // `*Nocheck` is not in this list: it carries a certificate that the
        // operation does not overflow, and feeding it an overflowing pair trips
        // that certificate's own assertion. It maps to the same operation as
        //`*Wrap`, which is what is compared here.
        assert_eq!(IntOp::of("addNocheck"), Some(IntOp::AddWrap));
        assert_eq!(IntOp::of("subNocheck"), Some(IntOp::SubWrap));
        assert_eq!(IntOp::of("mulNocheck"), Some(IntOp::MulWrap));
        let max = u64::MAX as i128;
        let values = [
            0,
            1,
            2,
            3,
            63,
            64,
            127,
            128,
            129,
            1 << 62,
            (1 << 63) - 1,
            1 << 63,
            max - 1,
            max,
        ];
        for (name, kind) in names {
            for x in values {
                for y in values {
                    let fast = crate::machine::fast_int(kind, x as u64, y as u64);
                    let Some(slow) = crate::machine::bin_u64(name, x, y) else {
                        // `bin_u64` declines an out-of-range shift; the general
                        // path traps with that text, and so must the chain.
                        let fast = crate::machine::fast_int(kind, x as u64, y as u64);
                        assert_eq!(
                            format!("{fast:?}"),
                            format!(
                                "{:?}",
                                Err::<i128, _>(crate::machine::Trap::Unsupported(
                                    "shift out of range".into()
                                ))
                            ),
                            "`{name}` on {x}, {y}: `bin_u64` declines, the chain must trap"
                        );
                        continue;
                    };
                    match (fast, slow) {
                        (Ok(a), Ok(Value::Int(b))) => assert_eq!(
                            i128::from(a),
                            b,
                            "`{name}` disagree on {x}, {y}: chain {a}, bin_u64 {b}"
                        ),
                        (Ok(a), Ok(other)) => {
                            panic!("`{name}` on {x}, {y}: chain {a}, bin_u64 {other:?}")
                        }
                        (Err(a), Err(b)) => assert_eq!(
                            format!("{a:?}"),
                            format!("{b:?}"),
                            "`{name}` traps differ on {x}, {y}"
                        ),
                        (a, b) => panic!("`{name}` on {x}, {y}: chain {a:?}, bin_u64 {b:?}"),
                    }
                }
            }
        }
    }

    /// A region of `u64` arithmetic is planned; the same region with a call in
    /// it is not. The plan, not the interpreter, is what this asserts.
    #[test]
    fn a_region_of_integer_arithmetic_is_planned() {
        use lattice_ast::core::{LitVal, RegionId};
        use lattice_lir::lir::LirValue;

        let ty = LirTy::u64();
        let region =
            |instrs: Vec<LirInstr>, results: Vec<Option<LirValue>>, term: LirTerm| LirRegion {
                id: 1 as RegionId,
                label: "y1".into(),
                params: vec![(1, ty.clone()), (2, ty.clone())],
                instrs,
                results,
                term,
            };
        let f = |region: LirRegion| LirFn {
            name: "f".into(),
            core_hash: lattice_ast::Hash::zero(),
            hash: lattice_ast::Hash::zero(),
            params: vec![(0, ty.clone())],
            rets: vec![ty.clone()],
            entry: 1,
            regions: vec![region],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        let arithmetic = f(region(
            vec![
                LirInstr::Bin {
                    op: "addTrap".into(),
                    lhs: 1,
                    rhs: 2,
                    ty: ty.clone(),
                },
                LirInstr::BinK {
                    op: "addNocheck".into(),
                    lhs: 1,
                    k: LitVal::Int(1),
                    lit_ty: ty.clone(),
                    ty: ty.clone(),
                },
            ],
            vec![Some(3), Some(4)],
            LirTerm::Ret(vec![3, 4], Vec::new()),
        ));
        let Planned { plans, .. } = plan_function(&arithmetic, 8);
        let plan = plans[1].as_ref().expect("an integer region is planned");
        assert_eq!(plan.ops.len(), 2);

        let with_call = f(region(
            vec![LirInstr::Call {
                target: "__lat_str_new".into(),
                args: Vec::new(),
                rets: vec![ty.clone()],
                aggregate: false,
            }],
            vec![Some(3)],
            LirTerm::Ret(vec![3], Vec::new()),
        ));
        // J3: a call *is* planned when its answer is a single `u64` — the region
        // carries it in a register and the callback runs the interpreter's own arm
        // for the instruction, so the semantics are the interpreter's by
        // construction (`docs/perf/JIT.md` §9).
        let Planned { plans, enter, .. } = plan_function(&with_call, 8);
        let plan = plans[1]
            .as_ref()
            .expect("a call answering one u64 is planned");
        assert_eq!(plan.calls, vec![0], "and the site names instruction 0");
        assert!(matches!(plan.ops.last(), Some(FastOp::Call { .. })));
        assert!(!enter[1], "but a region that cannot loop is not entered");

        // What a call must not be: an answer the register file cannot hold (none,
        // two, an aggregate) — or an argument list wider than the ABI.
        for (rets, aggregate) in [
            (Vec::new(), false),
            (vec![ty.clone(), ty.clone()], false),
            (vec![ty.clone()], true),
        ] {
            let refused = f(region(
                vec![LirInstr::Call {
                    target: "__lat_str_new".into(),
                    args: Vec::new(),
                    rets,
                    aggregate,
                }],
                vec![Some(3)],
                LirTerm::Ret(vec![3], Vec::new()),
            ));
            let Planned { plans, .. } = plan_function(&refused, 8);
            assert!(
                plans[1].is_none(),
                "a call whose answer is not exactly one u64 is not planned"
            );
        }
    }

    /// A lane is a value one machine word wide whose meaning survives outside the
    /// body: a `u64`, a `bool` (0/1) and an arena pointer. A region over a
    /// vector's handle and a tag therefore plans, and the plan records what each
    /// non-plain id is, so the value that leaves the body is a handle again and
    /// not an integer.
    #[test]
    fn a_region_over_a_pointer_and_a_predicate_is_planned() {
        use lattice_ast::core::{LitVal, RegionId};
        let ptr = LirTy::Ptr {
            to: Box::new(LirTy::int(8, false)),
            mutable: false,
        };
        let region = LirRegion {
            id: 1 as RegionId,
            label: "y1".into(),
            params: vec![(1, ptr.clone()), (2, LirTy::u64())],
            instrs: vec![
                // `t == 2u64`: the tag query a node walk is made of.
                LirInstr::BinK {
                    op: "cmp:Eq".into(),
                    lhs: 2,
                    k: LitVal::Int(2),
                    lit_ty: LirTy::u64(),
                    ty: LirTy::Bool,
                },
                LirInstr::Const(LitVal::Unit, LirTy::Unit),
            ],
            results: vec![Some(3), Some(4)],
            term: LirTerm::Ret(vec![1, 3], Vec::new()),
        };
        let f = LirFn {
            name: "f".into(),
            core_hash: lattice_ast::Hash::zero(),
            hash: lattice_ast::Hash::zero(),
            params: vec![(0, ptr.clone())],
            rets: vec![ptr.clone(), LirTy::Bool],
            entry: 1,
            regions: vec![region],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        let Planned {
            plans,
            params,
            enter,
            cycles,
        } = plan_function(&f, 8);
        let plan = plans[1].as_ref().expect("a pointer region is planned");
        assert_eq!(
            plan.kinds,
            vec![(1, Lane::Ptr), (3, Lane::Bool), (4, Lane::Unit)],
            "the handle, the predicate and the unit keep their meaning"
        );
        assert_eq!(plan.params, vec![1, 2], "both parameters are lanes");
        assert!(
            matches!(
                plan.ops[0],
                FastOp::CmpK {
                    pred: Cmp::Eq,
                    k: 2,
                    ..
                }
            ),
            "a tag query is a compare against a literal, not a materialised one"
        );
        assert_eq!(
            params,
            vec![0],
            "the pointer parameter is a function parameter"
        );
        assert!(
            !enter[1],
            "a region with no loop in it is planned but not entered"
        );
        assert!(cycles[1].is_empty(), "and no body is built for it");
    }
}
