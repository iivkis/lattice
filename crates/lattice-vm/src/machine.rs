//! The LIR interpreter (SPEC §11.1).
//!
//! Values live in SSA slots, aggregates are copied by value, and every allocation
//! comes out of a 64-byte-aligned arena so a `Load`/`Store` can never be
//! misaligned. Nothing here panics on a malformed program: a bad opcode, a missing
//! value, a double free or an exhausted budget all become a [`Trap`], which the
//! caller turns into a diagnostic.

use crate::fast::{Cmp, FastOp, FastTerm, IntOp};
use crate::value::{canonicalize_nan, Value};
use crate::ARENA_ALIGN;
use lattice_ast::core::RegionId;
use lattice_ast::core::{CmpPred, FloatTy, LitVal, ReduceOrder};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use lattice_lir::lir::{
    reduction_plan, FfiParamMode, LirFn, LirInstr, LirProgram, LirTerm, LirTy, LirValue,
};
use lattice_runtime::record::{RecordKind, TraceRecord};
use lattice_runtime::recorder::Recorder;
use std::cell::RefCell;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;
use std::sync::Arc;

/// What stopped execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Trap {
    /// A value that no instruction defined.
    UnboundValue(LirValue),
    /// `*p` where `p` is not a live allocation.
    BadPointer(u32),
    /// A read past the end of an allocation.
    OutOfBounds { offset: usize, len: usize },
    /// A free of an already-freed or never-allocated block.
    BadFree(u32),
    /// The arena is exhausted.
    ArenaFull { wanted: usize },
    /// Integer division or remainder by zero.
    DivisionByZero,
    /// Checked arithmetic left its width. §5 makes overflow a rejected program,
    /// so this is unreachable in verified code; when a proof was skipped it is
    /// the value that says so, not an "unsupported opcode".
    Overflow {
        value: i128,
        bits: u32,
        signed: bool,
    },
    /// An opcode the VM does not implement.
    Unsupported(String),
    /// A call to a function that is not in the program.
    NoSuchFunction(String),
    /// Recursion deeper than the frame limit.
    CallDepth,
    /// The step budget ran out.
    Budget,
    /// Reading an uninitialised value, or a value that was zeroised.
    Poison,
    /// The runtime primitive failed.
    Runtime(String),
    /// A capability the verified mask does not contain.
    CapDenied(String),
}

impl Trap {
    pub fn diagnostic(&self) -> Diagnostic {
        let (code, msg) = match self {
            Trap::UnboundValue(v) => (ErrorCode::Backend, format!("LIR value %{v} is undefined")),
            Trap::BadPointer(p) => (ErrorCode::Backend, format!("pointer {p} is not live")),
            Trap::OutOfBounds { offset, len } => (
                ErrorCode::Bounds,
                format!("access at {offset} is outside a {len}-byte block"),
            ),
            Trap::BadFree(p) => (ErrorCode::Backend, format!("free of non-live block {p}")),
            Trap::ArenaFull { wanted } => (
                ErrorCode::Backend,
                format!("arena exhausted at {wanted} bytes"),
            ),
            Trap::DivisionByZero => (ErrorCode::Backend, "division by zero".to_string()),
            Trap::Overflow {
                value,
                bits,
                signed,
            } => (
                ErrorCode::Backend,
                format!(
                    "`{value}` does not fit in {}{bits} (checked arithmetic)",
                    if *signed { "i" } else { "u" }
                ),
            ),
            Trap::Unsupported(op) => (ErrorCode::Backend, format!("unsupported LIR op `{op}`")),
            Trap::NoSuchFunction(f) => (ErrorCode::Backend, format!("no such function `{f}`")),
            Trap::CallDepth => (
                ErrorCode::Termination,
                "call depth limit exceeded".to_string(),
            ),
            Trap::Budget => (ErrorCode::Termination, "step budget exhausted".to_string()),
            Trap::Poison => (
                ErrorCode::Backend,
                "read of an uninitialised value".to_string(),
            ),
            Trap::Runtime(m) => (ErrorCode::Concurrency, m.clone()),
            Trap::CapDenied(c) => (
                ErrorCode::RuntimeCap,
                format!("capability `{c}` is not in the verified mask"),
            ),
        };
        Diagnostic::new(code, Span::dummy(), msg).with_subcode("VM")
    }
}

/// The arena: bump allocation, 64-byte aligned, with liveness tracking so a double
/// free or a use-after-free is a trap rather than undefined behaviour.
pub struct Arena {
    data: Vec<u8>,
    blocks: BTreeMap<u32, Block>,
    limit: usize,
    bump: usize,
}

struct Block {
    len: usize,
    live: bool,
}

impl Arena {
    pub fn new(limit: usize) -> Arena {
        Arena {
            data: vec![0; limit.min(1 << 20)],
            blocks: BTreeMap::new(),
            limit,
            bump: 0,
        }
    }

    pub fn live_blocks(&self) -> usize {
        self.blocks.values().filter(|b| b.live).count()
    }

    /// Allocate `len` bytes, 64-byte aligned. The offset is the pointer value.
    pub fn alloc(&mut self, len: usize) -> Result<u32, Trap> {
        let start = self.bump.div_ceil(ARENA_ALIGN) * ARENA_ALIGN;
        let end = start.saturating_add(len.max(1));
        if end > self.limit {
            return Err(Trap::ArenaFull { wanted: end });
        }
        if end > self.data.len() {
            self.data.resize(end, 0);
        }
        // Fresh memory is zeroed, so a read of unwritten bytes is deterministic.
        for b in &mut self.data[start..end] {
            *b = 0;
        }
        self.bump = end;
        self.blocks.insert(
            start as u32,
            Block {
                len: len.max(1),
                live: true,
            },
        );
        Ok(start as u32)
    }

    pub fn free(&mut self, ptr: u32) -> Result<(), Trap> {
        match self.blocks.get_mut(&ptr) {
            Some(b) if b.live => {
                b.live = false;
                Ok(())
            }
            Some(_) => Err(Trap::BadFree(ptr)),
            None => Err(Trap::BadFree(ptr)),
        }
    }

    /// The live block that contains `ptr`, with the block's start.
    ///
    /// A pointer may point *inside* a block: a slice view with a non-zero start
    /// is such a pointer, and so is a borrow of a field. Resolving by
    /// containment is what makes an interior address a real address, the way it
    /// is in the native model; `free` deliberately keeps requiring the exact
    /// start, so releasing an interior pointer stays an error (DEVIATIONS D-82).
    fn block_at(&self, ptr: u32) -> Result<(u32, &Block), Trap> {
        if let Some(b) = self.blocks.get(&ptr) {
            if b.live {
                return Ok((ptr, b));
            }
        }
        let (&start, b) = self
            .blocks
            .range(..=ptr)
            .next_back()
            .ok_or(Trap::BadPointer(ptr))?;
        if b.live && (ptr as usize) < (start as usize).saturating_add(b.len) {
            Ok((start, b))
        } else {
            Err(Trap::BadPointer(ptr))
        }
    }

    /// Bytes from `ptr` to the end of its block: the length a view has.
    pub fn len_at(&self, ptr: u32) -> Result<usize, Trap> {
        let (start, b) = self.block_at(ptr)?;
        Ok(b.len - (ptr as usize - start as usize))
    }

    pub fn read(&self, ptr: u32, offset: usize, len: usize) -> Result<&[u8], Trap> {
        let (start, b) = self.block_at(ptr)?;
        let rel = (ptr - start) as usize;
        if rel + offset + len > b.len {
            return Err(Trap::OutOfBounds {
                offset: rel + offset,
                len: b.len,
            });
        }
        let start = ptr as usize + offset;
        Ok(&self.data[start..start + len])
    }

    /// Move `len` bytes inside the block `ptr`, from `from` to `to`.
    ///
    /// This is `memmove`, not a copy: the ranges may overlap, and moving a tail up
    /// or down inside one block is the whole of `Vec::insert` and `Vec::remove`.
    /// Doing it here instead of read-into-a-`Vec`-and-write-back is what keeps a
    /// deque push from allocating: `vecbuf` has no buffer of its own and must not
    /// grow one.
    pub fn move_within(
        &mut self,
        ptr: u32,
        from: usize,
        to: usize,
        len: usize,
    ) -> Result<(), Trap> {
        let (start, b) = self.block_at(ptr)?;
        let rel = (ptr - start) as usize;
        if rel + from + len > b.len || rel + to + len > b.len {
            return Err(Trap::OutOfBounds {
                offset: rel + from.max(to),
                len: b.len,
            });
        }
        let base = ptr as usize;
        self.data
            .copy_within(base + from..base + from + len, base + to);
        Ok(())
    }

    pub fn write(&mut self, ptr: u32, offset: usize, bytes: &[u8]) -> Result<(), Trap> {
        let (start, b) = self.block_at(ptr)?;
        let rel = (ptr - start) as usize;
        if rel + offset + bytes.len() > b.len {
            return Err(Trap::OutOfBounds {
                offset: rel + offset,
                len: b.len,
            });
        }
        let start = ptr as usize + offset;
        self.data[start..start + bytes.len()].copy_from_slice(bytes);
        Ok(())
    }

    /// `ExplicitZeroize`: overwrite the rest of the block with zeros.
    pub fn zeroize(&mut self, ptr: u32) -> Result<(), Trap> {
        let len = self.len_at(ptr)?;
        let start = ptr as usize;
        for b in &mut self.data[start..start + len] {
            *b = 0;
        }
        Ok(())
    }
}

/// The runtime primitives the VM dispatches to (`lattice-runtime` owns the real
/// ones; the VM only needs the shape).
pub trait RuntimeHook {
    fn call(&mut self, primitive: &str, args: &[Value]) -> Result<Value, Trap>;
}

/// A runtime that refuses every primitive: the honest default.
pub struct NoRuntime;

impl RuntimeHook for NoRuntime {
    fn call(&mut self, primitive: &str, _args: &[Value]) -> Result<Value, Trap> {
        Err(Trap::Runtime(format!(
            "{primitive} requires the runtime, which is not attached"
        )))
    }
}

/// A runtime that accepts every primitive and records it. Used by the conformance
/// harness and by replay tests.
#[derive(Default)]
pub struct RecordingRuntime {
    pub calls: Vec<String>,
}

impl RuntimeHook for RecordingRuntime {
    fn call(&mut self, primitive: &str, _args: &[Value]) -> Result<Value, Trap> {
        self.calls.push(primitive.to_string());
        Ok(match primitive {
            p if p.starts_with("chan.") || p.starts_with("mutex.") => Value::Unit,
            p if p.starts_with("task.") => Value::Int(0),
            _ => Value::Unit,
        })
    }
}

/// One bounded channel (SPEC §4.6.4, D-104 phase 2): a FIFO of at most
/// `cap` values with a sender census — `recv` answers `None` once the
/// queue is drained and the census reaches zero, and a dead receiver
/// fails every later `send` with the value handed back.
struct ChanState {
    cap: usize,
    queue: VecDeque<Value>,
    senders: u32,
    receiver_alive: bool,
}

/// What a strand is parked on in the fake reactor (REACTOR.md §2/§7):
/// the wakeup contract is by connection index and generation — the
/// deterministic VM twin of a CQE's `(conn_idx, generation, op)`.
#[derive(Clone, Copy, PartialEq, Eq)]
enum NetPend {
    Accept,
    Recv(usize),
    Send(usize),
}

/// One provided-buffer pool slot: an arena allocation the handler may
/// borrow as a slice. `borrowed` is set by `net.recv` and cleared by
/// release/eviction — the pool lent it, the handler must give it back.
struct FakeSlot {
    ptr: u32,
    len: usize,
    borrowed: bool,
}

/// Per-connection state in the fake reactor (REACTOR.md §3): the owned
/// accumulation buffer (`acc`) and its send twin are the connection's
/// own memory, never the pool's; `ready` holds delivered-but-unconsumed
/// pool slots, whose count is the burst accounting of §3.
struct FakeConn {
    generation: u64,
    acc: Vec<u8>,
    send_acc: Vec<u8>,
    ready: VecDeque<usize>,
    in_flight_send: bool,
    slow: bool,
    /// The peer half-closed its side: `recv` answers end-of-stream once the
    /// delivered slots are drained. The fake has no sockets, so this is the
    /// only way a scripted scenario can say "the client is done sending" —
    /// without it a keep-alive worker waits for a second request forever
    /// (D-122).
    eof: bool,
}

/// One scripted network event (REACTOR.md §7): the fake is fed by
/// scripts, applied at scheduler-idle points (when nothing is runnable
/// the kernel has, in effect, already delivered them).
enum NetEvent {
    Accept,
    Arrive {
        conn: usize,
        generation: u64,
        data: Vec<u8>,
    },
    SendDone {
        conn: usize,
        generation: u64,
        n: usize,
    },
    /// The peer closed its write side (`net::script_close`).
    Eof {
        conn: usize,
        generation: u64,
    },
}

/// The deterministic fake reactor: a provided-buffer pool, the
/// connection table, and the event script. `net.*` primitives are
/// driver-owned like `chan.*`; handles pack `(generation, conn_idx)`.
struct FakeReactor {
    pool: Vec<Option<FakeSlot>>,
    slot_bytes: usize,
    cap_acc: usize,
    cap_acc_out: usize,
    k_burst: usize,
    conns: Vec<Option<FakeConn>>,
    generations: Vec<u64>,
    accept_q: VecDeque<usize>,
    script: VecDeque<NetEvent>,
    configured: bool,
    /// Events addressed to a `(conn, generation)` that is not live. §2 says the
    /// kernel already spent the slot, so they are dropped rather than fatal —
    /// but a script that asks for a connection nobody opened is a mistake, and
    /// a deadlock is the wrong way to learn about it. Kept for the report.
    stale: Vec<String>,
}

impl FakeReactor {
    fn new() -> FakeReactor {
        FakeReactor {
            pool: Vec::new(),
            slot_bytes: 0,
            cap_acc: 0,
            cap_acc_out: 0,
            k_burst: 0,
            conns: Vec::new(),
            generations: Vec::new(),
            accept_q: VecDeque::new(),
            script: VecDeque::new(),
            configured: false,
            stale: Vec::new(),
        }
    }

    fn free_slot(&self) -> Option<usize> {
        self.pool.iter().position(|s| s.is_none())
    }

    fn pool_free(&self) -> usize {
        self.pool.iter().filter(|s| s.is_none()).count()
    }

    /// The live connection for a packed handle, generation checked:
    /// a stale handle (index reused by a newer incarnation) is absent,
    /// which is the §2 drop-by-generation rule at the primitive level.
    fn live(&self, idx: usize, generation: u64) -> Option<&FakeConn> {
        let conn = self.conns.get(idx)?.as_ref()?;
        (conn.generation == generation).then_some(conn)
    }

    fn live_mut(&mut self, idx: usize, generation: u64) -> Option<&mut FakeConn> {
        let conn = self.conns.get_mut(idx)?.as_mut()?;
        (conn.generation == generation).then_some(conn)
    }
}

fn pack_conn(idx: usize, generation: u64) -> i128 {
    ((generation as i128) << 32) | idx as i128
}

fn unpack_conn(handle: i128) -> Option<(usize, u64)> {
    if handle < 0 {
        return None;
    }
    Some(((handle & 0xffff_ffff) as usize, (handle >> 32) as u64))
}

/// What a run produced.
#[derive(Clone, Debug, PartialEq)]
pub struct RunOutcome {
    pub rets: Vec<Value>,
    /// Final values of mutable pointer parameters, indexed by parameter slot.
    /// The caller uses these to thread `&mut` aggregates through a call.
    pub updates: Vec<(usize, Value)>,
    pub steps: u64,
    pub zeroized: usize,
    /// True when the function suspended instead of returning (async `$poll`).
    pub pending: Option<u32>,
    /// Values handed to the driver by a stream `yield` (D-104 stream
    /// driver); empty on every other exit.
    pub yielded: Vec<Value>,
}

/// How an unboxed integer chain (`crate::fast`) hands control back.
enum FastExit {
    /// The chain left the region it was planned for; the region is already bound
    /// and the interpreter continues from it.
    Next(u32),
    /// The chain reached a return, with the values the interpreter would return.
    Return(Vec<Value>, Vec<(usize, Value)>),
    /// Smart tier-up: the interpreted chain banked enough steps for machine
    /// code (`tier_threshold`). The named region is already bound (its
    /// parameters are in their slots); the interpreter re-enters it and
    /// `try_jit` compiles it now.
    TierUp(u32),
}

/// One `u64` operation of a chain, on 64-bit lanes.
///
/// The values of a chain are `u64` by construction (`crate::fast` plans nothing
/// else), so the operation is a single-register one, and the 128-bit form only
/// appears on the trap path, where the interpreter's `bin_u64` also reports the
/// un-truncated number. The semantics are `bin_u64`'s, written out because the
/// point of a chain is not to call a function that matches an opcode name per
/// execution; `crates/lattice-vm/src/fast.rs` holds the two together with a
/// differential test over the boundary values of `u64`.
#[inline]
pub(crate) fn fast_int(kind: IntOp, x: u64, y: u64) -> Result<u64, Trap> {
    let overflow = |value: i128| {
        Err(Trap::Overflow {
            value,
            bits: 64,
            signed: false,
        })
    };
    match kind {
        IntOp::AddTrap => match x.checked_add(y) {
            Some(v) => Ok(v),
            None => overflow(x as i128 + y as i128),
        },
        IntOp::AddWrap => Ok(x.wrapping_add(y)),
        IntOp::SubTrap => match x.checked_sub(y) {
            Some(v) => Ok(v),
            None => overflow(x as i128 - y as i128),
        },
        IntOp::SubWrap => Ok(x.wrapping_sub(y)),
        IntOp::MulTrap => match x.checked_mul(y) {
            Some(v) => Ok(v),
            // The reported value is the *true* product: `bin_u64` takes it in
            // `i128`, where two 64-bit operands wrap into a wider lane rather
            // than into zero. `2 * 2^63` therefore traps with `2^64`, not `0`.
            None => overflow(i128::wrapping_mul(x as i128, y as i128)),
        },
        IntOp::MulWrap => Ok(x.wrapping_mul(y)),
        // Unsigned lanes only (`plan_region` refuses a signed region): a zero
        // divisor is the interpreter's `DivisionByZero`, and every quotient fits
        // because the operands are 64 bits wide.
        IntOp::Div => match x.checked_div(y) {
            Some(v) => Ok(v),
            None => Err(Trap::DivisionByZero),
        },
        IntOp::Mod => match x.checked_rem(y) {
            Some(v) => Ok(v),
            None => Err(Trap::DivisionByZero),
        },
        IntOp::And => Ok(x & y),
        IntOp::Or => Ok(x | y),
        IntOp::Xor => Ok(x ^ y),
        // A shift amount of 64 or more shifts every bit out, which is what the
        // interpreter computes (`wrap_to` after a 128-bit shift); 128 or more is
        // the trap the general path reports.
        IntOp::Shl => {
            if y >= 128 {
                return Err(Trap::Unsupported("shift out of range".into()));
            }
            Ok(if y >= 64 { 0 } else { x.wrapping_shl(y as u32) })
        }
        IntOp::Shr => {
            if y >= 128 {
                return Err(Trap::Unsupported("shift out of range".into()));
            }
            Ok(if y >= 64 { 0 } else { x.wrapping_shr(y as u32) })
        }
    }
}

/// Interpreted steps a region/function must bank before smart tier-up
/// compiles it (`LAT_JIT` unset; `LAT_JIT=1` compiles at first entry).
///
/// The constants are a breakeven with a safety factor, in the step currency
/// the `cost` clauses already use. Measured on this machine (release):
/// compiling costs ~8us + 0.14us per instruction (encode probe against
/// `Program::compile_chain`), and a step saved by machine code is worth
/// ~6.6ns (J1 `arith` against the J0 interpreted chain), so breakeven is
/// ~1200 + 21xinstrs banked steps. The threshold sits ~6x past breakeven,
/// which buys the guarantee that matters: by the time anything compiles,
/// the interpreted work already done would have paid for the compilation
/// several times over, so smart mode is never slower than the pure
/// interpreter by more than one compilation per region - and regions
/// executed once (the common case in short `lat run` invocations and test
/// suites) are never compiled at all. A debug build scales both sides
/// together and lands on the same breakeven within the safety factor.
fn tier_threshold(instrs: u64) -> u64 {
    8192 + 128 * instrs
}

/// What `LAT_JIT_STATS` measures: the second executor's own bookkeeping.
///
/// `LAT_STATS` counts what the interpreter did and must not see a compiled
/// region, so the JIT has its own counters and its own switch. The interesting
/// number is `steps`: it says how much of the program actually ran in machine
/// code, which is what tells a slow benchmark apart from a refused region.
#[derive(Clone, Debug, Default)]
pub struct JitStats {
    /// Regions entered in machine code.
    pub entries: u64,
    /// Steps executed inside machine code (each matches one interpreter step).
    pub steps: u64,
    /// Edges taken out of a compiled region into another region.
    pub edges: u64,
    /// Returns out of a compiled region.
    pub returns: u64,
    /// Traps raised by machine code (overflow, shift range, budget).
    pub traps: u64,
    /// Plans refused at compile time, and the reasons, by `compile`'s message.
    pub refusals: BTreeMap<String, u64>,
    /// Regions compiled, and regions answered by the process-wide cache (J4).
    pub compiled: u64,
    pub reused: u64,
    /// Tier-up deferrals (smart mode): entries that interpreted instead of
    /// compiling, and compilations that happened after banking the threshold.
    pub tier_deferred: u64,
    pub tier_compiled: u64,
    /// Bytes of machine code the cache is holding, and the ones it turned away
    /// because the budget was full.
    pub bytes: usize,
    pub uncached: u64,
}

impl JitStats {
    /// The report `LAT_JIT_STATS=1` prints, in the shape `LAT_STATS` uses.
    pub fn report(&self) -> String {
        let mut out = String::new();
        out.push_str("forced jit (LAT_JIT_STATS)\n");
        out.push_str(&format!(
            "  entries {} steps {} edges {} returns {} traps {}\n",
            self.entries, self.steps, self.edges, self.returns, self.traps
        ));
        out.push_str(&format!(
            "  compiled {} reused {} refused {} bytes {} uncached {} tier-deferred {} tier-compiled {}\n",
            self.compiled,
            self.reused,
            self.refusals.values().sum::<u64>(),
            self.bytes,
            self.uncached,
            self.tier_deferred,
            self.tier_compiled
        ));
        for (reason, n) in &self.refusals {
            out.push_str(&format!("  refused {n} x {reason}\n"));
        }
        out
    }
}

/// What `LAT_STATS` measures (`docs/tools/DEBUGGING.md`), and nothing else.
///
/// The counters are a developer aid, not part of the language or of the CLI
/// contract: they are silent unless the switch is set, and the report says which
/// mode produced it, because the timed mode measures the interpreter with a
/// clock in the hot loop and that is not the same program.
#[derive(Clone, Debug, Default)]
pub struct Stats {
    /// Instructions executed per `LirInstr::family()` (§15.1 opcode families).
    pub families: BTreeMap<&'static str, u64>,
    /// `Runtime` builtins by primitive name: `__lat_vec_push` and friends are
    /// where a container-heavy program actually spends its time.
    pub runtime: BTreeMap<String, u64>,
    /// `Call` targets by symbol, for the same reason.
    pub callees: BTreeMap<String, u64>,
    /// Entries into a region, i.e. the transitions `docs/design/EXECUTION.md` §2
    /// prices separately from instructions.
    pub region_entries: u64,
    /// Certified slices taken inside poll segments (D-104 phase 2): the
    /// counter that proves `LAT_SLICE` actually cut.
    pub slices: u64,
    /// `Machine::call`s, i.e. how many frames were built.
    pub calls: u64,
    /// The largest number of bound value slots any one frame reached.
    pub max_frame_slots: usize,
    /// Nanoseconds inside `exec` per family; only filled in timed mode.
    pub nanos: BTreeMap<&'static str, u64>,
    /// Whether `exec` was timed, i.e. whether `nanos` means anything.
    pub timed: bool,
    /// Wall clock of the whole `run`, filled by the caller.
    pub elapsed: std::time::Duration,
}

impl Stats {
    /// The report, one line per family ordered by count, then the builtins.
    pub fn report(&self) -> String {
        use std::fmt::Write as _;
        let mut out = String::new();
        let total: u64 = self.families.values().sum();
        let _ = writeln!(
            out,
            "lat stats: {total} instructions, {} region entries, {} calls, max frame {} slots, \
             {} slices, {} steps{}",
            self.region_entries,
            self.calls,
            self.max_frame_slots,
            self.slices,
            total,
            if self.timed {
                format!(" (timed, {} ms)", self.elapsed.as_millis())
            } else {
                format!(" ({} ms)", self.elapsed.as_millis())
            }
        );
        let mut rows: Vec<(&str, u64, u64)> = self
            .families
            .iter()
            .map(|(family, count)| {
                (
                    *family,
                    *count,
                    self.nanos.get(family).copied().unwrap_or(0),
                )
            })
            .collect();
        rows.sort_by(|a, b| b.1.cmp(&a.1).then(a.0.cmp(b.0)));
        let _ = writeln!(
            out,
            "{:<14} {:>12} {:>10} {:>8}",
            "family", "count", "ns", "ns/op"
        );
        for (family, count, nanos) in rows {
            let per = if count > 0 && self.timed {
                format!("{:.1}", nanos as f64 / count as f64)
            } else {
                "-".to_string()
            };
            let total_ns = if self.timed {
                nanos.to_string()
            } else {
                "-".to_string()
            };
            let _ = writeln!(out, "{family:<14} {count:>12} {total_ns:>10} {per:>8}");
        }
        for (label, map) in [("callees", &self.callees), ("runtime", &self.runtime)] {
            if map.is_empty() {
                continue;
            }
            let mut rows: Vec<(&String, &u64)> = map.iter().collect();
            rows.sort_by(|a, b| b.1.cmp(a.1).then(a.0.cmp(b.0)));
            let _ = writeln!(out, "{label}:");
            for (name, count) in rows {
                let _ = writeln!(out, "  {name:<30} {count:>12}");
            }
        }
        out
    }
}

/// One call's place in the machine's slot array.
///
/// The ids are dense SSA names (`%0, %1, …`) that are function-scoped, so a
/// frame is a **range** of one array: `Machine::slots[base + id]`. A slot that
/// was never written is `None` (reading it is the same `UnboundValue` trap a
/// missing map entry was).
///
/// A frame used to own its own `Vec`, drawn from a pool on the way in and
/// returned on the way out. The array is one contiguous run of the stack instead,
/// so the pool is gone, a frame costs no allocation at all, and the slots of
/// neighbouring frames share cache lines instead of being scattered over the
/// heap. The width is known before the call — see `frame_width` — so the frame is
/// sized in one `resize` and no slot write has to ask whether the frame is long
/// enough.
#[derive(Clone, Copy, Debug, Default)]
struct Frame {
    base: usize,
    width: usize,
}

/// A parked strand (D-104 phase 3): its frames (bases rebased to the
/// first parked frame, so the snapshot is position-independent) and the
/// slot tail they own, plus the machine depth at park time.
struct StrandSnap {
    frames: Vec<Frame>,
    slots: Vec<Option<Value>>,
    depth: usize,
}

/// Why a poll segment ended (D-104 phase 3): the scheduler's wakeup
/// condition for the strand is read off this, never off a re-poll.
#[derive(Clone, Copy)]
enum PendReason {
    /// Certified slice: immediately runnable again.
    Slice,
    /// Virtual-clock wake time (`task.sleep`).
    Sleep(u64),
    /// Blocked on a channel operation: `(channel id, was_send)`.
    Chan(usize, bool),
    /// Blocked on the fake reactor (REACTOR.md §2): accept, recv or send.
    Net(NetPend),
    /// Blocked in `scope.join` on this nursery task id.
    Join(usize),
    /// A stream pump yielded a value and sent it: runnable again, but
    /// the scheduler should offer the turn to another strand first
    /// (fairness between producer and consumer, D-104 driver).
    YieldBreak,
}

/// One strand of the nursery scheduler: the poll entry body (`is_body`)
/// or a spawned task, carrying everything a segment boundary swaps:
/// parked frames, the resume region, the pending reason, the result.
struct PollStrand {
    index: usize,
    /// Trace label (`--trace`): the entry name for the body strand, the
    /// spawn target for a task (D-104 phase 3 events).
    label: String,
    args: Vec<Value>,
    started: bool,
    is_body: bool,
    /// Frame index where the strand starts in `Machine::frames`.
    frame0: usize,
    /// Slot index where the strand's first frame began.
    origin_base: usize,
    /// Machine depth when `frames.len() == frame0` (the strand boundary).
    base_depth: usize,
    snap: Option<StrandSnap>,
    resume: Option<(u32, Vec<Value>)>,
    pending: Option<PendReason>,
    done: Option<Vec<Value>>,
    /// Stream-pump strands (D-104 driver): the channel this strand
    /// sends yielded values into, and a yielded value waiting for room.
    pump_tx: Option<usize>,
    pending_yield: Option<Value>,
}

struct NurseryTask {
    strand: PollStrand,
}

struct Nursery {
    /// `None` only while the scheduler has the task taken out to run a
    /// segment of it (the borrow rules take it out; the id is stable).
    tasks: Vec<Option<NurseryTask>>,
}

/// The number of slots a function's frame needs: one past the largest value id
/// the function names, in its parameters, its instructions, its terminators or
/// its results.
///
/// Computed once, in `Machine::new`. A frame is sized from it at call entry, so
/// the interpreter's slot access is an index and not a "is the frame long
/// enough" decision per store (`docs/perf/BENCH.md` §2.9).
fn frame_width(f: &LirFn) -> usize {
    let mut top: LirValue = 0;
    let mut note = |v: LirValue| top = top.max(v);
    let mut reads: Vec<LirValue> = Vec::new();
    for (v, _) in &f.params {
        note(*v);
    }
    for region in &f.regions {
        for (v, _) in &region.params {
            note(*v);
        }
        for i in 0..region.instrs.len() {
            if let Some(v) = region.result_of(i) {
                note(v);
            }
            reads.clear();
            region.instrs[i].reads_into(&mut reads);
            for v in &reads {
                note(*v);
            }
        }
        for v in term_reads_of(&region.term) {
            note(*v);
        }
    }
    top as usize + 1
}

/// Which exit arguments of one region may be **moved** out of their slot rather
/// than copied into the next region's parameters.
///
/// Bit `i` is position `i` of the corresponding argument list; a list longer
/// than [`EDGE_ARGS`] is never moved.
#[derive(Clone, Copy, Debug, Default)]
struct EdgeMoves {
    jmp: u64,
    then_arm: u64,
    else_arm: u64,
}

/// A region together with the plan for its own exit.
///
/// The two are always wanted at the same moment — the interpreter enters a
/// region and then leaves it by that region's terminator — so they are stored
/// side by side: one table lookup per region entry, not two (`fib`, which is
/// nothing but entries, is where a second lookup was measurable).
#[derive(Clone, Copy)]
struct RegionSlot<'p> {
    region: &'p lattice_lir::lir::LirRegion,
    moves: EdgeMoves,
    /// Where this region's call plans start in `Machine::plans`: one entry per
    /// call site, in the order the region reaches them, so a plan is an index
    /// the machine can hold itself rather than a per-region vector it would
    /// have to borrow from inside the interpreter loop.
    plans: u32,
}

/// What a `Call` instruction's target turned out to be.
///
/// Every call used to test its target against each builtin family in turn — the
/// `cap:` prefix, two runtime prefixes, the one `print!` name, the derived
/// prefix — and then look the callee up in a `BTreeMap` by name. The answer is
/// the same for the same instruction on every call, so it is a property of the
/// program and is computed once, when the machine is built.
#[derive(Clone, Copy, PartialEq, Eq)]
enum CallPlan {
    /// A target the machine did not classify. The tests run at call time, in
    /// the order they always ran, so a name that is not a function still fails
    /// with the error that chain produced.
    Chain,
    /// `cap:<name>`: a runtime grant check. Reads no arguments.
    Cap,
    /// The vector runtime (`__lat_vec_…`).
    Vec,
    /// `__lat_io_write`, the one write a `print!`/`println!` ends in.
    Io,
    /// The string runtime (`__lat_str_…`).
    Str,
    /// A schema-driven `__lat_derive_…` operation.
    Derive,
    /// A program function, already resolved to its index.
    User(u32),
}

/// The plan for one call site, decided in the order the runtime used to decide.
fn call_plan(target: &str, by_name: &BTreeMap<&str, usize>) -> CallPlan {
    if target.starts_with("cap:") {
        return CallPlan::Cap;
    }
    if crate::vecbuf::is_builtin(target) {
        return CallPlan::Vec;
    }
    if target == "__lat_io_write" {
        return CallPlan::Io;
    }
    if crate::strbuf::is_builtin(target) {
        return CallPlan::Str;
    }
    if target.starts_with("__lat_derive_") {
        return CallPlan::Derive;
    }
    match by_name.get(target) {
        Some(index) => CallPlan::User(*index as u32),
        None => CallPlan::Chain,
    }
}

/// The arity up to which a call's arguments stay on the stack. Four covers every
/// call site in the benchmarks and in the standard library's hot paths; a wider
/// call takes the heap path it always took.
const SMALL_ARGS: usize = 4;

/// The longest edge argument list that is moved instead of copied: a bitmask is
/// the whole plan, and a call with more arguments simply copies.
const EDGE_ARGS: usize = 64;

/// Whether position `i` of an arm whose plan is `mask` is a move.
fn takes(mask: u64, i: usize) -> bool {
    i < EDGE_ARGS && mask & (1 << i) != 0
}

/// Whether a `Value` of this type owns a `Vec` (or a `String`/byte buffer) that a
/// clone has to duplicate. Only those are worth moving: for an `Int` a move and
/// a copy cost the same, and `fib` — which moves nothing but scalars — got
/// slower when the plan moved everything (`docs/design/EXECUTION.md` §3).
fn copies_an_allocation(ty: &LirTy) -> bool {
    matches!(ty, LirTy::Struct { .. } | LirTy::Arr { .. })
}

/// Compute, per region, which of its exit arguments are the **last read** of
/// that value and can therefore be moved out of the slot instead of cloned.
///
/// A region's exit is a read like any other: `jmp R [v]` reads `v`. Copying it
/// is what the SSA form makes unnecessary — the value is dead unless something
/// else reads it — and for an aggregate a copy is an allocation, which is where
/// `structure` and `vec` spend their time (`docs/design/EXECUTION.md` §3).
///
/// The rule is deliberately local and conservative. A value may be moved on an
/// exit argument when *all* of the following hold:
///
/// * copying it allocates — the target parameter is an aggregate
///   ([`copies_an_allocation`]). A scalar is a 32-byte `Value` either way, and
///   moving it would trade a copy for the same copy plus a store that empties
///   the slot, so the plan leaves scalars alone;
/// * no instruction in the whole function reads it (`LirInstr::reads_into`),
///   so nothing after the transition needs it;
/// * no terminator of a *different* region reads it, so a successor cannot
///   expect the slot to still hold it;
/// * it is not a function parameter — `Ret` reads every parameter to build the
///   `&mut` writebacks (D-79), which no instruction mentions;
/// * the taken arm mentions it exactly once, so two arguments of the same edge
///   cannot both claim it.
///
/// Termination is instant because the transition is the terminator: once the
/// edge is taken the region is done, and only the taken arm's arguments are
/// still to be read. Reads in the *other* arm therefore do not block a move.
fn edge_moves(f: &LirFn) -> Vec<EdgeMoves> {
    let top = f.regions.iter().map(|r| r.id).max().unwrap_or(0) as usize;
    let mut plans = vec![EdgeMoves::default(); top + 1];
    let params: std::collections::BTreeSet<LirValue> =
        f.params.iter().map(|(value, _)| *value).collect();

    let mut read_anywhere: std::collections::BTreeSet<LirValue> = Default::default();
    let mut term_reads: BTreeMap<LirValue, u32> = BTreeMap::new();
    let mut reads = Vec::new();
    for r in &f.regions {
        for ins in &r.instrs {
            reads.clear();
            ins.reads_into(&mut reads);
            read_anywhere.extend(reads.iter().copied());
        }
        for value in term_reads_of(&r.term) {
            *term_reads.entry(*value).or_insert(0) += 1;
        }
    }

    for r in &f.regions {
        // Reads of this region's own terminator: equal to `term_reads` exactly
        // when this region is the value's only terminator reader.
        let mut here: BTreeMap<LirValue, u32> = BTreeMap::new();
        for value in term_reads_of(&r.term) {
            *here.entry(*value).or_insert(0) += 1;
        }
        let movable = |value: LirValue| -> bool {
            !params.contains(&value)
                && !read_anywhere.contains(&value)
                && here.get(&value) == term_reads.get(&value)
        };
        // The parameter type at position `i` is the type of the value the edge
        // hands over, so it is also the type that says whether a copy allocates.
        let arm = |args: &[LirValue], target: RegionId| -> u64 {
            let Some(next) = f.region(target) else {
                return 0;
            };
            if args.len() > EDGE_ARGS {
                return 0;
            }
            let mut counts: BTreeMap<LirValue, u32> = BTreeMap::new();
            for value in args {
                *counts.entry(*value).or_insert(0) += 1;
            }
            let mut mask = 0u64;
            for (i, value) in args.iter().enumerate() {
                let allocates = next
                    .params
                    .get(i)
                    .is_some_and(|(_, ty)| copies_an_allocation(ty));
                if allocates && counts[value] == 1 && movable(*value) {
                    mask |= 1 << i;
                }
            }
            mask
        };
        let mut plan = EdgeMoves::default();
        match &r.term {
            LirTerm::Jmp { target, args } => plan.jmp = arm(args, *target),
            LirTerm::Br {
                then_args,
                then_region,
                else_args,
                else_region,
                ..
            } => {
                plan.then_arm = arm(then_args, *then_region);
                plan.else_arm = arm(else_args, *else_region);
            }
            _ => {}
        }
        plans[r.id as usize] = plan;
    }
    plans
}

/// Every value a terminator reads: the branch condition, the edge arguments,
/// and `Ret`'s returned values and writebacks.
fn term_reads_of(term: &LirTerm) -> Vec<&LirValue> {
    let mut out = Vec::new();
    match term {
        LirTerm::Br {
            cond,
            then_args,
            else_args,
            ..
        } => {
            out.push(cond);
            out.extend(then_args.iter());
            out.extend(else_args.iter());
        }
        LirTerm::Jmp { args, .. } | LirTerm::Suspend { args, .. } => out.extend(args.iter()),
        LirTerm::Yield { values, args, .. } => {
            out.extend(values.iter());
            out.extend(args.iter());
        }
        LirTerm::Ret(values, writebacks) => {
            out.extend(values.iter());
            out.extend(writebacks.iter().map(|(_, value)| value));
        }
        LirTerm::PollPending(_) | LirTerm::Unreachable => {}
    }
    out
}

/// The interpreter.
pub struct Machine<'p> {
    program: &'p LirProgram,
    pub arena: Arena,
    budget: u64,
    steps: u64,
    depth: usize,
    runtime: Box<dyn RuntimeHook>,
    caps: Vec<String>,
    /// The trace sink (§12.6): capability checks are recorded when present.
    trace: Option<Arc<Recorder>>,
    /// `LAT_STATS` counters (`docs/tools/DEBUGGING.md`). `None` means the switch is
    /// off, which is the only difference the hot loop can see.
    stats: Option<Stats>,
    /// The debug switches the loop reads, resolved once in `Machine::new`
    /// (`lattice_ast::debug::switches`): reading them is a `getenv`, and doing
    /// that per region entry cost 41 % of `fib` (`docs/perf/BENCH.md` §2.8).
    trace_vm: bool,
    derive_values: bool,
    /// Every function's region table and resolved name: built once, in
    /// `Machine::new`, so the hot loop never searches either. Each entry is the
    /// region plus the move plan for its own exit (`edge_moves`).
    tables: Vec<Vec<Option<RegionSlot<'p>>>>,
    exec: Vec<&'p LirFn>,
    by_name: BTreeMap<&'p str, usize>,
    /// The plan of every call site, region by region, in the order the region
    /// reaches them.
    plans: Vec<CallPlan>,
    /// How far into `plans` the running region has got. It is set when a region
    /// is entered and advanced by the `Call` arm, so a region that makes no
    /// calls — `arith` makes none at all — reads nothing per instruction.
    cursor: usize,
    /// Resume inputs of the last `Suspend` cut (D-104 phase 2): the poll
    /// driver in `call` reads these when a poll returns Pending.
    pending_args: Vec<Value>,
    /// Duration registered by the `task.sleep` primitive just before a cut.
    pending_sleep_ns: Option<u64>,
    /// Virtual clock in nanoseconds (§12.6): only the poll driver advances
    /// it, by declared sleep durations. Deterministic by construction.
    virtual_now_ns: u64,
    /// The channel table (D-104 phase 2): `chan.*` primitives are
    /// driver-owned like `task.sleep`, and handles are indices here.
    /// Shared behind `Rc` so the phase-3 scheduler can give several
    /// strand machines one table.
    chans: Rc<RefCell<Vec<ChanState>>>,
    /// The fake reactor (REACTOR.md §7, R1): the deterministic VM twin
    /// of the io_uring provided-buffer ring. `net.*` primitives are
    /// driver-owned like `chan.*`.
    nets: Rc<RefCell<FakeReactor>>,
    /// A channel operation that answered `Pending` in the current poll
    /// segment: `(channel id, was_send)`. The poll driver reads it at the
    /// cut to decide between resuming and the deadlock trap.
    pending_chan: Option<(usize, bool)>,
    /// A net operation that answered `Pending` in the current segment.
    pending_net: Option<NetPend>,
    /// Certified-slicing budget F (D-104 phase 2): inside a poll segment,
    /// a loop back-edge after F steps cuts the segment into a slice.
    /// `None` (the default) runs whole segments.
    slice_budget: Option<u64>,
    /// Step counter at the start of the current poll segment.
    seg_start_steps: u64,
    /// The last cut was a certified slice, not a suspension.
    pending_slice: bool,
    /// Certified slices taken by this machine (stats and tests; the
    /// programme cannot observe them).
    slices_taken: u64,
    /// The nursery stack (D-104 phase 3): `nursery.enter` pushes,
    /// `nursery.exit` pops, `nursery.spawn`/`nursery.join` address the
    /// top. Lowering keeps the depth at one (no nested scopes yet).
    nurseries: Vec<Nursery>,
    /// A `nursery.join` that answered `Pending` in the current segment.
    pending_join: Option<usize>,
    /// The call stack: `frames.last()` is the frame `exec` is running in.
    frames: Vec<Frame>,
    /// Every live frame's slots, in one array: frame `i` owns
    /// `slots[frames[i].base .. frames[i].base + frames[i].width]`. What was a
    /// `Vec` per frame plus a pool of reused frames is now a stack pointer —
    /// the array's length.
    slots: Vec<Option<Value>>,
    /// The slot count each function's frame needs, by function index.
    widths: Vec<usize>,
    /// Element values of live owned vectors, keyed by the object's pointer
    /// (§12.2 `Vec[T]`). The object header carries the length; the values live
    /// here because an aggregate element has no byte encoding of its own.
    vectors: std::collections::BTreeMap<u32, Vec<Value>>,
    /// Bytes a program wrote through the `print!` family (§12.2). The machine
    /// collects them instead of writing to the process streams directly, so a
    /// caller that is itself producing structured output (`--json`, the test
    /// runner) decides when they reach a terminal.
    out: Vec<u8>,
    err: Vec<u8>,
    /// Addresses of literal text and bytes, one block per distinct literal. A
    /// literal is a view on its own bytes (`Value::Slice`), so the bytes need an
    /// address; one block per literal means a literal in a loop does not leak a
    /// block per iteration (D-01.5).
    text: std::collections::BTreeMap<Vec<u8>, u32>,
    /// Per function, per region: the unboxed integer chain plan (`crate::fast`),
    /// absent when the region is not all `u64` arithmetic. Decision made once,
    /// in `new`, from the LIR itself.
    fast: Vec<Vec<Option<Rc<crate::fast::FastPlan>>>>,
    /// The `u64` function parameters a chain seeds from slots when it starts.
    fast_params: Vec<Vec<u32>>,
    /// Per function, per region: whether a chain there is worth the hand-over
    /// from the interpreter (it loops, or it is long). One array lookup decides
    /// it at region entry, before any plan is looked at.
    fast_enter: Vec<Vec<bool>>,
    /// Per region, the regions one compiled body holds when it is entered.
    fast_cycles: Vec<Vec<Vec<u32>>>,
    /// Compiled regions (`lattice-jit`), by function and region. `None` is "not
    /// tried yet", `Some(None)` is "the generator refused this region", and
    /// `Some(Some(_))` is machine code. Machine code is on by default in
    /// smart tier-up mode (`Machine::new`, `docs/perf/JIT.md` J4): a region is
    /// compiled only after banking `tier_threshold` interpreted steps.
    /// `LAT_JIT=1` compiles at first entry; `LAT_JIT=0` — or `disable_jit` —
    /// makes the machine
    /// the interpreter of `docs/perf/JIT.md` §7, which is the oracle.
    jit: Vec<Vec<Option<Option<Rc<lattice_jit::Program>>>>>,
    /// The register file and counters generated code works on, kept across calls
    /// so a compiled region costs no allocation.
    jit_state: Box<lattice_jit::JitState>,
    /// The frame pool a [`lattice_jit::Op::FnCall`] takes its frames from
    /// (`docs/perf/JIT.md` §6, J5).
    ///
    /// One `JitState` per call depth, allocated once and never moved: the emitted
    /// code computes a frame's address from the pool's base, so a `Vec` that
    /// reallocated during a run would hand the callee a dangling frame. The size
    /// is the interpreter's own `MAX_DEPTH`, and the depth check — which the
    /// emitted code performs before it takes a frame — is what keeps every take
    /// inside it.
    jit_frames: Vec<lattice_jit::JitState>,
    /// `Op::FnCall` calls through this table: one entry per compiled function,
    /// filled as bodies are compiled. Fixed capacity, for the same reason the pool
    /// has one: the emitted code holds its address.
    jit_entries: Vec<usize>,
    /// The compiled body of a function, by function index: `None` is "not tried
    /// yet", `Some(None)` is "refused, do not try again" (`docs/perf/JIT.md` §7, D-70).
    jit_fn: Vec<Option<Option<Rc<lattice_jit::Program>>>>,
    /// Interpreted steps banked per region chain while a smart tier-up
    /// decision is pending (see `tier_threshold`). Parallel to `jit`.
    jit_region_work: Vec<Vec<u64>>,
    /// Interpreted instructions banked per function body, same decision.
    jit_fn_work: Vec<u64>,
    /// Static instruction total per function (the bank unit above), 0 = not
    /// computed yet.
    jit_fn_size: Vec<u64>,
    /// The byte offset of the next free frame, for a function enterd from Rust.
    ///
    /// The same counter the emitted code bumps (`JitState::frame_cur`): a callback
    /// syncs it in before the interpreter runs, so a frame taken on this side and
    /// a frame taken on that side cannot be the same one.
    jit_frame_next: usize,
    /// Functions whose body is being compiled right now: a recursive call binds
    /// its own entry row instead of compiling itself again.
    jit_busy: Vec<bool>,
    /// The trap a compiled region's callee raised, waiting to be returned to the
    /// interpreter that called it.
    jit_pending: Option<Trap>,
    /// Whether machine code is on for this machine (`LAT_JIT=0` turns it off).
    jit_on: bool,
    /// Default when `LAT_JIT` is unset: compile a region/function only once
    /// the interpreted steps banked for it clear `tier_threshold` - the
    /// breakeven point of compiling versus interpreting, in the language's
    /// own step currency (`docs/perf/JIT.md` §6, J4).
    jit_smart: bool,
    /// `LAT_JIT_STATS`: regions run, edges taken, steps executed in machine
    /// code, and how many plans were refused. Counted only when the variable is
    /// set; `LAT_STATS` deliberately does not see the second executor.
    jit_stats: Option<JitStats>,
}

impl crate::derive::DerivedHost for Machine<'_> {
    fn arena(&self) -> &Arena {
        &self.arena
    }

    fn arena_mut(&mut self) -> &mut Arena {
        &mut self.arena
    }

    fn vector_elements(&mut self, object: u32) -> &mut Vec<Value> {
        self.vectors.entry(object).or_default()
    }

    fn drop_vector(&mut self, object: u32) {
        self.vectors.remove(&object);
    }

    fn call_default(&mut self, type_name: &str) -> Result<Value, Trap> {
        let short = format!("{type_name}::default");
        let index = self
            .index_of(&short)
            .ok_or_else(|| Trap::NoSuchFunction(short.clone()))?;
        let outcome = self.call(index, &[])?;
        if outcome.pending.is_some() {
            return Err(Trap::Unsupported(format!(
                "default for `{type_name}` suspended"
            )));
        }
        Ok(match outcome.rets.len() {
            0 => Value::Unit,
            1 => outcome.rets.into_iter().next().unwrap_or(Value::Unit),
            _ => Value::Agg(outcome.rets),
        })
    }
}

const MAX_DEPTH: usize = 256;

/// Whether a type fits a 64-bit lane, i.e. whether a compiled body can take it
/// as a parameter or give it back (`crate::fast::lane_of` is the same table the
/// planner uses, so the two cannot disagree about what a lane is).
fn lane_ty(ty: &lattice_lir::lir::LirTy) -> bool {
    crate::fast::lane_of(ty).is_some()
}

fn record_par_schedule(trace: &Option<Arc<Recorder>>, lanes: u32) {
    if let Some(trace) = trace {
        let payload = lattice_ast::hash::hash_str(&format!("par:{lanes}")).to_string();
        trace.record(TraceRecord::new(0, RecordKind::Schedule, payload));
    }
}

impl<'p> Machine<'p> {
    pub fn new(program: &'p LirProgram) -> Machine<'p> {
        // The region tables outlive the machine: they are slices of the program
        // itself, materialised once so `LirFn::region`'s linear scan is gone.
        let mut by_name = BTreeMap::new();
        for (index, f) in program.functions.iter().enumerate() {
            by_name.entry(f.name.as_str()).or_insert(index);
        }
        // Call plans are built with the name table in hand, one per call site.
        let mut plans: Vec<CallPlan> = Vec::new();
        let tables: Vec<Vec<Option<RegionSlot<'p>>>> = program
            .functions
            .iter()
            .map(|f| {
                // The move plan is computed once per function, next to the
                // regions whose exits it describes.
                let moves = edge_moves(f);
                let top = f.regions.iter().map(|r| r.id).max().unwrap_or(0) as usize;
                let mut regions = vec![None; top + 1];
                for region in &f.regions {
                    let exit = moves.get(region.id as usize).copied().unwrap_or_default();
                    let base = plans.len() as u32;
                    for ins in &region.instrs {
                        if let LirInstr::Call { target, .. } = ins {
                            plans.push(call_plan(target, &by_name));
                        }
                    }
                    regions[region.id as usize] = Some(RegionSlot {
                        region,
                        moves: exit,
                        plans: base,
                    });
                }
                regions
            })
            .collect();
        // Certified slicing (D-104 phase 2): `LAT_SLICE=F` bounds poll
        // segments to F steps between loop back-edges. Unset: no slicing.
        let slice_budget: Option<u64> =
            std::env::var("LAT_SLICE").ok().and_then(|v| v.parse().ok());
        let jit_env = std::env::var_os("LAT_JIT");
        let jit_on = jit_env.as_ref().is_none_or(|v| v != "0");
        let jit_eager = jit_env.as_ref().is_some_and(|v| v == "1");
        let jit_smart = jit_on && !jit_eager;
        let mut machine = Machine {
            program,
            arena: Arena::new(crate::arena_bytes()),
            budget: crate::step_budget(),
            steps: 0,
            depth: 0,
            runtime: Box::new(NoRuntime),
            caps: Vec::new(),
            trace: None,
            stats: None,
            trace_vm: lattice_ast::debug::switches().trace_vm,
            derive_values: lattice_ast::debug::switches().derive_values,
            tables: Vec::new(),
            exec: Vec::new(),
            by_name: BTreeMap::new(),
            plans: Vec::new(),
            cursor: 0,
            pending_args: Vec::new(),
            pending_sleep_ns: None,
            virtual_now_ns: 0,
            chans: Rc::new(RefCell::new(Vec::new())),
            nets: Rc::new(RefCell::new(FakeReactor::new())),
            pending_net: None,
            pending_chan: None,
            slice_budget,
            seg_start_steps: 0,
            pending_slice: false,
            slices_taken: 0,
            nurseries: Vec::new(),
            pending_join: None,
            frames: Vec::new(),
            slots: Vec::new(),
            widths: Vec::new(),
            vectors: std::collections::BTreeMap::new(),
            out: Vec::new(),
            err: Vec::new(),
            text: std::collections::BTreeMap::new(),
            fast: Vec::new(),
            fast_params: Vec::new(),
            fast_enter: Vec::new(),
            fast_cycles: Vec::new(),
            jit: Vec::new(),
            jit_state: Box::new(lattice_jit::JitState::default()),
            jit_frames: Vec::new(),
            jit_entries: Vec::new(),
            jit_fn: Vec::new(),
            jit_frame_next: 0,
            jit_busy: Vec::new(),
            jit_pending: None,

            jit_on,
            jit_smart,
            jit_region_work: Vec::new(),
            jit_fn_work: Vec::new(),
            jit_fn_size: Vec::new(),
            jit_stats: std::env::var_os("LAT_JIT_STATS").map(|_| JitStats::default()),
        };
        machine.tables = tables;
        machine.widths = program.functions.iter().map(frame_width).collect();
        // The chain plans are built from the same functions the machine will
        // run, so `fast[i]` and `exec[i]` are the same function by construction.
        for (f, width) in program.functions.iter().zip(machine.widths.clone()) {
            let crate::fast::Planned {
                plans,
                params,
                enter,
                cycles,
            } = crate::fast::plan_function(f, width);
            let plans_len = plans.len();
            machine.fast.push(plans);
            machine.fast_params.push(params);
            machine.fast_enter.push(enter);
            machine.fast_cycles.push(cycles);
            machine.jit.push((0..plans_len).map(|_| None).collect());
            machine.jit_region_work.push(vec![0; plans_len]);
        }
        machine.exec = program.functions.iter().collect();
        machine.by_name = by_name;
        machine.plans = plans;
        machine
    }

    /// The index of the function `name` names, including the `T::default`
    /// spelling a derived default is called by.
    fn index_of(&self, name: &str) -> Option<usize> {
        if let Some(index) = self.by_name.get(name) {
            return Some(*index);
        }
        // A derived `T::default` is emitted under a module- or `@`-suffixed
        // name; the suffix is what the old scan matched, kept here once.
        self.exec.iter().position(|f| {
            let base = f.name.split('@').next().unwrap_or(&f.name);
            base == name || base.ends_with(&format!("::{name}"))
        })
    }

    /// The frame `exec` is running in. Every instruction runs inside a call, so
    /// a missing frame is a broken interpreter invariant rather than a program
    /// error.
    fn frame(&self) -> Frame {
        *self.frames.last().expect("a frame is pushed by `call`")
    }

    /// The absolute index of slot `v` of the current frame.
    fn at(&self, v: LirValue) -> usize {
        self.frame().base + v as usize
    }

    fn get_slot(&self, v: LirValue) -> Result<&Value, Trap> {
        match self.slots.get(self.at(v)) {
            Some(Some(Value::Poison)) | Some(None) | None => Err(Trap::UnboundValue(v)),
            Some(Some(value)) => Ok(value),
        }
    }

    fn set_slot(&mut self, v: LirValue, value: Value) {
        let at = self.at(v);
        debug_assert!(
            at < self.frame().base + self.frame().width,
            "slot {v} is outside the frame `frame_width` sized"
        );
        if let Some(slot) = self.slots.get_mut(at) {
            *slot = Some(value);
        }
    }

    /// Move the value of slot `v` out, leaving the slot unbound.
    ///
    /// Only a read that is the value's *last* one takes — see `edge_moves`,
    /// which decides that per edge argument. `get_slot` stays a borrow and
    /// `value` a clone; this is the one place a slot is emptied, so a program
    /// that read it afterwards would read an unbound slot, i.e. an
    /// `UnboundValue` trap rather than a wrong answer.
    fn take_slot(&mut self, v: LirValue) -> Result<Value, Trap> {
        let at = self.at(v);
        let slot = self.slots.get_mut(at).ok_or(Trap::UnboundValue(v))?;
        match slot.take() {
            Some(Value::Poison) | None => Err(Trap::UnboundValue(v)),
            Some(value) => Ok(value),
        }
    }

    /// The region `id` of function `index` and the plan for its exit, through
    /// the pre-built table.
    fn region_of(&self, index: usize, id: u32) -> Option<RegionSlot<'p>> {
        self.tables.get(index)?.get(id as usize).copied().flatten()
    }

    /// Bind a region's parameters into the current frame by evaluating the edge's
    /// arguments *into place*.
    ///
    /// The values are read from the same frame they are written to (SSA ids are
    /// distinct), so a transition does not build a temporary `Vec` per edge —
    /// that allocation, once per edge, was most of what a transition cost.
    ///
    /// `moves` says which arguments are the value's last read (`edge_moves`):
    /// those are moved out of their slot, the rest are cloned. For an aggregate
    /// that is the difference between a handover and an allocation per
    /// transition, which is what `structure` and `vec` measure.
    fn bind_region_from(
        &mut self,
        region: &'p lattice_lir::lir::LirRegion,
        args: &[LirValue],
        moves: u64,
    ) -> Result<(), Trap> {
        for (i, (p, _)) in region.params.iter().enumerate() {
            let value = match args.get(i) {
                Some(v) if takes(moves, i) => self.take_slot(*v)?,
                Some(v) => self.value(*v)?,
                None => Value::Unit,
            };
            self.set_slot(*p, value);
        }
        Ok(())
    }

    /// The bytes of a slice value, borrowed from the arena.
    fn slice_bytes(&self, value: &Value) -> Result<Vec<u8>, Trap> {
        match value {
            Value::Slice { ptr, len, .. } => {
                if *len == 0 {
                    return Ok(Vec::new());
                }
                Ok(self.arena.read(*ptr, 0, *len as usize)?.to_vec())
            }
            other => Err(Trap::Unsupported(format!(
                "`{other:?}` is not a view of bytes"
            ))),
        }
    }

    /// Compare two views byte by byte, the way the native runtime's `memcmp`
    /// does, and answer the LIR predicate.
    fn slice_cmp(&self, pred: &str, a: &Value, b: &Value) -> Result<bool, Trap> {
        let x = self.slice_bytes(a)?;
        let y = self.slice_bytes(b)?;
        let order = x.cmp(&y);
        Ok(match pred {
            "Eq" => order.is_eq(),
            "Ne" => order.is_ne(),
            "Lt" => order.is_lt(),
            "Le" => order.is_le(),
            "Gt" => order.is_gt(),
            "Ge" => order.is_ge(),
            other => return Err(Trap::Unsupported(format!("cmp:{other}"))),
        })
    }

    /// Execute one certified bind call (§7.2, D-105). Marshalling is
    /// the VM's (it owns the arena the C pointers must address); the
    /// foreign call itself is `lattice_runtime::ffi::call`. A
    /// `#[replayable]` bind records a canonical hash of its arguments
    /// and results into the `.latr` v3 trace (§12.6): deterministic
    /// binds replay identical, nondeterministic ones (a clock) diverge
    /// — which is the replayable contract, not a bug.
    #[allow(clippy::too_many_arguments)]
    fn ffi_call(
        &mut self,
        symbol: &str,
        lib: &str,
        cap: &Option<String>,
        replayable: bool,
        args: &[LirValue],
        params: &[LirTy],
        modes: &[FfiParamMode],
        rets: &[LirTy],
        outs: &[u32],
        passes: &[u32],
    ) -> Result<Value, Trap> {
        use lattice_runtime::ffi::{ArgVal, RetVal, ScalTy};
        // Capability gate first, mirroring `cap:` calls: a denied bind
        // traps before any marshalling side effects.
        if let Some(cap) = cap {
            if !self.caps.iter().any(|c| c == cap) {
                return Err(Trap::CapDenied(cap.clone()));
            }
        }
        let record = replayable && self.trace.is_some();
        let mut canon = String::new();
        if record {
            canon.push_str(&format!("bind:{lib}:{symbol}:"));
        }
        let mut vals = Vec::with_capacity(args.len());
        for a in args {
            vals.push(self.value(*a)?);
        }
        let pointee_of = |i: usize| -> Result<LirTy, Trap> {
            match &params[i] {
                LirTy::Ptr { to, .. } => Ok((**to).clone()),
                other => Err(Trap::Unsupported(format!(
                    "ffi {symbol}: parameter {i} ({other:?}) is not a pointer"
                ))),
            }
        };
        // Out buffers first: fresh zeroed cells the callee fills.
        let mut out_cells: Vec<(u32, u32)> = Vec::new();
        for &oi in outs {
            let pointee = pointee_of(oi as usize)?;
            let size = pointee.size().ok_or_else(|| {
                Trap::Unsupported(format!(
                    "ffi {symbol}: out parameter {oi} type {pointee:?} has no size"
                ))
            })? as usize;
            let addr = self.arena.alloc(size.max(1))?;
            out_cells.push((oi, addr));
        }
        let mut arg_of_param: Vec<Option<usize>> = Vec::with_capacity(params.len());
        {
            let mut next = 0usize;
            for i in 0..params.len() {
                if outs.contains(&(i as u32)) {
                    arg_of_param.push(None);
                } else {
                    arg_of_param.push(Some(next));
                    next += 1;
                }
            }
        }
        if arg_of_param.iter().flatten().count() != vals.len() {
            return Err(Trap::Unsupported(format!(
                "ffi {symbol}: argument count mismatch"
            )));
        }
        // Marshal. Arena addresses are collected now; host pointers are
        // computed after the last allocation, when the arena's storage
        // cannot move under us.
        let mut c_args: Vec<(ScalTy, ArgVal)> = Vec::with_capacity(params.len());
        let mut addrs: Vec<Option<u32>> = vec![None; params.len()];
        for i in 0..params.len() {
            let ty = &params[i];
            if outs.contains(&(i as u32)) {
                let addr = out_cells
                    .iter()
                    .find(|(oi, _)| *oi == i as u32)
                    .expect("out cell")
                    .1;
                addrs[i] = Some(addr);
                c_args.push((ScalTy::Ptr, ArgVal::Int(0)));
                continue;
            }
            let ai = arg_of_param[i].expect("caller argument");
            let v = vals[ai].clone();
            let mode = modes.get(i).copied().unwrap_or(FfiParamMode::Value);
            match mode {
                FfiParamMode::Value => {
                    let val = ffi_arg_val(&v, ty, symbol)?;
                    if record {
                        canon.push_str(&match val {
                            ArgVal::Int(b) => format!("i{b:x};"),
                            ArgVal::Float(f) => format!("f{:x};", f.to_bits()),
                        });
                    }
                    c_args.push((ffi_scal_ty(ty, symbol)?, val));
                }
                FfiParamMode::RefCell => {
                    let pointee = pointee_of(i)?;
                    let bytes = write_scalar_opt(&v, &pointee)?.ok_or_else(|| {
                        Trap::Unsupported(format!(
                            "ffi {symbol}: parameter {i} value {v:?} is not a scalar cell"
                        ))
                    })?;
                    let addr = self.arena.alloc(bytes.len().max(1))?;
                    self.arena.write(addr, 0, &bytes)?;
                    addrs[i] = Some(addr);
                    if record {
                        canon.push_str(&format!("c{};", hex_bytes(&bytes)));
                    }
                    c_args.push((ScalTy::Ptr, ArgVal::Int(0)));
                }
                FfiParamMode::PtrDirect => {
                    let addr = self.ffi_ptr_addr(&v, ty, symbol)?;
                    addrs[i] = Some(addr);
                    if record {
                        let size =
                            pointee_of(i).ok().and_then(|pt| pt.size()).unwrap_or(8) as usize;
                        let bytes = self
                            .arena
                            .read(addr, 0, size)
                            .map(|b| b.to_vec())
                            .unwrap_or_default();
                        canon.push_str(&format!("p{};", hex_bytes(&bytes)));
                    }
                    c_args.push((ScalTy::Ptr, ArgVal::Int(0)));
                }
                FfiParamMode::HandleDeref => {
                    let h = match &v {
                        Value::Ptr(a) => {
                            let b = self.arena.read(*a, 0, 8)?;
                            u64::from_le_bytes(
                                b.try_into()
                                    .map_err(|_| Trap::Unsupported("ffi handle cell".into()))?,
                            )
                        }
                        Value::Int(n) => *n as u64,
                        _ => {
                            return Err(Trap::Unsupported(format!(
                                "ffi {symbol}: handle borrow is {v:?}"
                            )))
                        }
                    };
                    if record {
                        canon.push_str(&format!("h{h:x};"));
                    }
                    c_args.push((ScalTy::U64, ArgVal::Int(h)));
                }
            }
        }
        for (i, addr) in addrs.iter().enumerate() {
            if let Some(addr) = addr {
                c_args[i] = (ScalTy::Ptr, ArgVal::Int(self.arena_host_ptr(*addr)));
            }
        }
        let ret_ty = rets.first().cloned().unwrap_or(LirTy::Unit);
        let ret_shape = ffi_scal_ty(&ret_ty, symbol)?;
        let ret_val = lattice_runtime::ffi::call(lib, symbol, ret_shape, &c_args)
            .map_err(|e| Trap::Unsupported(format!("ffi {symbol}: {e}")))?;
        if record {
            canon.push_str("->");
            canon.push_str(&match ret_val {
                RetVal::Void => "void".to_string(),
                RetVal::Int(b) => format!("i{b:x}"),
                RetVal::Float(f) => format!("f{:x}", f.to_bits()),
            });
        }
        let mut slots: Vec<Value> = Vec::with_capacity(rets.len());
        slots.push(match (&ret_ty, &ret_val) {
            (LirTy::Unit, _) => Value::Unit,
            (LirTy::Bool, RetVal::Int(b)) => Value::Bool(*b != 0),
            (LirTy::Int { bits, signed }, RetVal::Int(b)) => {
                let masked = if *bits >= 64 {
                    *b
                } else {
                    b & ((1u64 << bits) - 1)
                };
                let v = if *signed && *bits > 0 && *bits < 64 && (masked >> (bits - 1)) & 1 == 1 {
                    masked as i128 - (1i128 << bits)
                } else {
                    masked as i128
                };
                Value::Int(v)
            }
            (LirTy::Float { kind: FloatTy::F32 }, RetVal::Float(f)) => {
                Value::Float((*f as f32).to_bits() as u64)
            }
            (LirTy::Float { kind: FloatTy::F64 }, RetVal::Float(f)) => Value::Float(f.to_bits()),
            _ => {
                return Err(Trap::Unsupported(format!(
                    "ffi {symbol}: cannot decode return as {ret_ty:?}"
                )))
            }
        });
        for &oi in outs {
            let pointee = pointee_of(oi as usize)?;
            let addr = out_cells
                .iter()
                .find(|(p, _)| *p == oi)
                .expect("out cell")
                .1;
            if record {
                let size = pointee.size().unwrap_or(0) as usize;
                let bytes = self
                    .arena
                    .read(addr, 0, size)
                    .map(|b| b.to_vec())
                    .unwrap_or_default();
                canon.push_str(&format!("o{};", hex_bytes(&bytes)));
            }
            let v = match &pointee {
                LirTy::Struct { .. } => Value::Ptr(addr),
                LirTy::Ptr { .. } => {
                    return Err(Trap::Unsupported(format!(
                        "ffi {symbol}: pointer out slot not dispatched"
                    )))
                }
                _ => {
                    let size = pointee.size().ok_or_else(|| {
                        Trap::Unsupported(format!("ffi {symbol}: out slot {pointee:?} has no size"))
                    })? as usize;
                    let bytes = self.arena.read(addr, 0, size)?.to_vec();
                    read_scalar(&bytes, &pointee)?
                }
            };
            slots.push(v);
        }
        // Pass-through slots: the moved argument, returned untouched.
        for &pi in passes {
            let ai = arg_of_param[pi as usize].ok_or_else(|| {
                Trap::Unsupported(format!(
                    "ffi {symbol}: pass-through parameter {pi} has no argument"
                ))
            })?;
            slots.push(vals[ai].clone());
        }
        if slots.len() != rets.len() {
            return Err(Trap::Unsupported(format!(
                "ffi {symbol}: {} slots for {} returns",
                slots.len(),
                rets.len()
            )));
        }
        if record {
            if let Some(t) = &self.trace {
                let payload = lattice_ast::hash::hash_str(&canon).to_string();
                t.event(RecordKind::Bind, payload);
            }
        }
        Ok(if rets.len() == 1 {
            slots.into_iter().next().expect("one slot")
        } else {
            Value::Agg(slots)
        })
    }

    /// The arena address a pointer-shaped bind argument crosses as:
    /// already-addressed values keep their address; text/byte views are
    /// copied NUL-terminated (C reads a terminator the slice may not
    /// carry); a by-value aggregate is materialised as its image the
    /// way `Construct` does.
    fn ffi_ptr_addr(&mut self, v: &Value, ty: &LirTy, symbol: &str) -> Result<u32, Trap> {
        match v {
            Value::Ptr(a) => Ok(*a),
            Value::Str(_) | Value::Bytes(_) | Value::Slice { .. } => {
                let mut bytes = match v {
                    Value::Str(s) => s.as_bytes().to_vec(),
                    Value::Bytes(b) => b.clone(),
                    _ => self.slice_bytes(v)?,
                };
                bytes.push(0);
                let addr = self.arena.alloc(bytes.len())?;
                self.arena.write(addr, 0, &bytes)?;
                Ok(addr)
            }
            Value::Agg(vals) => {
                let (name, size) = match ty {
                    LirTy::Ptr { to, .. } => match &**to {
                        LirTy::Struct { name, size, .. } => (name.clone(), *size as usize),
                        _ => {
                            return Err(Trap::Unsupported(format!(
                                "ffi {symbol}: aggregate argument has no image shape"
                            )))
                        }
                    },
                    LirTy::Struct { name, size, .. } => (name.clone(), *size as usize),
                    _ => {
                        return Err(Trap::Unsupported(format!(
                            "ffi {symbol}: aggregate argument has no image shape"
                        )))
                    }
                };
                let agg = self.program.aggregates.get(&name).ok_or_else(|| {
                    Trap::Unsupported(format!("ffi {symbol}: no layout for `{name}`"))
                })?;
                let addr = self.arena.alloc(size.max(1))?;
                for ((offset, fty), val) in agg.fields.iter().zip(vals.iter()) {
                    if handle_slot(fty) {
                        let bytes = put_handle(val)?;
                        self.arena.write(addr, *offset as usize, &bytes)?;
                    } else if let Some(bytes) = write_scalar_opt(val, fty)? {
                        self.arena.write(addr, *offset as usize, &bytes)?;
                    }
                }
                Ok(addr)
            }
            _ => Err(Trap::Unsupported(format!(
                "ffi {symbol}: pointer argument is {v:?}"
            ))),
        }
    }

    /// Host address of an arena block. Computed after the last
    /// allocation before a foreign call (the arena storage must not
    /// move between this cast and the call); the VM never dereferences
    /// it — libffi's callee does.
    fn arena_host_ptr(&self, addr: u32) -> u64 {
        self.arena.data.as_ptr() as u64 + u64::from(addr)
    }

    /// A view on a literal's bytes, allocating the block once per distinct
    /// literal. The bytes outlive every use: a literal has no owner to free it.
    fn text_value(&mut self, bytes: &[u8], text: bool) -> Result<Value, Trap> {
        let len = bytes.len() as u64;
        if let Some(addr) = self.text.get(bytes) {
            return Ok(Value::Slice {
                ptr: *addr,
                len,
                text,
            });
        }
        let addr = self.arena.alloc(bytes.len().max(1))?;
        self.arena.write(addr, 0, bytes)?;
        self.text.insert(bytes.to_vec(), addr);
        Ok(Value::Slice {
            ptr: addr,
            len,
            text,
        })
    }

    /// Program output on stdout, in the order it was written (§12.2 `print!`).
    pub fn stdout_bytes(&self) -> &[u8] {
        &self.out
    }

    /// Program output on stderr (§12.2 `eprint!`).
    pub fn stderr_bytes(&self) -> &[u8] {
        &self.err
    }

    /// Take the collected program output and leave the machine empty-handed.
    pub fn take_output(&mut self) -> (Vec<u8>, Vec<u8>) {
        (std::mem::take(&mut self.out), std::mem::take(&mut self.err))
    }

    pub fn with_runtime(mut self, runtime: Box<dyn RuntimeHook>) -> Machine<'p> {
        self.runtime = runtime;
        self
    }

    /// Set the certified-slicing budget F (D-104 phase 2): poll segments
    /// cut at loop back-edges once they exceed F steps. `None` disables
    /// slicing (the phase-2a whole-segment behaviour).
    pub fn with_slice_budget(mut self, budget: Option<u64>) -> Machine<'p> {
        self.slice_budget = budget;
        self
    }

    /// Certified slices taken so far. Tests use it to show the cut
    /// happened; programmes cannot observe a slice.
    pub fn slices_done(&self) -> u64 {
        self.slices_taken
    }

    pub fn with_budget(mut self, budget: u64) -> Machine<'p> {
        self.budget = budget;
        self
    }

    pub fn with_caps(mut self, caps: Vec<String>) -> Machine<'p> {
        self.caps = caps;
        self
    }

    /// Record the observable events of this run (§12.6) into `trace`.
    pub fn with_trace(mut self, trace: Arc<Recorder>) -> Machine<'p> {
        self.trace = Some(trace);
        self
    }

    /// Count instructions, region entries and calls (`LAT_STATS`); `timed` also
    /// puts a clock around every `exec`, which is why it is a separate mode.
    pub fn with_stats(mut self, timed: bool) -> Machine<'p> {
        self.stats = Some(Stats {
            timed,
            ..Stats::default()
        });
        self
    }

    /// The counters, when `with_stats` asked for them.
    pub fn stats(&self) -> Option<&Stats> {
        self.stats.as_ref()
    }

    /// Finish the second executor's measurement: fold in what the code cache did,
    /// which is per thread and therefore not the machine's to count.
    pub fn finish_jit_stats(&mut self) {
        if self.jit_stats.is_none() {
            return;
        }
        let cache = lattice_jit::cache_stats();
        if let Some(stats) = &mut self.jit_stats {
            stats.compiled += cache.compiled;
            stats.reused += cache.reused;
            stats.bytes = cache.bytes;
            stats.uncached += cache.uncached;
        }
    }

    /// How many instructions this machine has executed.
    ///
    /// The equivalence claim counts on this number: a compiled region must charge
    /// exactly one step per instruction it stands in for, so the same program run
    /// by the interpreter and by machine code must report the same count
    /// (`tests/op_semantics.rs`, `docs/perf/JIT.md` §7.3). `LAT_STATS` prints it; this is
    /// the same counter, for the gate.
    pub fn steps(&self) -> u64 {
        self.steps
    }

    /// The second executor's counters, when `LAT_JIT_STATS` asked for them.
    pub fn jit_stats(&self) -> Option<&JitStats> {
        self.jit_stats.as_ref()
    }

    /// Whether machine code is on for this machine (`LAT_JIT`, or `enable_jit`).
    pub fn jit_on(&self) -> bool {
        self.jit_on
    }

    /// Turn machine code on without an environment variable, and start counting.
    ///
    /// `LAT_JIT` is the switch a run uses, but a test cannot set a process-wide
    /// variable without racing every other test in the binary, and the two
    /// executors of `docs/perf/JIT.md` §7 have to be compared inside one process: the
    /// same program, interpreted and compiled, is the only thing that proves a
    /// body computes what the interpreter computes.
    pub fn enable_jit(&mut self) {
        self.jit_on = true;
        // Explicitly asking for the second executor means compiling now:
        // `--backend jit` claims its steps as evidence (D-70), and a smart
        // deferral that compiled nothing on a short test would read as a
        // comparison that never happened. The smart default is for runs
        // that did not ask (`Machine::new`, `LAT_JIT` unset).
        self.jit_smart = false;
        self.jit_stats = Some(JitStats::default());
    }

    /// Turn machine code on in smart tier-up mode (`tier_threshold`), and
    /// start counting: the mode `Machine::new` selects when `LAT_JIT` is
    /// unset, addressed directly so a test need not race an env var.
    pub fn enable_smart_jit(&mut self) {
        self.jit_on = true;
        self.jit_smart = true;
        self.jit_stats = Some(JitStats::default());
    }

    /// Turn machine code off: this machine is the interpreter, and the
    /// interpreter is the oracle (`docs/perf/JIT.md` §7).
    ///
    /// Machine code is on by default, so "the two executors agree" needs a way
    /// to *name* the interpreter inside one process — a test that compares
    /// machine code against `Machine::new` would compare it against itself.
    pub fn disable_jit(&mut self) {
        self.jit_on = false;
        self.jit_smart = false;
        self.jit_stats = None;
    }

    /// Finish the measurement: stamp the wall clock of the run into the counters.
    pub fn finish_stats(&mut self, elapsed: std::time::Duration) {
        if let Some(stats) = &mut self.stats {
            stats.elapsed = elapsed;
        }
    }

    /// Run `entry` with the given arguments.
    pub fn run(&mut self, entry: &str, args: Vec<Value>) -> Result<RunOutcome, Diagnostic> {
        // Copying the program reference out of `self` keeps the borrow of `*program`
        // (lifetime `'p`) separate from the `&mut self` the interpreter needs.
        // A previous run that trapped may have left frames on the stack; the
        // machine is reusable, so start from a clean one.
        self.frames.clear();
        self.slots.clear();
        self.depth = 0;
        let index = self
            .index_of(entry)
            .ok_or_else(|| Trap::NoSuchFunction(entry.to_string()).diagnostic())?;
        let f = self.exec[index];
        if args.len() != f.params.len() {
            return Err(Trap::Unsupported(format!(
                "function `{entry}` expects {} argument(s), got {}",
                f.params.len(),
                args.len()
            ))
            .diagnostic());
        }
        self.call(index, &args).map_err(|t| t.diagnostic())
    }

    /// A call takes its arguments by slice: the caller already has them in
    /// hand (on the stack for the arities that exist in practice), and an
    /// allocating `Vec` per call was the last thing a call did that a native
    /// call does not do at all.
    fn call(&mut self, index: usize, args: &[Value]) -> Result<RunOutcome, Trap> {
        // The caller's region goes on from its own plan position when this call
        // returns; the callee's region entries set the cursor for themselves.
        let resume = self.cursor;
        if self.depth >= MAX_DEPTH {
            return Err(Trap::CallDepth);
        }
        let f = self.exec[index];
        if args.len() != f.params.len() {
            return Err(Trap::Unsupported(format!(
                "function `{}` expects {} argument(s), got {}",
                f.name,
                f.params.len(),
                args.len()
            )));
        }
        self.depth += 1;
        // The frame is a range of the slot array, sized from the function's own
        // value ids before any instruction runs: every slot starts unbound and
        // no store has to grow it afterwards.
        let base = self.slots.len();
        let width = self.widths[index];
        self.slots.resize(base + width, None);
        self.frames.push(Frame { base, width });
        for ((v, _ty), val) in f.params.iter().zip(args) {
            self.set_slot(*v, val.clone());
        }
        if let Some(stats) = &mut self.stats {
            stats.calls += 1;
        }
        // The loop itself is generic over whether the instrumentation exists, so
        // the plain interpreter has no `LAT_STATS` code in it at all: branching
        // over `self.stats` on every instruction and every region entry measured
        // 4 % on `arith` and 8 % on the call-heavy benchmarks
        // (`docs/perf/BENCH.md` §2.6). Two instantiations of one source, which is the
        // same trade the docs already make for the timed mode: the instrumented
        // interpreter is a different program.
        // Three instantiations, not four: the instrumented one never runs a chain
        // (`LAT_STATS` must count exactly what the interpreter counts), and a
        // function with no enterable region gets a loop with the chain code
        // compiled out entirely — that is what keeps a program whose regions are
        // not chains from paying for the feature at all (`fib` and `structure`:
        // 4–5% before this split, `docs/perf/BENCH.md` §2.19).
        let chains = self
            .fast_enter
            .get(index)
            .is_some_and(|enter| enter.iter().any(|worth| *worth))
            && !self.trace_vm;
        let outcome = if f.is_poll {
            self.run_stranded(index)
        } else {
            match (self.stats.is_some(), chains) {
                (true, _) => self.run_body::<true, false>(index, None),
                (false, true) => self.run_body::<false, true>(index, None),
                (false, false) => self.run_body::<false, false>(index, None),
            }
        };
        let outcome = match outcome {
            Ok(outcome) => outcome,
            Err(trap) => {
                // The frame leaves the stack either way; a trap must not leave
                // the stack one frame deep.
                if let Some(frame) = self.frames.pop() {
                    self.slots.truncate(frame.base);
                }
                // saturating: a strand parked by `park_strand` has its
                // depth already rewound to the strand's base, so an
                // error raised while parked (e.g. the fake reactor's
                // idle advance, REACTOR.md §7) must not underflow.
                self.depth = self.depth.saturating_sub(1);
                self.cursor = resume;
                return Err(trap);
            }
        };
        // Truncating drops the frame's slots, which is where an `own` that
        // outlived the frame is released — the same moment the frame's own
        // `Vec` used to be cleared.
        if let Some(frame) = self.frames.pop() {
            self.slots.truncate(frame.base);
        }
        self.depth -= 1;
        self.cursor = resume;
        Ok(outcome)
    }

    /// Nursery primitives (D-104 phase 3), driver-owned like the channel
    /// ones: `nursery.enter`/`nursery.exit` bracket a `task::scope`,
    /// `nursery.spawn:<fn>` (the target rides in the primitive name,
    /// chosen at lowering) records a task strand, and `nursery.join`
    /// answers `Ready(value)` when the task has finished, or registers
    /// `pending_join` and answers `Pending` — the blocking-receive shape
    /// with the task table as the wakeup source. The scheduler owns the
    /// wakeup decision; this is only the table.
    /// Bytes of a value handed to a net primitive (a scripted arrival
    /// or a send payload): string, byte string, or slice view.
    fn net_bytes(&self, v: &Value, primitive: &str) -> Result<Vec<u8>, Trap> {
        match v {
            Value::Str(text) => Ok(text.as_bytes().to_vec()),
            Value::Bytes(bytes) => Ok(bytes.clone()),
            Value::Slice { ptr, len, .. } => {
                let len = usize::try_from(*len).map_err(|_| {
                    Trap::Runtime(format!("{primitive}: slice length out of range"))
                })?;
                Ok(self.arena.read(*ptr, 0, len)?.to_vec())
            }
            _ => Err(Trap::Runtime(format!(
                "{primitive}: expected bytes, got a non-byte value"
            ))),
        }
    }

    fn net_wakeable(&self, pend: NetPend) -> bool {
        let r = self.nets.borrow();
        match pend {
            NetPend::Accept => !r.accept_q.is_empty(),
            NetPend::Recv(c) => {
                r.conns.get(c).is_some_and(|slot| match slot {
                    // A half-closed peer wakes the strand for the same reason a
                    // delivery does: the re-poll answers end-of-stream (D-122).
                    Some(cn) => !cn.ready.is_empty() || cn.eof,
                    // Closed (or never existed): a re-poll answers closed.
                    None => true,
                })
            }
            NetPend::Send(c) => r.conns.get(c).is_some_and(|slot| match slot {
                Some(cn) => cn.send_acc.is_empty(),
                None => true,
            }),
        }
    }

    /// Scheduler-idle work for the fake reactor (REACTOR.md §3/§7):
    /// apply scripted events in order while they can proceed — a free
    /// pool slot and, for arrivals on a live connection, per-connection
    /// burst-budget headroom (`ready.len() < K_BURST`). A stale arrival
    /// always proceeds: it takes a slot and the §2 rule returns it on
    /// the generation drop. Returns whether anything was applied.
    fn reactor_advance(&mut self) -> Result<bool, Trap> {
        let mut progress = false;
        loop {
            let applicable = {
                let r = self.nets.borrow();
                r.configured
                    && match r.script.front() {
                        None => false,
                        Some(NetEvent::Accept)
                        | Some(NetEvent::SendDone { .. })
                        | Some(NetEvent::Eof { .. }) => true,
                        Some(NetEvent::Arrive {
                            conn, generation, ..
                        }) => {
                            r.free_slot().is_some()
                                && match r.live(*conn, *generation) {
                                    Some(cn) => cn.ready.len() < r.k_burst,
                                    None => true,
                                }
                        }
                    }
            };
            if !applicable {
                let burst_blocked = {
                    let r = self.nets.borrow();
                    matches!(
                        r.script.front(),
                        Some(NetEvent::Arrive {
                            conn,
                            generation,
                            ..
                        }) if r.live(*conn, *generation)
                            .is_some_and(|cn| cn.ready.len() >= r.k_burst)
                    )
                };
                if burst_blocked {
                    self.trace_event(RecordKind::Channel, "net:burst-stop");
                }
                break;
            }
            self.apply_net_event()?;
            progress = true;
        }
        Ok(progress)
    }

    fn apply_net_event(&mut self) -> Result<(), Trap> {
        let event = self
            .nets
            .borrow_mut()
            .script
            .pop_front()
            .expect("reactor_advance checked the script is non-empty");
        match event {
            NetEvent::Accept => {
                let (idx, generation) = {
                    let mut r = self.nets.borrow_mut();
                    let idx = match r.conns.iter().position(|c| c.is_none()) {
                        Some(i) => i,
                        None => {
                            r.conns.push(None);
                            r.generations.push(0);
                            r.conns.len() - 1
                        }
                    };
                    r.generations[idx] += 1;
                    let generation = r.generations[idx];
                    r.conns[idx] = Some(FakeConn {
                        generation,
                        acc: Vec::new(),
                        send_acc: Vec::new(),
                        ready: VecDeque::new(),
                        in_flight_send: false,
                        slow: false,
                        eof: false,
                    });
                    r.accept_q.push_back(idx);
                    (idx, generation)
                };
                self.trace_event(
                    RecordKind::Channel,
                    &format!("net:accept:{idx}g{generation}"),
                );
                Ok(())
            }
            NetEvent::Arrive {
                conn,
                generation,
                data,
            } => {
                let slot_bytes = self.nets.borrow().slot_bytes;
                if data.len() > slot_bytes {
                    return Err(Trap::Runtime(format!(
                        "net: scripted arrival of {} bytes exceeds the pool slot ({slot_bytes})",
                        data.len()
                    )));
                }
                // The slot is taken first, whatever the generation: the
                // kernel already spent it on this CQE (§2).
                let slot =
                    self.nets.borrow().free_slot().ok_or_else(|| {
                        Trap::Runtime("net: arrival with no free pool slot".into())
                    })?;
                let ptr = self.arena.alloc(data.len().max(1))?;
                self.arena.write(ptr, 0, &data)?;
                let live = {
                    let mut r = self.nets.borrow_mut();
                    if r.live(conn, generation).is_some() {
                        r.pool[slot] = Some(FakeSlot {
                            ptr,
                            len: data.len(),
                            borrowed: false,
                        });
                        if let Some(cn) = r.live_mut(conn, generation) {
                            cn.ready.push_back(slot);
                        }
                        true
                    } else {
                        false
                    }
                };
                if !live {
                    self.nets
                        .borrow_mut()
                        .stale
                        .push(format!("arrival {conn}g{generation}"));
                }
                if live {
                    self.trace_event(
                        RecordKind::Channel,
                        &format!("net:arrive:{conn}:slot{slot}"),
                    );
                } else {
                    // §2 unconditional bid return: the slot the stale CQE
                    // consumed goes straight back to the ring.
                    self.arena.free(ptr)?;
                    self.trace_event(RecordKind::Channel, &format!("net:stale-drop:{conn}"));
                }
                Ok(())
            }
            NetEvent::SendDone {
                conn,
                generation,
                n,
            } => {
                let drained = {
                    let mut r = self.nets.borrow_mut();
                    match r.live_mut(conn, generation) {
                        Some(cn) => {
                            let take = n.min(cn.send_acc.len());
                            cn.send_acc.drain(..take);
                            cn.in_flight_send = false;
                            Some(take)
                        }
                        None => None,
                    }
                };
                match drained {
                    Some(take) => self
                        .trace_event(RecordKind::Channel, &format!("net:send-done:{conn}:{take}")),
                    None => self
                        .trace_event(RecordKind::Channel, &format!("net:stale-send-done:{conn}")),
                }
                Ok(())
            }
            NetEvent::Eof { conn, generation } => {
                let marked = {
                    let mut r = self.nets.borrow_mut();
                    match r.live_mut(conn, generation) {
                        Some(cn) => {
                            cn.eof = true;
                            true
                        }
                        None => false,
                    }
                };
                if marked {
                    self.trace_event(RecordKind::Channel, &format!("net:eof:{conn}"));
                } else {
                    self.nets
                        .borrow_mut()
                        .stale
                        .push(format!("close {conn}g{generation}"));
                }
                Ok(())
            }
        }
    }

    /// The fake reactor's primitives (REACTOR.md §2/§3/§7, R1):
    /// driver-owned like `chan.*`, handles are `(generation, conn_idx)`
    /// packed into the machine int. Borrowed slots are arena slices;
    /// eviction copies the remainder into the connection's own `acc`
    /// and returns the slot — the trace makes both visible.
    #[allow(clippy::too_many_lines)]
    fn net_call(&mut self, primitive: &str, vals: &[Value]) -> Result<Value, Trap> {
        fn arg(vals: &[Value], i: usize, prim: &str) -> Result<Value, Trap> {
            vals.get(i)
                .cloned()
                .ok_or_else(|| Trap::Runtime(format!("{prim} called with too few arguments")))
        }
        fn uint(vals: &[Value], i: usize, prim: &str) -> Result<usize, Trap> {
            match arg(vals, i, prim)? {
                Value::Int(n) if n >= 0 => Ok(n as usize),
                _ => Err(Trap::Runtime(format!(
                    "{prim}: argument {i} is not a non-negative integer"
                ))),
            }
        }
        fn conn_of(vals: &[Value], i: usize, prim: &str) -> Result<(usize, u64), Trap> {
            match arg(vals, i, prim)? {
                Value::Int(h) => unpack_conn(h)
                    .ok_or_else(|| Trap::Runtime(format!("{prim}: bad connection handle"))),
                _ => Err(Trap::Runtime(format!(
                    "{prim}: connection handle is not a machine int"
                ))),
            }
        }
        fn some(v: Value) -> Value {
            Value::Agg(vec![Value::Sym("Some".to_string()), v])
        }
        fn none() -> Value {
            Value::Agg(vec![Value::Sym("None".to_string())])
        }
        fn pending() -> Value {
            Value::Agg(vec![Value::Sym("Pending".to_string())])
        }
        fn slot_of<'a>(
            nets: &'a FakeReactor,
            slot: usize,
            prim: &str,
        ) -> Result<&'a FakeSlot, Trap> {
            nets.pool
                .get(slot)
                .and_then(|s| s.as_ref())
                .ok_or_else(|| Trap::Runtime(format!("{prim}: no such pool slot {slot}")))
        }
        match primitive {
            "net.setup" => {
                let pool_slots = uint(vals, 0, primitive)?;
                let slot_bytes = uint(vals, 1, primitive)?;
                let cap_acc = uint(vals, 2, primitive)?;
                let cap_acc_out = uint(vals, 3, primitive)?;
                let k_burst = uint(vals, 4, primitive)?;
                {
                    let mut r = self.nets.borrow_mut();
                    *r = FakeReactor::new();
                    r.pool = (0..pool_slots).map(|_| None).collect();
                    r.slot_bytes = slot_bytes;
                    r.cap_acc = cap_acc;
                    r.cap_acc_out = cap_acc_out;
                    r.k_burst = k_burst;
                    r.configured = true;
                }
                self.trace_event(
                    RecordKind::Channel,
                    &format!("net:setup:{pool_slots}x{slot_bytes}"),
                );
                Ok(Value::Unit)
            }
            "net.script_accept" => {
                let mut r = self.nets.borrow_mut();
                if !r.configured {
                    return Err(Trap::Runtime(
                        "net: scripted before net.setup (fake reactor, REACTOR.md §7)".into(),
                    ));
                }
                r.script.push_back(NetEvent::Accept);
                Ok(Value::Unit)
            }
            "net.script_arrive" => {
                let conn = uint(vals, 0, primitive)?;
                let generation = uint(vals, 1, primitive)? as u64;
                let data = self.net_bytes(&arg(vals, 2, primitive)?, primitive)?;
                let mut r = self.nets.borrow_mut();
                if !r.configured {
                    return Err(Trap::Runtime(
                        "net: scripted before net.setup (fake reactor, REACTOR.md §7)".into(),
                    ));
                }
                r.script.push_back(NetEvent::Arrive {
                    conn,
                    generation,
                    data,
                });
                Ok(Value::Unit)
            }
            "net.script_send_done" => {
                let conn = uint(vals, 0, primitive)?;
                let generation = uint(vals, 1, primitive)? as u64;
                let n = uint(vals, 2, primitive)?;
                self.nets.borrow_mut().script.push_back(NetEvent::SendDone {
                    conn,
                    generation,
                    n,
                });
                Ok(Value::Unit)
            }
            "net.script_close" => {
                let conn = uint(vals, 0, primitive)?;
                let generation = uint(vals, 1, primitive)? as u64;
                self.nets
                    .borrow_mut()
                    .script
                    .push_back(NetEvent::Eof { conn, generation });
                Ok(Value::Unit)
            }
            "net.set_slow" => {
                let (idx, generation) = conn_of(vals, 0, primitive)?;
                let on = match arg(vals, 1, primitive)? {
                    Value::Int(n) => n != 0,
                    Value::Bool(b) => b,
                    _ => {
                        return Err(Trap::Runtime("net.set_slow: expected a bool".into()));
                    }
                };
                if let Some(cn) = self.nets.borrow_mut().live_mut(idx, generation) {
                    cn.slow = on;
                }
                Ok(Value::Unit)
            }
            "net.listen" => Ok(Value::Int(0)),
            "net.accept" | "net.try_accept" => {
                let blocking = primitive == "net.accept";
                let next = self.nets.borrow_mut().accept_q.pop_front();
                match next {
                    Some(idx) => {
                        let generation = self.nets.borrow().conns[idx]
                            .as_ref()
                            .expect("accept queue names a live connection")
                            .generation;
                        self.trace_event(
                            RecordKind::Channel,
                            &format!("net:accepted:{idx}g{generation}"),
                        );
                        Ok(some(Value::Int(pack_conn(idx, generation))))
                    }
                    None => {
                        if blocking {
                            self.pending_net = Some(NetPend::Accept);
                            Ok(pending())
                        } else {
                            Ok(none())
                        }
                    }
                }
            }
            "net.recv" | "net.try_recv" => {
                let blocking = primitive == "net.recv";
                let (idx, generation) = conn_of(vals, 0, primitive)?;
                let slot = {
                    let mut r = self.nets.borrow_mut();
                    match r.live_mut(idx, generation) {
                        Some(cn) => cn.ready.pop_front(),
                        None => None,
                    }
                };
                match slot {
                    Some(slot) => {
                        let mut r = self.nets.borrow_mut();
                        if let Some(s) = r.pool.get_mut(slot).and_then(|x| x.as_mut()) {
                            s.borrowed = true;
                        }
                        self.trace_event(
                            RecordKind::Channel,
                            &format!("net:recv:{idx}:slot{slot}"),
                        );
                        Ok(some(Value::Int(slot as i128)))
                    }
                    None => {
                        let (live, eof) = {
                            let r = self.nets.borrow();
                            match r.live(idx, generation) {
                                Some(cn) => (true, cn.eof),
                                None => (false, false),
                            }
                        };
                        // A peer half-close is data: the frame answers
                        // end-of-stream instead of parking for a request no
                        // socket will ever send (D-122).
                        if blocking && live && !eof {
                            self.pending_net = Some(NetPend::Recv(idx));
                            Ok(pending())
                        } else {
                            // Closed or stale handle: the §2 drop, answered
                            // as closed instead of parking forever.
                            Ok(none())
                        }
                    }
                }
            }
            "net.slot_len" => {
                let slot = uint(vals, 0, primitive)?;
                let len = {
                    let r = self.nets.borrow();
                    slot_of(&r, slot, primitive)?.len
                };
                Ok(Value::Int(len as i128))
            }
            "net.slot_at" => {
                let slot = uint(vals, 0, primitive)?;
                let off = uint(vals, 1, primitive)?;
                let len = uint(vals, 2, primitive)?;
                let (ptr_at, total) = {
                    let r = self.nets.borrow();
                    let s = slot_of(&r, slot, primitive)?;
                    if !s.borrowed {
                        return Err(Trap::Runtime(format!(
                            "net.slot_at: pool slot {slot} is not borrowed (REACTOR.md §3)"
                        )));
                    }
                    (s.ptr, s.len)
                };
                if off.checked_add(len).is_none_or(|end| end > total) {
                    return Err(Trap::Runtime(format!(
                        "net.slot_at: [{off}, {}) outside slot of {total} bytes",
                        off + len
                    )));
                }
                Ok(Value::Slice {
                    ptr: ptr_at + off as u32,
                    len: len as u64,
                    text: false,
                })
            }
            "net.evict" => {
                let (idx, generation) = conn_of(vals, 0, primitive)?;
                let slot = uint(vals, 1, primitive)?;
                let from = uint(vals, 2, primitive)?;
                let to = uint(vals, 3, primitive)?;
                if to < from {
                    return Err(Trap::Runtime("net.evict: from > to".into()));
                }
                let (ptr, bytes) = {
                    let r = self.nets.borrow();
                    let s = slot_of(&r, slot, primitive)?;
                    if !s.borrowed {
                        return Err(Trap::Runtime(format!(
                            "net.evict: pool slot {slot} is not borrowed"
                        )));
                    }
                    if to > s.len {
                        return Err(Trap::Runtime(format!(
                            "net.evict: [{from}, {to}) outside slot of {} bytes",
                            s.len
                        )));
                    }
                    (s.ptr, self.arena.read(s.ptr, from, to - from)?.to_vec())
                };
                {
                    let mut r = self.nets.borrow_mut();
                    let cap_acc = r.cap_acc;
                    let cn = r.live_mut(idx, generation).ok_or_else(|| {
                        Trap::Runtime("net.evict: stale connection handle".into())
                    })?;
                    if cn.acc.len() + bytes.len() > cap_acc {
                        return Err(Trap::Runtime(
                            "net.evict: acc overflow — the library checks acc_free                              and answers 431/413 first (REACTOR.md §3)"
                                .into(),
                        ));
                    }
                    cn.acc.extend_from_slice(&bytes);
                    r.pool[slot] = None;
                }
                self.arena.free(ptr)?;
                self.trace_event(
                    RecordKind::Channel,
                    &format!("net:evict:{idx}:slot{slot}:{}", bytes.len()),
                );
                Ok(Value::Int(bytes.len() as i128))
            }
            "net.release" => {
                let slot = uint(vals, 0, primitive)?;
                let ptr = {
                    let mut r = self.nets.borrow_mut();
                    let s = r
                        .pool
                        .get_mut(slot)
                        .and_then(|x| x.as_mut())
                        .ok_or_else(|| {
                            Trap::Runtime(format!("net.release: no such pool slot {slot}"))
                        })?;
                    if !s.borrowed {
                        return Err(Trap::Runtime(format!(
                            "net.release: pool slot {slot} is not borrowed (double release?)"
                        )));
                    }
                    let ptr = s.ptr;
                    r.pool[slot] = None;
                    ptr
                };
                self.arena.free(ptr)?;
                self.trace_event(RecordKind::Channel, &format!("net:release:slot{slot}"));
                Ok(Value::Unit)
            }
            "net.acc_len" | "net.acc_free" | "net.send_acc_len" => {
                let (idx, generation) = conn_of(vals, 0, primitive)?;
                let r = self.nets.borrow();
                let cn = r.live(idx, generation).ok_or_else(|| {
                    Trap::Runtime(format!("{primitive}: stale connection handle"))
                })?;
                let v = match primitive {
                    "net.acc_len" => cn.acc.len(),
                    "net.acc_free" => r.cap_acc - cn.acc.len(),
                    _ => cn.send_acc.len(),
                };
                Ok(Value::Int(v as i128))
            }
            "net.acc_at" => {
                let (idx, generation) = conn_of(vals, 0, primitive)?;
                let off = uint(vals, 1, primitive)?;
                let len = uint(vals, 2, primitive)?;
                let bytes = {
                    let r = self.nets.borrow();
                    let cn = r.live(idx, generation).ok_or_else(|| {
                        Trap::Runtime("net.acc_at: stale connection handle".into())
                    })?;
                    let end = off
                        .checked_add(len)
                        .ok_or_else(|| Trap::Runtime("net.acc_at: range overflow".into()))?;
                    if end > cn.acc.len() {
                        return Err(Trap::Runtime(format!(
                            "net.acc_at: [{off}, {end}) outside acc of {} bytes",
                            cn.acc.len()
                        )));
                    }
                    cn.acc[off..end].to_vec()
                };
                // The acc lives outside the arena in the fake; a view
                // materialises its bytes once (the slow path — the
                // zero-copy fast path is the pool slot, §3).
                let ptr = self.arena.alloc(bytes.len().max(1))?;
                self.arena.write(ptr, 0, &bytes)?;
                Ok(Value::Slice {
                    ptr,
                    len: bytes.len() as u64,
                    text: false,
                })
            }
            "net.acc_drop" => {
                let (idx, generation) = conn_of(vals, 0, primitive)?;
                let n = uint(vals, 1, primitive)?;
                let mut r = self.nets.borrow_mut();
                let cn = r
                    .live_mut(idx, generation)
                    .ok_or_else(|| Trap::Runtime("net.acc_drop: stale connection handle".into()))?;
                if n > cn.acc.len() {
                    return Err(Trap::Runtime(format!(
                        "net.acc_drop: dropping {n} of {} acc bytes",
                        cn.acc.len()
                    )));
                }
                cn.acc.drain(..n);
                Ok(Value::Unit)
            }
            "net.send" | "net.try_send" => {
                let blocking = primitive == "net.send";
                let (idx, generation) = conn_of(vals, 0, primitive)?;
                let data = self.net_bytes(&arg(vals, 1, primitive)?, primitive)?;
                enum Act {
                    Pend,
                    Direct(usize),
                    CopyOut(usize),
                    NoSlot,
                }
                let act = {
                    let (send_acc_empty, slow, in_flight, has_slot, cap_out) = {
                        let r = self.nets.borrow();
                        let Some(cn) = r.live(idx, generation) else {
                            return Ok(none());
                        };
                        (
                            cn.send_acc.is_empty(),
                            cn.slow,
                            cn.in_flight_send,
                            r.free_slot().is_some(),
                            r.cap_acc_out,
                        )
                    };
                    if blocking && !send_acc_empty {
                        Act::Pend
                    } else if !slow && !in_flight && has_slot {
                        if let Some(cn) = self.nets.borrow_mut().live_mut(idx, generation) {
                            cn.in_flight_send = true;
                        }
                        Act::Direct(data.len())
                    } else if blocking {
                        // send_acc is empty here (checked above).
                        if data.len() > cap_out {
                            return Err(Trap::Runtime(format!(
                                "net.send: {} bytes exceed CAP_ACC_OUT ({}); chunk the write (REACTOR.md §3)",
                                data.len(),
                                cap_out
                            )));
                        }
                        if !has_slot {
                            return Err(Trap::Runtime(
                                "net.send: no output slot and nothing in flight to wait for — pool discipline bug (REACTOR.md §3)"
                                    .into(),
                            ));
                        }
                        if let Some(cn) = self.nets.borrow_mut().live_mut(idx, generation) {
                            cn.send_acc.extend_from_slice(&data);
                        }
                        Act::CopyOut(data.len())
                    } else if !has_slot {
                        Act::NoSlot
                    } else {
                        let take = {
                            let mut r = self.nets.borrow_mut();
                            match r.live_mut(idx, generation) {
                                Some(cn) => {
                                    let space = cap_out - cn.send_acc.len();
                                    let take = space.min(data.len());
                                    cn.send_acc.extend_from_slice(&data[..take]);
                                    take
                                }
                                None => 0,
                            }
                        };
                        Act::CopyOut(take)
                    }
                };
                match act {
                    Act::Pend => {
                        self.pending_net = Some(NetPend::Send(idx));
                        Ok(pending())
                    }
                    Act::Direct(n) => {
                        self.trace_event(
                            RecordKind::Channel,
                            &format!("net:send-direct:{idx}:{n}"),
                        );
                        Ok(some(Value::Int(n as i128)))
                    }
                    Act::CopyOut(n) => {
                        self.trace_event(
                            RecordKind::Channel,
                            &format!("net:send-copyout:{idx}:{n}"),
                        );
                        Ok(some(Value::Int(n as i128)))
                    }
                    Act::NoSlot => {
                        self.trace_event(RecordKind::Channel, &format!("net:send-noslot:{idx}"));
                        Ok(some(Value::Int(0)))
                    }
                }
            }
            "net.close" => {
                let (idx, generation) = conn_of(vals, 0, primitive)?;
                let mut ptrs = Vec::new();
                {
                    let mut r = self.nets.borrow_mut();
                    if r.live(idx, generation).is_some() {
                        if let Some(cn) = r.conns[idx].take() {
                            for slot in cn.ready {
                                if let Some(s) = r.pool.get_mut(slot).and_then(|x| x.take()) {
                                    ptrs.push(s.ptr);
                                }
                            }
                        }
                    }
                }
                let freed = ptrs.len();
                for ptr in ptrs {
                    self.arena.free(ptr)?;
                }
                if freed > 0 {
                    self.trace_event(RecordKind::Channel, &format!("net:close:{idx}"));
                }
                Ok(Value::Unit)
            }
            "net.pool_free" => {
                let n = self.nets.borrow().pool_free();
                Ok(Value::Int(n as i128))
            }
            "net.conn_generation" => {
                let idx = uint(vals, 0, primitive)?;
                let g = self
                    .nets
                    .borrow()
                    .generations
                    .get(idx)
                    .copied()
                    .unwrap_or(0);
                Ok(Value::Int(g as i128))
            }
            other => Err(Trap::Runtime(format!(
                "unknown net primitive `{other}` (fake reactor, REACTOR.md §7)"
            ))),
        }
    }

    fn nursery_call(&mut self, primitive: &str, vals: &[Value]) -> Result<Value, Trap> {
        fn arg(vals: &[Value], i: usize, prim: &str) -> Result<Value, Trap> {
            vals.get(i)
                .cloned()
                .ok_or_else(|| Trap::Runtime(format!("{prim} called with too few arguments")))
        }
        match primitive {
            "nursery.enter" => {
                self.nurseries.push(Nursery { tasks: Vec::new() });
                Ok(Value::Int((self.nurseries.len() - 1) as i128))
            }
            "nursery.exit" => {
                self.nurseries.pop();
                Ok(Value::Unit)
            }
            "nursery.join" => {
                let id = match arg(vals, 0, primitive)? {
                    Value::Int(i) if i >= 0 => i as usize,
                    _ => {
                        return Err(Trap::Runtime(
                            "nursery.join handle is not a machine int".into(),
                        ));
                    }
                };
                let done = self
                    .nurseries
                    .last()
                    .and_then(|n| n.tasks.get(id))
                    .and_then(|t| t.as_ref())
                    .and_then(|t| t.strand.done.clone());
                match done {
                    Some(rets) => {
                        let v = match rets.len() {
                            0 => Value::Unit,
                            1 => rets.into_iter().next().expect("len checked"),
                            _ => Value::Agg(rets),
                        };
                        Ok(Value::Agg(vec![Value::Sym("Ready".to_string()), v]))
                    }
                    None => {
                        if self.nurseries.last().is_none_or(|n| id >= n.tasks.len()) {
                            return Err(Trap::Runtime(format!(
                                "nursery.join of unknown task {id}"
                            )));
                        }
                        self.pending_join = Some(id);
                        Ok(Value::Agg(vec![Value::Sym("Pending".to_string())]))
                    }
                }
            }
            _ => {
                if let Some(target) = primitive.strip_prefix("nursery.pump:") {
                    // The stream driver (D-104): the spawned strand is the
                    // stream fn itself; each `yield` sends one value into
                    // the channel (vals[1]), `stop` closes it. Arguments
                    // after the channel are the stream fn's own.
                    let index = self.index_of(target).ok_or_else(|| {
                        Trap::Runtime(format!("nursery.pump: unknown stream fn `{target}`"))
                    })?;
                    let tx = match arg(vals, 1, primitive)? {
                        Value::Int(i) if i >= 0 => i as usize,
                        _ => {
                            return Err(Trap::Runtime(
                                "nursery.pump channel is not a machine int".into(),
                            ));
                        }
                    };
                    let nursery = self.nurseries.last_mut().ok_or_else(|| {
                        Trap::Runtime(
                            "nursery.pump outside a `task::scope` (D-104 stream driver)".into(),
                        )
                    })?;
                    let id = nursery.tasks.len();
                    nursery.tasks.push(Some(NurseryTask {
                        strand: PollStrand {
                            index,
                            label: format!("pump:{target}"),
                            args: vals.iter().skip(2).cloned().collect(),
                            started: false,
                            is_body: false,
                            frame0: 0,
                            origin_base: 0,
                            base_depth: 0,
                            snap: None,
                            resume: None,
                            pending: None,
                            done: None,
                            pump_tx: Some(tx),
                            pending_yield: None,
                        },
                    }));
                    self.trace_event(RecordKind::Schedule, &format!("spawn:pump:{target}#{id}"));
                    return Ok(Value::Int(id as i128));
                }
                let Some(target) = primitive.strip_prefix("nursery.spawn:") else {
                    return Err(Trap::Runtime(format!(
                        "unknown nursery primitive {primitive}"
                    )));
                };
                let index = self.index_of(target).ok_or_else(|| {
                    Trap::Runtime(format!("nursery.spawn: unknown task `{target}`"))
                })?;
                let nursery = self.nurseries.last_mut().ok_or_else(|| {
                    Trap::Runtime("nursery.spawn outside a `task::scope` (D-104 phase 3)".into())
                })?;
                let id = nursery.tasks.len();
                nursery.tasks.push(Some(NurseryTask {
                    strand: PollStrand {
                        index,
                        label: target.to_string(),
                        args: vals.iter().skip(1).cloned().collect(),
                        started: false,
                        is_body: false,
                        frame0: 0,
                        origin_base: 0,
                        base_depth: 0,
                        snap: None,
                        resume: None,
                        pending: None,
                        done: None,
                        pump_tx: None,
                        pending_yield: None,
                    },
                }));
                self.trace_event(RecordKind::Schedule, &format!("spawn:{target}#{id}"));
                Ok(Value::Int(id as i128))
            }
        }
    }

    /// One `.latr` event (D-104 phase 3): the recorder stamps the global
    /// sequence number; strand-segment, spawn and channel-operation
    /// events ride the pre-existing `Schedule`/`Resume`/`Channel` kinds.
    fn trace_event(&self, kind: RecordKind, payload: &str) {
        if let Some(t) = &self.trace {
            let h = lattice_ast::hash::hash_str(payload).to_string();
            let _ = t.record(TraceRecord::new(0, kind, h));
        }
    }

    /// Bounded channels (SPEC §4.6.4, D-104 phase 2): the machine owns
    /// the channel table — handles are indices into it, carried as `Int`
    /// values in `Sender[T]`/`Receiver[T]` slots (the type system keeps
    /// the two apart; erasure does not need to). Results use the ordinary
    /// enum representations: `Some(v)`/`None` for recv,
    /// `Ok(())`/`Err((v, ChanErr))` for send, and a `Pending` tag the
    /// lowering branched on before the segment ended. A refused blocking
    /// operation registers `pending_chan` for the poll driver.
    fn chan_call(&mut self, primitive: &str, vals: &[Value]) -> Result<Value, Trap> {
        fn arg(vals: &[Value], i: usize, prim: &str) -> Result<Value, Trap> {
            vals.get(i)
                .cloned()
                .ok_or_else(|| Trap::Runtime(format!("{prim} called with too few arguments")))
        }
        fn handle(vals: &[Value], prim: &str) -> Result<usize, Trap> {
            match arg(vals, 0, prim)? {
                Value::Int(i) if i >= 0 => Ok(i as usize),
                _ => Err(Trap::Runtime("channel handle is not a machine int".into())),
            }
        }
        fn tag1(name: &str, payload: Value) -> Value {
            Value::Agg(vec![Value::Sym(name.to_string()), payload])
        }
        fn send_err(v: Value, kind: &str) -> Value {
            // The `ChanErr` payload is an enum value like any other: a
            // unit variant is the one-slot aggregate `[tag]`, not a bare
            // symbol (matching on it projects slot 0).
            tag1(
                "Err",
                Value::Agg(vec![v, Value::Agg(vec![Value::Sym(kind.to_string())])]),
            )
        }
        fn pending() -> Value {
            Value::Agg(vec![Value::Sym("Pending".to_string())])
        }
        let mut chans = self.chans.borrow_mut();
        match primitive {
            "chan.bounded" => {
                let cap = match arg(vals, 0, primitive)? {
                    Value::Int(n) => n.max(0) as usize,
                    _ => return Err(Trap::Runtime("chan.bounded needs a capacity".into())),
                };
                chans.push(ChanState {
                    cap,
                    queue: VecDeque::new(),
                    senders: 1,
                    receiver_alive: true,
                });
                let id = Value::Int((chans.len() - 1) as i128);
                Ok(Value::Agg(vec![id.clone(), id]))
            }
            "chan.send" | "chan.try_send" => {
                let blocking = primitive == "chan.send";
                let id = handle(vals, primitive)?;
                self.trace_event(RecordKind::Channel, &format!("chan:{id}:{primitive}"));
                let v = arg(vals, 1, primitive)?;
                let Some(c) = chans.get_mut(id) else {
                    return Ok(send_err(v, "Closed"));
                };
                if !c.receiver_alive {
                    return Ok(send_err(v, "Closed"));
                }
                if c.queue.len() < c.cap {
                    c.queue.push_back(v);
                    return Ok(tag1("Ok", Value::Unit));
                }
                if blocking {
                    self.pending_chan = Some((id, true));
                    Ok(pending())
                } else {
                    Ok(send_err(v, "Full"))
                }
            }
            "chan.recv" | "chan.try_recv" => {
                let blocking = primitive == "chan.recv";
                let id = handle(vals, primitive)?;
                self.trace_event(RecordKind::Channel, &format!("chan:{id}:{primitive}"));
                let Some(c) = chans.get_mut(id) else {
                    return Ok(Value::Agg(vec![Value::Sym("None".to_string())]));
                };
                if let Some(v) = c.queue.pop_front() {
                    return Ok(tag1("Some", v));
                }
                if c.senders == 0 || !c.receiver_alive {
                    return Ok(Value::Agg(vec![Value::Sym("None".to_string())]));
                }
                if blocking {
                    self.pending_chan = Some((id, false));
                    Ok(pending())
                } else {
                    Ok(Value::Agg(vec![Value::Sym("None".to_string())]))
                }
            }
            "chan.clone_tx" => {
                let id = handle(vals, primitive)?;
                if let Some(c) = chans.get_mut(id) {
                    c.senders = c.senders.saturating_add(1);
                }
                Ok(Value::Int(id as i128))
            }
            "chan.close_tx" => {
                let id = handle(vals, primitive)?;
                if let Some(c) = chans.get_mut(id) {
                    c.senders = c.senders.saturating_sub(1);
                }
                Ok(Value::Unit)
            }
            "chan.close_rx" => {
                let id = handle(vals, primitive)?;
                if let Some(c) = chans.get_mut(id) {
                    c.receiver_alive = false;
                    c.queue.clear();
                }
                Ok(Value::Unit)
            }
            _ => Err(Trap::Runtime(format!(
                "unknown channel primitive {primitive}"
            ))),
        }
    }

    /// Whether a strand blocked on channel `id` could make progress if
    /// resumed now (D-104 phase 2). The single-strand poll driver uses it
    /// to tell a spurious re-poll from a genuine deadlock.
    fn chan_wakeable(&self, id: usize, is_send: bool) -> bool {
        let chans = self.chans.borrow();
        match chans.get(id) {
            // A vanished channel cannot block forever; the retry answers.
            None => true,
            Some(c) => {
                if is_send {
                    !c.receiver_alive || c.queue.len() < c.cap
                } else {
                    !c.queue.is_empty() || c.senders == 0 || !c.receiver_alive
                }
            }
        }
    }

    /// The instruction loop of one call, generic over the instrumentation.
    /// Park a strand's frames (D-104 phase 3): detach the frames from
    /// `frame0` up and the slot tail they own into a snapshot (bases
    /// rebased to the first parked frame), leaving the machine depth at
    /// the strand boundary. Caller frames below `frame0` stay live.
    fn park_strand(&mut self, frame0: usize, base_depth: usize) -> StrandSnap {
        let origin = self.frames[frame0].base;
        let mut frames: Vec<Frame> = self.frames.drain(frame0..).collect();
        for f in &mut frames {
            f.base -= origin;
        }
        let slots: Vec<Option<Value>> = self.slots.drain(origin..).collect();
        StrandSnap {
            frames,
            slots,
            depth: std::mem::replace(&mut self.depth, base_depth),
        }
    }

    /// Restore a parked strand (the inverse of `park_strand`): its slots
    /// land on top of whatever is live now, frames rebase onto them.
    fn restore_strand(&mut self, snap: StrandSnap, frame0: usize) {
        debug_assert_eq!(self.frames.len(), frame0);
        let origin = self.slots.len();
        self.slots.extend(snap.slots);
        self.frames.extend(snap.frames.into_iter().map(|mut f| {
            f.base += origin;
            f
        }));
        self.depth = snap.depth;
    }

    /// Run one segment of one strand (D-104 phases 2–3). A parked strand
    /// is restored first; a fresh task gets its entry frame here — the
    /// `call` prologue replicated, because the frame belongs to the
    /// strand, not to a Rust call. Returns the outcome when the strand
    /// reached `Ret` (its frames are left for `call` to unwind when it
    /// is the body; a finished task unwinds itself here), else parks
    /// the strand and records why it stopped.
    fn poll_step(&mut self, st: &mut PollStrand) -> Result<Option<RunOutcome>, Trap> {
        if let Some(snap) = st.snap.take() {
            self.restore_strand(snap, st.frame0);
        } else if !st.started {
            st.frame0 = self.frames.len();
            st.origin_base = self.slots.len();
            st.base_depth = self.depth;
            if self.depth >= MAX_DEPTH {
                return Err(Trap::CallDepth);
            }
            let f = self.exec[st.index];
            let width = self.widths[st.index];
            let base = self.slots.len();
            self.slots.resize(base + width, None);
            self.frames.push(Frame { base, width });
            for ((v, _ty), val) in f.params.iter().zip(st.args.iter()) {
                self.set_slot(*v, val.clone());
            }
            if let Some(stats) = &mut self.stats {
                stats.calls += 1;
            }
            self.depth += 1;
            st.started = true;
        }
        self.pending_args.clear();
        self.pending_sleep_ns = None;
        self.pending_chan = None;
        self.pending_net = None;
        self.pending_join = None;
        self.pending_slice = false;
        self.seg_start_steps = self.steps;
        let resume_payload = format!("strand:{}", st.label);
        self.trace_event(RecordKind::Resume, &resume_payload);
        if let Some(v) = st.pending_yield.take() {
            // The scheduler woke this pump because its channel has room
            // again; complete the parked send before the stream resumes.
            let tx = st.pump_tx.expect("pending_yield only on pump strands");
            let fits = {
                let chans = self.chans.borrow();
                chans.get(tx).is_some_and(|c| c.queue.len() < c.cap)
            };
            if fits {
                if let Some(c) = self.chans.borrow_mut().get_mut(tx) {
                    c.queue.push_back(v);
                }
            } else {
                st.pending_yield = Some(v);
                st.pending = Some(PendReason::Chan(tx, true));
                st.snap = Some(self.park_strand(st.frame0, st.base_depth));
                return Ok(None);
            }
        }
        let mut out = self.run_body::<false, false>(st.index, st.resume.take())?;
        if out.pending.is_none() {
            st.done = Some(out.rets.clone());
            st.pending = None;
            if let Some(tx) = st.pump_tx {
                // Stream `stop` (or falling off the end): the pump's
                // last act is closing the channel it owned, so the
                // consumer drains what was yielded and then sees None.
                if let Some(c) = self.chans.borrow_mut().get_mut(tx) {
                    c.senders = c.senders.saturating_sub(1);
                }
            }
            if !st.is_body {
                while self.frames.len() > st.frame0 {
                    let f = self.frames.pop().expect("strand frame present");
                    self.slots.truncate(f.base);
                }
                self.slots.truncate(st.origin_base);
                self.depth = st.base_depth;
            }
            return Ok(Some(out));
        }
        // Stream pump (D-104 driver): a yielded value enters the
        // channel now, or parks the strand until the consumer drains.
        // A closed receiver ends the pump: the undeliverable value is
        // the join result.
        let mut pump_reason: Option<PendReason> = None;
        if !out.yielded.is_empty() {
            if let Some(tx) = st.pump_tx {
                let mut yielded = std::mem::take(&mut out.yielded);
                let v = if yielded.len() == 1 {
                    yielded.remove(0)
                } else {
                    Value::Agg(yielded)
                };
                let (alive, fits) = {
                    let chans = self.chans.borrow();
                    match chans.get(tx) {
                        Some(c) => (c.receiver_alive, c.queue.len() < c.cap),
                        None => (false, false),
                    }
                };
                if !alive {
                    st.done = Some(vec![v.clone()]);
                    st.pending = None;
                    while self.frames.len() > st.frame0 {
                        let f = self.frames.pop().expect("strand frame present");
                        self.slots.truncate(f.base);
                    }
                    self.slots.truncate(st.origin_base);
                    self.depth = st.base_depth;
                    return Ok(Some(RunOutcome {
                        rets: vec![v],
                        updates: out.updates,
                        steps: out.steps,
                        zeroized: out.zeroized,
                        pending: None,
                        yielded: Vec::new(),
                    }));
                }
                if fits {
                    if let Some(c) = self.chans.borrow_mut().get_mut(tx) {
                        c.queue.push_back(v);
                    }
                    pump_reason = Some(PendReason::YieldBreak);
                } else {
                    st.pending_yield = Some(v);
                    pump_reason = Some(PendReason::Chan(tx, true));
                }
            }
        }
        let reason = if let Some(r) = pump_reason {
            r
        } else if self.pending_slice {
            // Certified slice (D-104 phase 2): immediately runnable, no
            // waker, no clock advance, counted but unobservable.
            self.slices_taken += 1;
            if let Some(stats) = &mut self.stats {
                stats.slices += 1;
            }
            PendReason::Slice
        } else if let Some(ns) = self.pending_sleep_ns.take() {
            PendReason::Sleep(self.virtual_now_ns.saturating_add(ns))
        } else if let Some((id, is_send)) = self.pending_chan {
            PendReason::Chan(id, is_send)
        } else if let Some(pend) = self.pending_net {
            PendReason::Net(pend)
        } else if let Some(id) = self.pending_join {
            PendReason::Join(id)
        } else {
            PendReason::Slice
        };
        st.resume = Some((
            out.pending.expect("checked above"),
            std::mem::take(&mut self.pending_args),
        ));
        st.pending = Some(reason);
        st.snap = Some(self.park_strand(st.frame0, st.base_depth));
        Ok(None)
    }

    /// Whether one strand could make progress right now (D-104 phase 3):
    /// fresh strands always can; a parked one only when its recorded
    /// wakeup condition holds.
    fn strand_runnable(&self, current: Option<usize>, body: &PollStrand) -> bool {
        let st = match current {
            None => body,
            Some(tid) => match self
                .nurseries
                .last()
                .and_then(|n| n.tasks.get(tid))
                .and_then(|t| t.as_ref())
            {
                Some(t) => &t.strand,
                None => return false,
            },
        };
        if st.done.is_some() {
            return false;
        }
        match &st.pending {
            None => true,
            Some(PendReason::Slice) => true,
            Some(PendReason::YieldBreak) => true,
            Some(PendReason::Sleep(at)) => *at <= self.virtual_now_ns,
            Some(PendReason::Chan(id, is_send)) => self.chan_wakeable(*id, *is_send),
            Some(PendReason::Net(pend)) => self.net_wakeable(*pend),
            Some(PendReason::Join(id)) => self
                .nurseries
                .last()
                .and_then(|n| n.tasks.get(*id))
                .and_then(|t| t.as_ref())
                .is_some_and(|t| t.strand.done.is_some()),
        }
    }

    /// The next runnable strand after `current` in round-robin order
    /// (body first by convention, then tasks in spawn order), if any.
    fn next_runnable(&self, current: Option<usize>, body: &PollStrand) -> Option<Option<usize>> {
        let n = self.nurseries.last().map(|x| x.tasks.len()).unwrap_or(0);
        let total = n + 1;
        let after = match current {
            None => 0,
            Some(t) => t + 1,
        };
        for k in 1..=total {
            let slot = (after + k) % total;
            let cand = if slot == 0 { None } else { Some(slot - 1) };
            if self.strand_runnable(cand, body) {
                return Some(cand);
            }
        }
        None
    }

    /// The earliest virtual-clock wake among sleeping strands.
    fn earliest_sleep(&self, body: &PollStrand) -> Option<u64> {
        fn consider(best: &mut Option<u64>, st: &PollStrand) {
            if st.done.is_none() {
                if let Some(PendReason::Sleep(at)) = st.pending {
                    *best = Some(best.map_or(at, |b| b.min(at)));
                }
            }
        }
        let mut best = None;
        consider(&mut best, body);
        if let Some(n) = self.nurseries.last() {
            for t in n.tasks.iter().flatten() {
                consider(&mut best, &t.strand);
            }
        }
        best
    }

    fn nursery_has_unfinished(&self) -> bool {
        self.nurseries
            .last()
            .is_some_and(|n| n.tasks.iter().flatten().any(|t| t.strand.done.is_none()))
    }

    fn blocked_summary(&self, body: &PollStrand, current: Option<usize>) -> String {
        fn reason(st: &PollStrand) -> String {
            match st.pending {
                Some(PendReason::Chan(id, true)) => {
                    format!("blocked on channel {id} (send)")
                }
                Some(PendReason::Chan(id, false)) => {
                    format!("blocked on channel {id} (recv)")
                }
                Some(PendReason::Net(NetPend::Accept)) => "blocked on net accept".to_string(),
                Some(PendReason::Net(NetPend::Recv(c))) => {
                    format!("blocked on net recv conn {c}")
                }
                Some(PendReason::Net(NetPend::Send(c))) => {
                    format!("blocked on net send conn {c}")
                }
                Some(PendReason::Join(id)) => format!("blocked joining task {id}"),
                Some(PendReason::Sleep(at)) => format!("sleeping until {at}ns"),
                Some(PendReason::Slice) => "sliced".to_string(),
                Some(PendReason::YieldBreak) => "yielded".to_string(),
                None => "runnable".to_string(),
            }
        }
        let mut parts = vec![format!("body {}", reason(body))];
        // A script event for a `(conn, generation)` nobody opened is dropped by
        // §2 rather than fatal, so the script's mistake would otherwise read as
        // a scheduler deadlock. Name it here (D-122).
        let stale = self.nets.borrow().stale.clone();
        if !stale.is_empty() {
            let table: Vec<String> = self
                .nets
                .borrow()
                .conns
                .iter()
                .enumerate()
                .map(|(i, c)| match c {
                    Some(c) => format!("{i}g{}", c.generation),
                    None => format!("{i}-"),
                })
                .collect();
            parts.push(format!(
                "script events dropped as stale: {} (connections: [{}])",
                stale.join(", "),
                table.join(", ")
            ));
        }
        if let Some(n) = self.nurseries.last() {
            for (i, t) in n.tasks.iter().enumerate() {
                match t {
                    Some(t) => parts.push(format!("task {i} {}", reason(&t.strand))),
                    None => parts.push(format!("task {i} running")),
                }
            }
        }
        let _ = current;
        parts.join(", ")
    }

    /// Drive a poll function and its nursery (D-104 phases 2–3): the
    /// single-strand poll loop of phase 2, generalised to the body
    /// strand plus every spawned task. A strand runs while it is
    /// runnable; when nothing is runnable the virtual clock jumps to
    /// the earliest sleep wake, and when nothing is asleep either the
    /// run is deterministically deadlocked. If the body somehow
    /// finishes with tasks outstanding (its auto-joins should make
    /// that impossible), its outcome is deferred while the tasks
    /// drain — structured exit, never orphans.
    fn run_stranded(&mut self, index: usize) -> Result<RunOutcome, Trap> {
        const POLL_BUDGET: u64 = 10_000_000;
        let body_frame0 = self.frames.len() - 1;
        let body_label = self.exec[index].name.clone();
        let mut body = PollStrand {
            index,
            label: body_label,
            args: Vec::new(),
            started: true,
            is_body: true,
            frame0: body_frame0,
            origin_base: self.frames[body_frame0].base,
            base_depth: self.depth - 1,
            snap: None,
            resume: None,
            pending: None,
            done: None,
            pump_tx: None,
            pending_yield: None,
        };
        let mut segments: u64 = 0;
        let mut current: Option<usize> = None;
        let mut body_outcome: Option<RunOutcome> = None;
        loop {
            let must_offer_turn = matches!(
                match current {
                    None => body.pending,
                    Some(tid) => self
                        .nurseries
                        .last()
                        .and_then(|n| n.tasks.get(tid))
                        .and_then(|t| t.as_ref())
                        .map(|t| t.strand.pending)
                        .unwrap_or(None),
                },
                // A certified slice cut offers the turn like a yield
                // does: otherwise a strand burning pure steps keeps
                // it through every cut and a ready light strand waits
                // out the whole burn — the §5 bound (wait <= n*B)
                // would be vacuous for compute-heavy handlers. With
                // no LAT_SLICE there are no cuts and nothing changes.
                Some(PendReason::YieldBreak) | Some(PendReason::Slice)
            );
            if must_offer_turn || !self.strand_runnable(current, &body) {
                match self.next_runnable(current, &body) {
                    Some(next) => current = next,
                    None => {
                        // Fake reactor (REACTOR.md §7): when nothing is
                        // runnable the scripted network has, in effect,
                        // already delivered — apply its events (burst
                        // caps bound the pile-up) before concluding
                        // deadlock. Kernel-burst model: userspace parked
                        // is exactly when the queue fills ahead of it.
                        let mut acted = false;
                        if self.reactor_advance()? {
                            if let Some(next) = self.next_runnable(current, &body) {
                                current = next;
                                acted = true;
                            }
                        }
                        if acted {
                            // fall through to the segment run below
                        } else if let Some(wake) = self.earliest_sleep(&body) {
                            self.virtual_now_ns = self.virtual_now_ns.max(wake);
                            match self.next_runnable(current, &body) {
                                Some(next) => current = next,
                                None => {
                                    return Err(Trap::Runtime(
                                        "poll scheduler: sleep wake raced (D-104)".into(),
                                    ));
                                }
                            }
                        } else if body_outcome.is_some() {
                            if let Some(snap) = body.snap.take() {
                                self.restore_strand(snap, body.frame0);
                            }
                            return Ok(body_outcome.take().expect("checked above"));
                        } else {
                            let summary = self.blocked_summary(&body, current);
                            if let Some(snap) = body.snap.take() {
                                self.restore_strand(snap, body.frame0);
                            }
                            return Err(Trap::Runtime(format!(
                                "deadlock: every strand is blocked ({summary}) with nothing able to wake it (D-104)"
                            )));
                        }
                    }
                }
            }
            segments += 1;
            if segments > POLL_BUDGET {
                if let Some(snap) = body.snap.take() {
                    self.restore_strand(snap, body.frame0);
                }
                return Err(Trap::Runtime(
                    "poll budget exhausted: segmented strands did not reach Ret (D-104)".into(),
                ));
            }
            let outcome = match current {
                None => match self.poll_step(&mut body) {
                    Ok(o) => o,
                    Err(t) => {
                        if let Some(snap) = body.snap.take() {
                            self.restore_strand(snap, body.frame0);
                        }
                        return Err(t);
                    }
                },
                Some(tid) => {
                    // Take the task out (the borrow rules require it),
                    // run one segment, put it back at the same id.
                    let mut task = {
                        let nursery = self.nurseries.last_mut().ok_or_else(|| {
                            Trap::Runtime(
                                "nursery task vanished under the scheduler (D-104 phase 3)".into(),
                            )
                        })?;
                        let slot = nursery.tasks.get_mut(tid).ok_or_else(|| {
                            Trap::Runtime("nursery task id out of range (D-104 phase 3)".into())
                        })?;
                        slot.take().ok_or_else(|| {
                            Trap::Runtime("nursery task already running (D-104 phase 3)".into())
                        })?
                    };
                    let out = self.poll_step(&mut task.strand);
                    if let Some(n) = self.nurseries.last_mut() {
                        if let Some(slot) = n.tasks.get_mut(tid) {
                            *slot = Some(task);
                        }
                    }
                    match out {
                        Ok(o) => o,
                        Err(t) => {
                            // A task that traps mid-segment leaves its
                            // frames on the stack (nothing parked them).
                            // Restoring the body's snapshot on top of
                            // them trips restore_strand's boundary
                            // assert and masks the real trap behind a
                            // panic (found by net.evict consuming its
                            // slot, R4). Drop the leftovers back to the
                            // body's boundary first: the first leftover
                            // frame's slot base is exactly the prefix
                            // length the body's snapshot reattaches to.
                            if self.frames.len() > body.frame0 {
                                let prefix = self.frames[body.frame0].base;
                                self.frames.truncate(body.frame0);
                                self.slots.truncate(prefix);
                            }
                            if let Some(snap) = body.snap.take() {
                                self.restore_strand(snap, body.frame0);
                            }
                            return Err(t);
                        }
                    }
                }
            };
            if let Some(out) = outcome {
                match current {
                    None => {
                        if self.nursery_has_unfinished() {
                            body_outcome = Some(out);
                            current = Some(0);
                        } else {
                            return Ok(out);
                        }
                    }
                    Some(_) => {
                        if body_outcome.is_some() && !self.nursery_has_unfinished() {
                            return Ok(body_outcome.take().expect("checked above"));
                        }
                        current = None;
                    }
                }
            }
        }
    }

    fn run_body<const STATS: bool, const FAST: bool>(
        &mut self,
        index: usize,
        start: Option<(u32, Vec<Value>)>,
    ) -> Result<RunOutcome, Trap> {
        let f = self.exec[index];
        let mut region_id = f.entry;
        if let Some((region, vals)) = &start {
            let r = self
                .region_of(index, *region)
                .ok_or_else(|| Trap::Unsupported(format!("resume region {region} missing")))?;
            for (i, (p, _)) in r.region.params.iter().enumerate() {
                let v = vals.get(i).cloned().unwrap_or(Value::Unit);
                self.set_slot(*p, v);
            }
            region_id = *region;
        }
        let mut zeroized = 0usize;
        // Certified slicing (D-104 phase 2) watches region re-entries: a
        // region entered twice within one segment is a loop back-edge, the
        // only cut points phase 2 certifies. Untracked (and free) unless a
        // slice budget is set.
        let slicing = self.slice_budget.is_some();
        let mut visited: Vec<u32> = Vec::new();
        let outcome = loop {
            if start.is_none()
                && FAST
                && self
                    .fast_enter
                    .get(index)
                    .and_then(|enter| enter.get(region_id as usize))
                    .copied()
                    .unwrap_or(false)
            {
                if let Some(exit) = self.try_fast(index, region_id)? {
                    match exit {
                        FastExit::Next(next) => {
                            region_id = next;
                            continue;
                        }
                        FastExit::TierUp(region) => {
                            region_id = region;
                            continue;
                        }
                        FastExit::Return(rets, updates) => {
                            break Ok(RunOutcome {
                                rets,
                                updates,
                                steps: self.steps,
                                zeroized,
                                pending: None,
                                yielded: Vec::new(),
                            });
                        }
                    }
                }
            }
            let Some(r) = self.region_of(index, region_id) else {
                break Err(Trap::Unsupported(format!("region {region_id} missing")));
            };
            if STATS {
                let width = self.frame().width;
                if let Some(stats) = &mut self.stats {
                    stats.region_entries += 1;
                    stats.max_frame_slots = stats.max_frame_slots.max(width);
                }
            }
            let region = r.region;
            if slicing && visited.contains(&region_id) {
                let over = self
                    .slice_budget
                    .is_some_and(|f| self.steps.saturating_sub(self.seg_start_steps) > f);
                if over {
                    // Certified slice at a back-edge: the region's
                    // parameters are the loop-carried state (SSA), so they
                    // are the whole continuation; frame slots outside them
                    // stay alive in this frame untouched.
                    let mut pending_args = Vec::with_capacity(region.params.len());
                    for (p, _) in &region.params {
                        pending_args.push(
                            self.slots
                                .get(self.at(*p))
                                .and_then(|slot| slot.as_ref())
                                .cloned()
                                .unwrap_or(Value::Unit),
                        );
                    }
                    self.pending_args = pending_args;
                    self.pending_slice = true;
                    let mut updates = Vec::new();
                    for (index, (param, _)) in f.params.iter().enumerate() {
                        updates.push((index, self.value(*param)?));
                    }
                    break Ok(RunOutcome {
                        rets: Vec::new(),
                        updates,
                        steps: self.steps,
                        zeroized,
                        pending: Some(region_id),
                        yielded: Vec::new(),
                    });
                }
            }
            if slicing {
                visited.push(region_id);
            }
            if self.trace_vm {
                let bound: Vec<String> = region
                    .params
                    .iter()
                    .map(|(p, _)| match self.slots.get(self.at(*p)) {
                        Some(Some(Value::Int(i))) => format!("{p}={i}"),
                        Some(Some(Value::Bool(b))) => format!("{p}={b}"),
                        Some(Some(Value::Unit)) => format!("{p}=()"),
                        Some(Some(_)) => format!("{p}=<other>"),
                        _ => format!("{p}=<unbound>"),
                    })
                    .collect();
                eprintln!("R{region_id} [{}] {:?}", bound.join(" "), region.term);
            }
            self.cursor = r.plans as usize;
            let mut failed = None;
            for (i, ins) in region.instrs.iter().enumerate() {
                self.steps += 1;
                if self.steps > self.budget {
                    failed = Some(Trap::Budget);
                    break;
                }
                // Compiled out when the machine is not reporting: a `const`
                // generic leaves the plain interpreter with no counter, no clock
                // and no branch (`docs/perf/BENCH.md` §2.6).
                let family = if STATS {
                    self.stats.as_ref().map(|_| ins.family())
                } else {
                    None
                };
                let started = if STATS && self.stats.as_ref().is_some_and(|stats| stats.timed) {
                    Some(std::time::Instant::now())
                } else {
                    None
                };
                let res = self.exec(ins);
                if STATS {
                    if let Some(stats) = &mut self.stats {
                        if let Some(family) = family {
                            *stats.families.entry(family).or_insert(0) += 1;
                            if let Some(started) = started {
                                *stats.nanos.entry(family).or_insert(0) +=
                                    started.elapsed().as_nanos() as u64;
                            }
                            match ins {
                                LirInstr::Runtime { primitive, .. } => {
                                    *stats.runtime.entry(primitive.clone()).or_insert(0) += 1;
                                }
                                LirInstr::Call { target, .. } => {
                                    *stats.callees.entry(target.clone()).or_insert(0) += 1;
                                }
                                _ => {}
                            }
                        }
                    }
                }
                match res {
                    Ok(Some(v)) => {
                        if let Some(dst) = region.result_of(i) {
                            self.set_slot(dst, v);
                        }
                    }
                    Ok(None) => {
                        if matches!(ins, LirInstr::Zeroize(_)) {
                            zeroized += 1;
                        }
                    }
                    Err(e) => {
                        failed = Some(e);
                        break;
                    }
                }
            }
            if let Some(e) = failed {
                break Err(e);
            }
            match &region.term {
                LirTerm::Ret(vs, writebacks) => {
                    let mut rets = Vec::new();
                    for v in vs {
                        rets.push(self.value(*v)?);
                    }
                    // Only a `&mut` parameter travels back (DEVIATIONS D-79): a
                    // `&mut` parameter is a copy in this frame, a store rebinds
                    // the binding to a new value id, and the exit terminator
                    // names the value the binding holds *here*. That list is the
                    // whole write-back — the caller writes those values into its
                    // own operands.
                    //
                    // Copying every other parameter back as well was pure waste:
                    // it costs a clone, a `Value` in a `Vec` and a slot store per
                    // parameter on every return, and it measured **96 ns per
                    // parameter** (`docs/perf/BENCH.md` §2.5). A parameter that is not
                    // `&mut` cannot be observed by the caller at all, so writing
                    // its incoming value back into the slot it came from changes
                    // nothing.
                    let mut updates = Vec::new();
                    for (index, id) in writebacks {
                        updates.push((*index as usize, self.value(*id)?));
                    }
                    break Ok(RunOutcome {
                        rets,
                        updates,
                        steps: self.steps,
                        zeroized,
                        pending: None,
                        yielded: Vec::new(),
                    });
                }
                LirTerm::PollPending(state) => {
                    let mut updates = Vec::new();
                    for (index, (param, _)) in f.params.iter().enumerate() {
                        updates.push((index, self.value(*param)?));
                    }
                    break Ok(RunOutcome {
                        rets: Vec::new(),
                        updates,
                        steps: self.steps,
                        zeroized,
                        pending: Some(*state),
                        yielded: Vec::new(),
                    });
                }
                LirTerm::Suspend { target, args } => {
                    // A segment cut (D-104 phase 2): stop before entering the
                    // resume region; its inputs travel to the poll driver,
                    // which rebinds them here in the same frame.
                    let mut pending_args = Vec::with_capacity(args.len());
                    for a in args {
                        pending_args.push(self.value(*a)?);
                    }
                    self.pending_args = pending_args;
                    let mut updates = Vec::new();
                    for (index, (param, _)) in f.params.iter().enumerate() {
                        updates.push((index, self.value(*param)?));
                    }
                    break Ok(RunOutcome {
                        rets: Vec::new(),
                        updates,
                        steps: self.steps,
                        zeroized,
                        pending: Some(*target),
                        yielded: Vec::new(),
                    });
                }
                LirTerm::Yield {
                    values,
                    target,
                    args,
                } => {
                    // A stream yield (D-104 driver): stop with the yielded
                    // values for the pump strand; the continuation inputs
                    // travel exactly like a Suspend cut.
                    let mut yielded = Vec::with_capacity(values.len());
                    for v in values {
                        yielded.push(self.value(*v)?);
                    }
                    let mut pending_args = Vec::with_capacity(args.len());
                    for a in args {
                        pending_args.push(self.value(*a)?);
                    }
                    self.pending_args = pending_args;
                    let mut updates = Vec::new();
                    for (index, (param, _)) in f.params.iter().enumerate() {
                        updates.push((index, self.value(*param)?));
                    }
                    break Ok(RunOutcome {
                        rets: Vec::new(),
                        updates,
                        steps: self.steps,
                        zeroized,
                        pending: Some(*target),
                        yielded,
                    });
                }
                LirTerm::Jmp { target, args } => {
                    let Some(next) = self.region_of(index, *target) else {
                        break Err(Trap::Unsupported(format!("region {target} missing")));
                    };
                    self.bind_region_from(next.region, args, r.moves.jmp)?;
                    region_id = *target;
                }
                LirTerm::Br {
                    cond,
                    then_args,
                    then_region,
                    else_args,
                    else_region,
                } => {
                    let c = self.value(*cond)?;
                    let take = matches!(c, Value::Bool(true))
                        || c.as_int().map(|i| i != 0).unwrap_or(false);
                    let (target, argvals, moves) = if take {
                        (*then_region, then_args, r.moves.then_arm)
                    } else {
                        (*else_region, else_args, r.moves.else_arm)
                    };
                    let Some(next) = self.region_of(index, target) else {
                        break Err(Trap::Unsupported(format!("region {target} missing")));
                    };
                    self.bind_region_from(next.region, argvals, moves)?;
                    region_id = target;
                }
                LirTerm::Unreachable => break Err(Trap::Unsupported("reached unreachable".into())),
            }
        };
        outcome
    }

    /// Release a runtime value without confusing host-owned strings/bytes
    /// with arena pointers.  Aggregates are cleaned recursively so derived
    /// decode error paths can release every occupied linear field exactly once.
    fn free_value(&mut self, value: Value) -> Result<(), Trap> {
        match value {
            Value::Ptr(pointer) => self.arena.free(pointer),
            // A slice borrows; it does not own the block it points into.
            Value::Str(_) | Value::Bytes(_) | Value::Slice { .. } => Ok(()),
            Value::Agg(values) => {
                for value in values {
                    self.free_value(value)?;
                }
                Ok(())
            }
            _ => Err(Trap::Unsupported("free of a non-pointer".into())),
        }
    }

    /// Whether this aggregate is materialised as an image in the arena rather
    /// than carried as a value. Only a `repr(C)` aggregate has an L4 layout to
    /// materialise at; an enum or a non-`repr(C)` aggregate is a value
    /// (DEVIATIONS D-79).
    fn has_image(&self, ty: &LirTy) -> bool {
        let LirTy::Struct { name, size, .. } = ty else {
            return false;
        };
        if *size == 0 {
            return false;
        }
        self.program
            .aggregates
            .get(name)
            .map(|agg| agg.repr_c)
            .unwrap_or(false)
    }

    /// Take an aggregate image apart into the value shape `Construct` would have
    /// produced, reading declared fields in order. A nested aggregate comes back
    /// as the handle the slot holds, not as a nested value: its own image is what
    /// `Field` addresses.
    fn image_values(&self, addr: u32, name: &str) -> Result<Vec<Value>, Trap> {
        // The offsets come from the program's resolved aggregate table, so this
        // reads a table instead of recomputing a C11 layout per read (the table is
        // derived from the same `LayoutEnv`, `LirProgram::resolve_aggregates`).
        let Some(agg) = self.program.aggregates.get(name) else {
            return Ok(Vec::new());
        };
        let mut out = Vec::with_capacity(agg.fields.len());
        for (offset, ty) in &agg.fields {
            if handle_slot(ty) {
                let bytes = self.arena.read(addr, *offset as usize, 4)?;
                out.push(get_handle(bytes)?);
            } else if let Some(size) = ty.size().filter(|s| *s > 0) {
                let bytes = self.arena.read(addr, *offset as usize, size as usize)?;
                out.push(read_scalar(bytes, ty)?);
            }
        }
        Ok(out)
    }

    /// The value of slot `v` in the frame `exec` is running in.
    ///
    /// The slot is read by index (the ids are dense SSA names) and cloned: every
    /// caller is an instruction arm, which needs the value after the frame is
    /// borrowed mutably for its own result.
    fn value(&self, v: LirValue) -> Result<Value, Trap> {
        self.get_slot(v).cloned()
    }

    /// A borrowed operand.
    ///
    /// Reading a slot out of the frame is a `clone`, and for an aggregate that
    /// clone is an allocation — `structure` and `vec` paid one per operand read
    /// (`docs/design/EXECUTION.md` §3.2, P1 lever 1). An instruction that only *looks*
    /// at a value borrows it instead and lets the value it produces own what it
    /// needs.
    fn value_ref(&self, v: LirValue) -> Result<&Value, Trap> {
        self.get_slot(v)
    }

    fn exec(&mut self, ins: &LirInstr) -> Result<Option<Value>, Trap> {
        Ok(match ins {
            LirInstr::Const(lit, ty) => {
                // Text and bytes are views on their literal bytes, and the type
                // says which of the two they are (D-01.5).
                if let LirTy::Slice { text, .. } = ty {
                    match lit {
                        LitVal::Str(value) => Some(self.text_value(value.as_bytes(), *text)?),
                        LitVal::Bytes(value) => Some(self.text_value(value, *text)?),
                        _ => Some(round_to_width(lit_value(lit), ty)),
                    }
                } else {
                    Some(round_to_width(lit_value(lit), ty))
                }
            }
            LirInstr::Copy(v) => Some(self.value(*v)?),
            // The literal travels inside the instruction (S1): the operand is
            // produced exactly as the `Const` it replaced would have produced
            // it, from its own declared type, so the answer cannot depend on
            // whether erasure folded it.
            LirInstr::BinK {
                op,
                lhs,
                k,
                lit_ty,
                ty,
            } => {
                let a = self.value_ref(*lhs)?;
                let b = round_to_width(lit_value(k), lit_ty);
                Some(bin(op, ty, a, &b)?)
            }
            LirInstr::Bin { op, lhs, rhs, ty } => {
                let a = self.value_ref(*lhs)?;
                let b = self.value_ref(*rhs)?;
                // Two views compare by their bytes: `s.as_str() == "abc"` is a
                // question about the text, not about where the text starts
                // (D-01.5).
                if let (Value::Slice { .. }, Value::Slice { .. }) = (a, b) {
                    if let Some(pred) = op.strip_prefix("cmp:") {
                        let answer = self.slice_cmp(pred, a, b)?;
                        return Ok(Some(Value::Bool(answer)));
                    }
                }
                Some(bin(op, ty, a, b)?)
            }
            LirInstr::Tern {
                op,
                lhs,
                rhs,
                addend,
                ty,
            } => {
                let x = self.value_ref(*lhs)?;
                let y = self.value_ref(*rhs)?;
                let z = self.value_ref(*addend)?;
                Some(tern(op, ty, x, y, z)?)
            }
            LirInstr::Un { op, operand, ty } => {
                let a = self.value_ref(*operand)?;
                Some(round_to_width(un(op, ty, a)?, ty))
            }
            LirInstr::Cast { from, to, value } => {
                let v = self.value_ref(*value)?;
                Some(cast(from, to, v)?)
            }
            LirInstr::Len(v) => {
                // Borrowing is enough: the length is a number, not a copy.
                let p = self.value_ref(*v)?;
                match p {
                    Value::Ptr(p) => Some(Value::Int(self.arena.len_at(*p)? as i128)),
                    Value::Slice { len, .. } => Some(Value::Int(*len as i128)),
                    Value::Str(s) => Some(Value::Int(s.len() as i128)),
                    Value::Bytes(b) => Some(Value::Int(b.len() as i128)),
                    Value::Agg(values) => Some(Value::Int(values.len() as i128)),
                    _ => Some(Value::Int(0)),
                }
            }
            LirInstr::Alloca { ty, .. } | LirInstr::Alloc { ty, count: _ } => {
                let size = ty.size().unwrap_or(0) as usize;
                let n = match ins {
                    LirInstr::Alloc { count, .. } => (*count as usize).max(1),
                    _ => 1,
                };
                Some(Value::Ptr(self.arena.alloc(size.saturating_mul(n).max(1))?))
            }
            LirInstr::CopyArr { src, ty } => {
                // A deep array copy (D-132). The length is closed in the type, so
                // the byte count is the same constant the native backend copies.
                let value = self.value(*src)?;
                let size = ty.size().unwrap_or(1).max(1) as usize;
                let source = match value {
                    Value::Ptr(p) | Value::Slice { ptr: p, .. } => p,
                    other => {
                        return Err(Trap::Unsupported(format!(
                            "an array copy needs an array value, not {other:?}"
                        )))
                    }
                };
                let dst = self.arena.alloc(size)?;
                let bytes = self.arena.read(source, 0, size)?.to_vec();
                self.arena.write(dst, 0, &bytes)?;
                Some(Value::Ptr(dst))
            }
            LirInstr::Free(v) => {
                let value = self.value(*v)?;
                self.free_value(value)?;
                None
            }
            LirInstr::Offset { base, index, ty } => {
                // `base + index * sizeof(elem)`: the address a slice view starts
                // at. The element type is explicit, so the VM and LLVM scale the
                // index by the same number (DEVIATIONS D-82).
                let p = self.value(*base)?;
                let i = self.value(*index)?.as_int().unwrap_or(0);
                let size = i128::from(ty.size().unwrap_or(1));
                let p = match p {
                    Value::Ptr(p) | Value::Slice { ptr: p, .. } => Value::Ptr(p),
                    other => other,
                };
                let Value::Ptr(p) = p else {
                    return Err(Trap::Unsupported("offset of a non-pointer".into()));
                };
                let moved = i128::from(p).checked_add(
                    i.checked_mul(size)
                        .ok_or_else(|| Trap::Unsupported("pointer offset overflow".into()))?,
                );
                let moved = moved
                    .filter(|v| (0..=u32::MAX as i128).contains(v))
                    .ok_or_else(|| Trap::Unsupported("pointer offset out of the arena".into()))?;
                Some(Value::Ptr(moved as u32))
            }
            LirInstr::MakeSlice {
                base,
                begin,
                end,
                elem,
                text,
            }
            | LirInstr::SliceAt {
                base,
                begin,
                length: end,
                elem,
                text,
            } => {
                // `MakeSlice` counts `end - begin` elements; `SliceAt` is handed
                // the count directly. Both put the address and the count into one
                // value.
                let p = self.value(*base)?;
                let ptr = match p {
                    Value::Ptr(p) => p,
                    Value::Slice { ptr, .. } => ptr,
                    _ => return Err(Trap::Unsupported("slice of a non-pointer".into())),
                };
                let begin = self.value(*begin)?.as_int().unwrap_or(0);
                let size = i128::from(elem.size().unwrap_or(1));
                let moved = i128::from(ptr).checked_add(
                    begin
                        .checked_mul(size)
                        .ok_or_else(|| Trap::Unsupported("slice address overflow".into()))?,
                );
                let moved = moved
                    .filter(|v| (0..=u32::MAX as i128).contains(v))
                    .ok_or_else(|| Trap::Unsupported("slice address out of the arena".into()))?;
                let other = self.value(*end)?.as_int().unwrap_or(0);
                let len = match ins {
                    LirInstr::MakeSlice { .. } => other.saturating_sub(begin),
                    _ => other,
                };
                let len = u64::try_from(len.max(0)).unwrap_or(0);
                Some(Value::Slice {
                    ptr: moved as u32,
                    len,
                    text: *text,
                })
            }
            LirInstr::Load { ptr, index, ty } => {
                let p = self.value(*ptr)?;
                let i = self.value(*index)?.as_int().unwrap_or(0) as usize;
                let size = ty.size().unwrap_or(8) as usize;
                let off = i.saturating_mul(size);
                match p {
                    Value::Ptr(p) | Value::Slice { ptr: p, .. } => {
                        if handle_slot(ty) {
                            let bytes = self.arena.read(p, off, 4)?;
                            return Ok(Some(get_handle(bytes)?));
                        }
                        let bytes = self.arena.read(p, off, size)?;
                        Some(read_scalar(bytes, ty)?)
                    }
                    Value::Bytes(bytes) => {
                        let end = off.checked_add(size).ok_or(Trap::OutOfBounds {
                            offset: off,
                            len: bytes.len(),
                        })?;
                        let bytes = bytes.get(off..end).ok_or(Trap::OutOfBounds {
                            offset: off,
                            len: bytes.len(),
                        })?;
                        Some(read_scalar(bytes, ty)?)
                    }
                    Value::Agg(values) => {
                        values.get(i).cloned().map(Some).ok_or(Trap::OutOfBounds {
                            offset: i,
                            len: values.len(),
                        })?
                    }
                    _ => return Err(Trap::Unsupported("load through a non-pointer".into())),
                }
            }
            LirInstr::Store {
                ptr,
                index,
                value,
                ty,
            } => {
                let p = self.value(*ptr)?;
                let i = self.value(*index)?.as_int().unwrap_or(0) as usize;
                let v = self.value(*value)?;
                let p = match p {
                    Value::Ptr(p) | Value::Slice { ptr: p, .. } => p,
                    _ => return Err(Trap::Unsupported("store through a non-pointer".into())),
                };
                let size = ty.size().unwrap_or(8) as usize;
                let off = i.saturating_mul(size);
                let bytes = if handle_slot(ty) {
                    put_handle(&v)?
                } else {
                    write_scalar(&v, ty, size)?
                };
                self.arena.write(p, off, &bytes)?;
                None
            }
            LirInstr::Construct {
                ty,
                fields,
                nargs,
                args,
                ..
            } => {
                let mut vals = Vec::with_capacity(*nargs as usize);
                for a in args.iter().take(*nargs as usize) {
                    vals.push(self.value(*a)?);
                }
                // A `repr(C)` aggregate is materialised at its L4 layout in the
                // arena, so it has an address — which is what `&mut` into a
                // field needs (DEVIATIONS D-79). A nested aggregate occupies a
                // four-byte handle on its own image. Anything without a layout
                // (enums, non-`repr(C)` aggregates, engine tuples) stays a value.
                if self.has_image(ty) && !vals.is_empty() {
                    let size = ty.size().unwrap_or(0) as usize;
                    let addr = self.arena.alloc(size)?;
                    for (field, value) in fields.iter().zip(vals.iter()) {
                        if handle_slot(&field.ty) {
                            let bytes = put_handle(value)?;
                            self.arena.write(addr, field.offset as usize, &bytes)?;
                        } else if let Some(bytes) = write_scalar_opt(value, &field.ty)? {
                            self.arena.write(addr, field.offset as usize, &bytes)?;
                        }
                    }
                    Some(Value::Ptr(addr))
                } else {
                    Some(Value::Agg(vals))
                }
            }
            LirInstr::Field {
                base,
                index,
                ty,
                offset,
                address: _,
            } => {
                // The aggregate is read by reference: cloning the whole value to
                // read one field is an allocation per access, and `structure`
                // does 2.8M of them (`docs/design/EXECUTION.md` §3.2).
                if let Value::Agg(vs) = self.value_ref(*base)? {
                    return vs
                        .get(*index as usize)
                        .cloned()
                        .ok_or(Trap::Unsupported("field index out of range".into()))
                        .map(Some);
                }
                let b = self.value(*base)?;
                match b {
                    Value::Ptr(p) => {
                        if handle_slot(ty) {
                            let bytes = self.arena.read(p, *offset as usize, 4)?;
                            return Ok(Some(get_handle(bytes)?));
                        }
                        let size = ty.size().unwrap_or(1) as usize;
                        let bytes = self.arena.read(p, *offset as usize, size)?;
                        Some(read_scalar(bytes, ty)?)
                    }
                    _ => return Err(Trap::Unsupported("field of a non-aggregate".into())),
                }
            }
            LirInstr::FieldStore {
                base,
                index,
                ty,
                offset,
                value,
            } => {
                // §3.4 `p.f = e`. A value aggregate is rebuilt — the same
                // value-shaped model `Construct`/`Field` already use — while a
                // pointer (an array block, or a struct materialised in the
                // arena) is written through at the field's L4 offset. The
                // result is the updated aggregate, which is how the lowering
                // rebinds the place's root.
                let b = self.value(*base)?;
                let v = self.value(*value)?;
                match b {
                    Value::Agg(mut values) => {
                        let slot = values.get_mut(*index as usize).ok_or_else(|| {
                            Trap::Unsupported("field store index out of range".into())
                        })?;
                        *slot = v;
                        Some(Value::Agg(values))
                    }
                    Value::Ptr(p) => {
                        if handle_slot(ty) {
                            let bytes = put_handle(&v)?;
                            self.arena.write(p, *offset as usize, &bytes)?;
                            return Ok(Some(Value::Ptr(p)));
                        }
                        let size = ty.size().unwrap_or(1) as usize;
                        let bytes = write_scalar(&v, ty, size)?;
                        self.arena.write(p, *offset as usize, &bytes)?;
                        Some(Value::Ptr(p))
                    }
                    _ => return Err(Trap::Unsupported("field store on a non-aggregate".into())),
                }
            }
            LirInstr::Update {
                ptr,
                index,
                value,
                ty,
                ..
            } => {
                let base = self.value(*ptr)?;
                let i = self.value(*index)?.as_int().unwrap_or(0) as usize;
                let v = self.value(*value)?;
                match base {
                    Value::Ptr(p) => {
                        let size = ty.size().unwrap_or(1) as usize;
                        let bytes = if handle_slot(ty) {
                            put_handle(&v)?
                        } else {
                            write_scalar(&v, ty, size)?
                        };
                        self.arena.write(p, i.saturating_mul(size), &bytes)?;
                        Some(Value::Ptr(p))
                    }
                    // A write through a view returns the view, count included:
                    // the write moves no address (D-01.4).
                    Value::Slice { ptr: p, len, text } => {
                        let size = ty.size().unwrap_or(1) as usize;
                        let bytes = if handle_slot(ty) {
                            put_handle(&v)?
                        } else {
                            write_scalar(&v, ty, size)?
                        };
                        self.arena.write(p, i.saturating_mul(size), &bytes)?;
                        Some(Value::Slice { ptr: p, len, text })
                    }
                    Value::Agg(mut values) => {
                        let len = values.len();
                        let slot = values
                            .get_mut(i)
                            .ok_or(Trap::OutOfBounds { offset: i, len })?;
                        *slot = v;
                        Some(Value::Agg(values))
                    }
                    Value::Bytes(mut bytes) => {
                        let size = ty.size().unwrap_or(1) as usize;
                        let offset = i.saturating_mul(size);
                        let encoded = write_scalar(&v, ty, size)?;
                        let end = offset.checked_add(size).ok_or(Trap::OutOfBounds {
                            offset,
                            len: bytes.len(),
                        })?;
                        let len = bytes.len();
                        let slot = bytes
                            .get_mut(offset..end)
                            .ok_or(Trap::OutOfBounds { offset, len })?;
                        slot.copy_from_slice(&encoded);
                        Some(Value::Bytes(bytes))
                    }
                    _ => return Err(Trap::Unsupported("update of a non-aggregate".into())),
                }
            }
            LirInstr::Call {
                target,
                args,
                aggregate,
                ..
            } => {
                if let Some(cap) = target.strip_prefix("cap:") {
                    let granted = self.caps.iter().any(|c| c == cap);
                    if let Some(t) = &self.trace {
                        // ret 0 = granted, 1 = denied; the payload is the cap's hash.
                        let payload = lattice_ast::hash::hash_bytes(cap.as_bytes()).to_string();
                        let ret = if granted { 0 } else { 1 };
                        t.record(
                            TraceRecord::new(0, RecordKind::CapCheck, payload)
                                .with_cap(cap)
                                .with_ret(ret),
                        );
                    }
                    if !granted {
                        return Err(Trap::CapDenied(cap.to_string()));
                    }
                    return Ok(Some(Value::Unit));
                }
                if target == "task.sleep" {
                    // Driver-owned primitive (D-104 phase 2): register the
                    // duration for the poll loop; the following cut advances
                    // the virtual clock by it. The call-plan cursor still
                    // advances exactly once, as on every other Call.
                    self.cursor += 1;
                    if let Some((a, _)) = args.first() {
                        if let Value::Int(ns) = self.value(*a)? {
                            self.pending_sleep_ns = Some(ns.max(0) as u64);
                        }
                    }
                    return Ok(Some(Value::Unit));
                }
                if target.starts_with("chan.") {
                    // Driver-owned channel primitives (D-104 phase 2): the
                    // call-plan cursor still advances exactly once.
                    self.cursor += 1;
                    let mut vals = Vec::with_capacity(args.len());
                    for (a, _) in args {
                        vals.push(self.value(*a)?);
                    }
                    return Ok(Some(self.chan_call(target, &vals)?));
                }
                if target.starts_with("net.") {
                    // Driver-owned fake-reactor primitives (REACTOR.md
                    // §7, R1): the call-plan cursor still advances
                    // exactly once.
                    self.cursor += 1;
                    let mut vals = Vec::with_capacity(args.len());
                    for (a, _) in args {
                        vals.push(self.value(*a)?);
                    }
                    return Ok(Some(self.net_call(target, &vals)?));
                }
                if target.starts_with("nursery.") {
                    // Driver-owned nursery primitives (D-104 phase 3):
                    // the call-plan cursor still advances exactly once.
                    self.cursor += 1;
                    let mut vals = Vec::with_capacity(args.len());
                    for (a, _) in args {
                        vals.push(self.value(*a)?);
                    }
                    return Ok(Some(self.nursery_call(target, &vals)?));
                }
                // The classification was made when the machine was built; a
                // target it could not classify is classified here, once, and
                // written back so the next call through this site is planned.
                let site = self.cursor;
                self.cursor += 1;
                let plan = match self.plans[site] {
                    CallPlan::Chain => {
                        let resolved = call_plan(target, &self.by_name);
                        self.plans[site] = resolved;
                        resolved
                    }
                    other => other,
                };
                // Arguments live on the stack up to `SMALL_ARGS`: an allocating
                // `Vec` per call was the one thing left in a call that a native
                // call does not do at all, and `fib` and `vec` make a million
                // calls each. A wider argument list keeps the heap path.
                let mut small = [Value::Unit, Value::Unit, Value::Unit, Value::Unit];
                let grown;
                let vals: &[Value] = if args.len() <= SMALL_ARGS {
                    for (i, (a, _)) in args.iter().enumerate() {
                        small[i] = self.value(*a)?;
                    }
                    &small[..args.len()]
                } else {
                    let mut v = Vec::with_capacity(args.len());
                    for (a, _) in args {
                        v.push(self.value(*a)?);
                    }
                    grown = v;
                    &grown[..]
                };
                match plan {
                    CallPlan::Vec => {
                        let executed = crate::vecbuf::execute(target, vals, self)?;
                        if let Some((index, replacement)) = executed.update {
                            let Some((operand, _)) = args.get(index) else {
                                return Err(Trap::Runtime(
                                    "vector runtime update operand is out of range".into(),
                                ));
                            };
                            self.set_slot(*operand, replacement);
                        }
                        return Ok(Some(executed.value));
                    }
                    CallPlan::Io => {
                        // §12.2: `print!`/`println!` end in exactly one write
                        // of the finished string. `fd` 1 is stdout, 2 is
                        // stderr; the capability itself is checked by the effect
                        // certificate at compile time (`eff(stdio)` + reachable
                        // `&Cap[stdio]`, E3005), and the runtime grant by
                        // `--caps` (E8002).
                        let Some(bytes) = vals.first() else {
                            return Err(Trap::Runtime("`print!` write has no string".into()));
                        };
                        let fd = vals.get(1).and_then(|v| v.as_int()).unwrap_or(1);
                        let rendered = crate::strbuf::execute(
                            "__lat_str_as_str",
                            std::slice::from_ref(bytes),
                            self,
                        )?;
                        let text = match rendered.value {
                            Value::Str(text) => text.into_bytes(),
                            Value::Bytes(bytes) => bytes,
                            // A view of the assembled text: its own bytes are
                            // what the program asked for. A byte view is refused
                            // rather than written out as text (D-01.5).
                            Value::Slice { ptr, len, text } => {
                                if !text {
                                    return Err(Trap::Runtime(
                                        "`print!` would write bytes as text".into(),
                                    ));
                                }
                                if len == 0 {
                                    Vec::new()
                                } else {
                                    self.arena.read(ptr, 0, len as usize)?.to_vec()
                                }
                            }
                            other => {
                                return Err(Trap::Runtime(format!(
                                    "`print!` cannot write {other:?}"
                                )))
                            }
                        };
                        match fd {
                            2 => self.err.extend_from_slice(&text),
                            1 => self.out.extend_from_slice(&text),
                            other => {
                                return Err(Trap::Runtime(format!(
                                    "`print!` writes to stdout or stderr, not to descriptor {other}"
                                )))
                            }
                        }
                        return Ok(None);
                    }
                    CallPlan::Str => {
                        let executed = crate::strbuf::execute(target, vals, self)?;
                        if let Some((index, replacement)) = executed.update {
                            let Some((operand, _)) = args.get(index) else {
                                return Err(Trap::Runtime(
                                    "string runtime update operand is out of range".into(),
                                ));
                            };
                            self.set_slot(*operand, replacement);
                        }
                        return Ok(Some(executed.value));
                    }
                    CallPlan::Derive => {
                        // A derived operation reads an aggregate by its fields,
                        // so the root image is taken apart here: the
                        // schema-driven materialiser inside `derive` then sees
                        // the same value shape it saw when aggregates were
                        // carried by value.
                        let mut decoded = Vec::with_capacity(args.len());
                        for (operand, ty) in args {
                            let value = self.value(*operand)?;
                            let value = match (&value, ty) {
                                (Value::Ptr(p), LirTy::Struct { name, .. })
                                    if self.has_image(ty) =>
                                {
                                    Value::Agg(self.image_values(*p, name)?)
                                }
                                _ => value,
                            };
                            decoded.push(value);
                        }
                        let vals = decoded;
                        let derived = crate::derive::execute(target, &vals, self)?;
                        if self.derive_values {
                            eprintln!("derived {target} returned {value:?}", value = derived.value);
                        }
                        if let Some((index, value)) = derived.update {
                            let Some((operand, _)) = args.get(index) else {
                                return Err(Trap::Runtime(
                                    "derived update operand is out of range".into(),
                                ));
                            };
                            self.set_slot(*operand, value);
                        }
                        return Ok(Some(derived.value));
                    }
                    CallPlan::User(index) => {
                        // A function with a compiled body runs in machine code, in a
                        // frame of its own (`docs/perf/JIT.md` §6, J5). A refusal — an
                        // aggregate parameter, a second result, a region the planner
                        // declined — is not an error: the interpreter runs it, which
                        // is what it did before this existed.
                        let out = match self.run_compiled_function(index as usize, vals)? {
                            Some(out) => out,
                            None => self.call(index as usize, vals)?,
                        };
                        for (index, value) in &out.updates {
                            let Some((operand, ty)) = args.get(*index) else {
                                continue;
                            };
                            // The exit names the final value of a `&mut`
                            // parameter; when the callee changed nothing this is
                            // the value it was given, so applying it
                            // unconditionally is safe. Filtering by the
                            // argument's LIR type would miss a receiver passed
                            // as a bare aggregate (`&mut self`), whose type
                            // carries no pointer (DEVIATIONS D-79).
                            let _ = ty;
                            self.set_slot(*operand, value.clone());
                        }
                        let return_count = out.rets.len();
                        if self.derive_values {
                            eprintln!("call {target} returned {:?}", out.rets);
                        }
                        let value = match return_count {
                            0 => Value::Unit,
                            1 => out.rets.first().cloned().unwrap_or(Value::Unit),
                            // Core calls have one SSA result even when their ABI
                            // has several returns. Preserve that aggregate
                            // instead of silently dropping every return after
                            // the first.
                            _ => Value::Agg(out.rets),
                        };
                        // Erasure may reduce a flattened multi-return call to
                        // zero or one LIR result. Its Core result is still an
                        // aggregate, so field projections must see a singleton
                        // (or empty) Agg rather than a scalar or unit value.
                        if *aggregate && return_count <= 1 {
                            Some(match value {
                                Value::Agg(_) => value,
                                Value::Unit if return_count == 0 => Value::Agg(Vec::new()),
                                other => Value::Agg(vec![other]),
                            })
                        } else {
                            Some(value)
                        }
                    }
                    // `Cap` returned above; a `Chain` that the classification
                    // above could not resolve is a program error.
                    _ => return Err(Trap::NoSuchFunction(target.clone())),
                }
            }
            // A callable value is one word: the callee's index in this
            // machine's function table (D-93 option (b)). The language never
            // reads the word, so its contents are the executor's business — what
            // both sides agree on is that a `FnPtr` is one machine word and that
            // `call_value` is the only thing that turns it into a call.
            LirInstr::FnAddr { symbol, .. } => {
                let Some(index) = self.by_name.get(symbol.as_str()) else {
                    return Err(Trap::NoSuchFunction(symbol.clone()));
                };
                Some(Value::Int(*index as i128))
            }
            LirInstr::CallValue { callee, args, rets } => {
                let Value::Int(word) = self.value(*callee)? else {
                    return Err(Trap::Runtime(
                        "call through a value: the callee is not a code word".into(),
                    ));
                };
                let index = usize::try_from(word)
                    .ok()
                    .filter(|i| *i < self.exec.len())
                    .ok_or_else(|| {
                        Trap::Runtime(format!("call through a value: no function #{word}"))
                    })?;
                let mut vals = Vec::with_capacity(args.len());
                for (a, _) in args {
                    vals.push(self.value(*a)?);
                }
                // `call` is where the arity check lives: a `FnPtr` type carries
                // its result type and nothing about its parameters, so the
                // argument count is the one thing that cannot be checked before
                // the word is known. A mismatch is a trap here, never a wrong
                // frame — which is the whole reason the native backend refuses
                // this instruction instead of emitting a call it cannot check.
                let out = self.call(index, &vals)?;
                for (arg_index, value) in &out.updates {
                    if let Some((operand, _)) = args.get(*arg_index) {
                        self.set_slot(*operand, value.clone());
                    }
                }
                // The declared arity is the instruction's; the callee returns the
                // same number, so a single declared return is a scalar and
                // anything wider keeps the aggregate the direct path builds.
                Some(match rets.len() {
                    1 if out.rets.len() == 1 => out.rets.into_iter().next().unwrap_or(Value::Unit),
                    0 => Value::Unit,
                    _ => Value::Agg(out.rets),
                })
            }
            LirInstr::Zeroize(v) => {
                let p = self.value(*v)?;
                if let Value::Ptr(p) = p {
                    self.arena.zeroize(p)?;
                }
                None
            }
            LirInstr::Reduce {
                op,
                args,
                order,
                ty,
            } => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.value(*a)?);
                }
                Some(reduce_op(op, ty, &vals, *order)?)
            }
            LirInstr::FfiCall {
                symbol,
                lib,
                cap,
                replayable,
                args,
                params,
                modes,
                rets,
                outs,
                passes,
            } => {
                // Certified bind dispatch (§7.2, D-105): marshalling in
                // `ffi_call`, the foreign call in `lattice-runtime`.
                Some(self.ffi_call(
                    symbol,
                    lib,
                    cap,
                    *replayable,
                    args,
                    params,
                    modes,
                    rets,
                    outs,
                    passes,
                )?)
            }
            LirInstr::Runtime { primitive, args } => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.value(*a)?);
                }
                if primitive == "task.sleep" {
                    // Driver-owned primitive (D-104 phase 2): register the
                    // duration; the poll loop advances the virtual clock by
                    // it when the following cut returns Pending.
                    if let Some(Value::Int(ns)) = vals.first() {
                        self.pending_sleep_ns = Some((*ns).max(0) as u64);
                    }
                    Some(Value::Unit)
                } else if primitive.starts_with("chan.") {
                    // Driver-owned channel primitives (D-104 phase 2).
                    Some(self.chan_call(primitive, &vals)?)
                } else if primitive.starts_with("nursery.") {
                    // Driver-owned nursery primitives (D-104 phase 3).
                    Some(self.nursery_call(primitive, &vals)?)
                } else {
                    Some(self.runtime.call(primitive, &vals)?)
                }
            }
            LirInstr::FoldBegin { decay, state_slots } => {
                // The decay is a proof obligation discharged at compile time; the
                // VM only records that the fold started.
                let _ = (decay, state_slots);
                None
            }
            LirInstr::FoldNext { state_slots } => {
                let _ = state_slots;
                None
            }
            LirInstr::ParJoin { lanes } => {
                // Void joins are scheduling markers too.
                record_par_schedule(&self.trace, *lanes);
                None
            }
            LirInstr::ValuedParJoin { lanes, args, .. } => {
                let mut vals = Vec::with_capacity(args.len());
                for a in args {
                    vals.push(self.value(*a)?);
                }
                record_par_schedule(&self.trace, *lanes);
                if *lanes == 1 {
                    if vals.is_empty() {
                        Some(Value::Unit)
                    } else {
                        vals.first().cloned()
                    }
                } else {
                    Some(Value::Agg(vals))
                }
            }
        })
    }

    /// Compile (once) and run the machine-code form of one chain region.
    ///
    /// `Ok(None)` means the generator refused this region — it has a shift, or an
    /// edge the code unit cannot express — and the interpreted chain runs it
    /// instead. The compiled path is otherwise the same contract as the
    /// interpreted one: seed the register file from the slots, run, then put the
    /// frame back the way the interpreter would have left it and let
    /// `bind_region_from` do the edge.
    /// A lane of the register file as the `Value` the interpreter would hold for
    /// it. A pointer lane is an arena offset, not an integer: turning it into an
    /// `Int` would make a vector handle stop being a handle the moment the region
    /// leaves.
    fn lane(plan: &crate::fast::FastPlan, id: u32, lane: u64) -> Value {
        let kind = plan
            .kinds
            .binary_search_by_key(&id, |(id, _)| *id)
            .ok()
            .map(|at| plan.kinds[at].1);
        match kind {
            Some(crate::fast::Lane::Ptr) => Value::Ptr(lane as u32),
            Some(crate::fast::Lane::Bool) => Value::Bool(lane != 0),
            Some(crate::fast::Lane::Unit) => Value::Unit,
            _ => Value::Int(i128::from(lane)),
        }
    }

    /// The callback generated code reaches for a `Call`: run the interpreter's own
    /// arm for the instruction the site names.
    ///
    /// This is the whole of J3, and it is deliberately not a second call path: the
    /// compiled region publishes the arguments into their slots (where the
    /// interpreter keeps them), hands over the site's ordinal, and gets back
    /// whatever that instruction answers. A user function, a runtime primitive and
    /// a capability check therefore keep exactly the semantics they had — the same
    /// frame, the same traps, the same effects, the same step counter.
    ///
    /// The ordinal matters: `Machine::cursor` is the interpreter's call-site
    /// position, a region entry resets it to the region's base, and each executed
    /// call takes the next slot of the plan cache. Setting it here is what keeps a
    /// compiled region's call from reading another site's cached plan — which it
    /// did, once, and the trap it produced named a string primitive that the
    /// program never called.
    /// Publish the arena's address for inline element reads.
    ///
    /// `JitState::arena`/`arena_last` are what `Op::VecAt` loads through, and the
    /// arena's buffer moves when it grows — which a callback may do (`push`
    /// allocates the block, and the growth chain reallocates). So the VM rewrites
    /// them before every run and after every call back into the interpreter; the
    /// emitted code re-reads the address at each element instead of holding it in
    /// a register across a call, which is what makes the refresh sufficient.
    fn sync_arena(&self, state: &mut lattice_jit::JitState) {
        let base = self.arena.data.as_ptr() as usize;
        state.arena = base;
        // The last address a lane may start at. A read that misses it does not
        // mean the program is wrong — it means the handle is not a live vector —
        // and the stub re-answers through the runtime, which traps as the
        // interpreter does.
        state.arena_last =
            (base + self.arena.data.len()).saturating_sub(crate::vecbuf::LANE_BYTES as usize);
    }

    fn jit_call(
        &mut self,
        index: usize,
        region_id: u32,
        sites: &[usize],
        state: &mut lattice_jit::JitState,
        token: u32,
    ) -> u64 {
        self.steps = state.steps;
        self.budget = state.budget;
        // The interpreter is about to run, and it may enter a compiled body of its
        // own: that body takes the next frame of the pool, so the bump and the
        // depth travel in and back out.
        self.jit_frame_next = state.frame_cur;
        self.depth = state.depth as usize;
        let Some(slot) = self.region_of(index, region_id) else {
            self.jit_pending = Some(Trap::Unsupported(format!(
                "a compiled region called from region {region_id}, which is not there"
            )));
            return 1;
        };
        let Some(at) = sites.get(token as usize).copied() else {
            self.jit_pending = Some(Trap::Unsupported(
                "a compiled region called a site its plan does not have".into(),
            ));
            return 1;
        };
        self.cursor = slot.plans as usize + token as usize;
        // The instruction is borrowed from the program, whose regions outlive the
        // machine (`&'p`): no clone, and in particular no `Vec` of arguments built
        // per call, which is what a cloned `LirInstr::Call` would cost.
        let Some(instruction) = slot.region.instrs.get(at) else {
            self.jit_pending = Some(Trap::Unsupported(
                "a compiled region called an instruction that is not there".into(),
            ));
            return 1;
        };
        // The vector builtins are what a walk calls per node per vector, and the
        // generic path below charges each of them a `Vec` of arguments, a string
        // dispatch and a `Value` round trip for a site that is already known: the
        // instruction names the builtin and its arguments are lanes in the
        // register file. Answer the two that a loop calls (`len`, `at`) straight
        // from those lanes, through the same functions the interpreter's arms use
        // — one bound, one trap, not two.
        if let LirInstr::Call { target, args, .. } = instruction {
            let arg = |at: usize| state.regs.get(args[at].0 as usize).copied().unwrap_or(0);
            let answer = match (target.as_str(), args.len()) {
                ("__lat_vec_at", 2) => Some(crate::vecbuf::element_at(
                    self,
                    arg(0) as u32,
                    arg(1) as i128,
                )),
                ("__lat_vec_len", 1) => Some(crate::vecbuf::element_len(self, arg(0) as u32)),
                _ => None,
            };
            if let Some(answer) = answer {
                self.cursor = slot.plans as usize + token as usize;
                return match answer {
                    Ok(Value::Int(i)) => {
                        state.value = i as u64;
                        0
                    }
                    Ok(other) => {
                        self.jit_pending = Some(Trap::Unsupported(format!(
                            "a compiled vector read answered `{other:?}`"
                        )));
                        1
                    }
                    Err(trap) => {
                        self.jit_pending = Some(trap);
                        1
                    }
                };
            }
        }
        if let LirInstr::Call { args, .. } = instruction {
            // The compiled region keeps its values in the register file, which is
            // this crate's slot area for the run; the interpreter's call arm reads
            // the frame. Publishing the arguments here is the join between the two,
            // and it is the same place the values already are — the code wrote them
            // into their lanes on the way out.
            for (arg, ty) in args {
                let lane = state.regs.get(*arg as usize).copied().unwrap_or(0);
                let value = match ty {
                    lattice_lir::lir::LirTy::Ptr { .. } => Value::Ptr(lane as u32),
                    lattice_lir::lir::LirTy::Bool => Value::Bool(lane != 0),
                    lattice_lir::lir::LirTy::Unit => Value::Unit,
                    _ => Value::Int(i128::from(lane)),
                };
                self.set_slot(*arg, value);
            }
        }
        let answer = self.exec(instruction);
        state.steps = self.steps;
        state.frame_cur = self.jit_frame_next;
        state.depth = self.depth as u64;
        // Which instruction this is decides whether the answer has a lane to go
        // to: a `Call` with `rets: []` answers `()`, and the region emitted no
        // store for it (`lattice_jit::NO_VALUE`).
        let void = self
            .exec
            .get(index)
            .and_then(|f| f.region(region_id as lattice_ast::core::RegionId))
            .and_then(|lir| {
                let at = *sites.get(token as usize)?;
                lir.instrs.get(at)
            })
            .is_some_and(|ins| matches!(ins, LirInstr::Call { rets, .. } if rets.is_empty()));
        match answer {
            // A trap comes first: a call that answers `()` still traps, and the
            // trap is the whole answer then.
            Err(trap) => {
                self.jit_pending = Some(trap);
                1
            }
            // A call that answers `()` — `Vec::push` and the other runtime
            // primitives with no result — publishes nothing: the region emitted
            // no store for it (`lattice_jit::NO_VALUE`). The instruction itself
            // still ran above, so its effects, its step charge and its traps are
            // the interpreter's; what it answers is simply not read.
            _ if void => {
                state.value = 0;
                0
            }
            Ok(Some(Value::Int(value))) => {
                state.value = value as u64;
                0
            }
            Ok(_) => {
                self.jit_pending = Some(Trap::Unsupported(
                    "a compiled call did not answer a `u64`".into(),
                ));
                1
            }
        }
    }

    /// The instruction a call site names, checked once, when the region is
    /// compiled: it has to be the `Call` the plan recorded, or the callback would
    /// run something else.
    fn resolve_calls(
        &self,
        region: lattice_jit::Region,
        index: usize,
        id: u32,
        plan: &crate::fast::FastPlan,
    ) -> Option<lattice_jit::Region> {
        if plan.calls.is_empty() {
            return Some(region);
        }
        let lir = self
            .exec
            .get(index)?
            .region(id as lattice_ast::core::RegionId)?;
        for at in &plan.calls {
            match lir.instrs.get(*at) {
                Some(LirInstr::Call { .. }) => {}
                _ => return None,
            }
        }
        Some(region)
    }

    /// The body compiled for a region: the whole strongly connected component the
    /// region belongs to (`fast.rs`), so a loop spread over several regions runs in
    /// one buffer. `None` when a member is not planned or cannot be handed a call,
    /// in which case the region is interpreted.
    fn chain_regions(&mut self, index: usize, region_id: u32) -> Option<Vec<lattice_jit::Region>> {
        let ids: Vec<u32> = self
            .fast_cycles
            .get(index)?
            .get(region_id as usize)?
            .clone();
        if ids.is_empty() {
            return None;
        }
        let mut regions: Vec<lattice_jit::Region> = Vec::with_capacity(ids.len());
        for id in &ids {
            let plan = self.fast.get(index)?.get(*id as usize)?.clone()?;
            let region = plan.jit_region(*id)?;
            regions.push(self.resolve_calls(region, index, *id, &plan)?);
        }
        // A call this body makes stays in machine code when its callee can be
        // entered with lanes, which is the whole of what J5 adds to a loop body.
        self.bind_machine_calls(index, &mut regions);
        Some(regions)
    }

    /// The lane a value id of this body leaves the region file as, found in the
    /// plans of the body's regions. `None` when no member names it, which would
    /// mean the body wrote a slot for a value it has no type for.
    fn body_lane(
        members: &[Option<Rc<crate::fast::FastPlan>>],
        id: u32,
    ) -> Option<crate::fast::Lane> {
        members
            .iter()
            .flatten()
            .find_map(|plan| plan.kinds.iter().find(|(at, _)| *at == id).map(|(_, l)| *l))
    }

    /// Make sure the frame pool and the entry table exist.
    ///
    /// Both are fixed for the life of the machine: the emitted code holds their
    /// addresses (`JitState::frame_base`, `JitState::entries`), so a reallocation
    /// during a run would be a dangling pointer inside machine code rather than a
    /// Rust error.
    fn ensure_frames(&mut self) {
        if self.jit_frames.is_empty() {
            self.jit_frames = std::iter::repeat_with(lattice_jit::JitState::default)
                .take(MAX_DEPTH)
                .collect();
            self.jit_entries = vec![0usize; MAX_DEPTH];
            self.jit_frame_next = 0;
        }
        if self.jit_fn.len() < self.exec.len() {
            self.jit_fn.resize(self.exec.len(), None);
        }
        if self.jit_busy.len() < self.exec.len() {
            self.jit_busy.resize(self.exec.len(), false);
        }
        if self.jit_fn_work.len() < self.exec.len() {
            self.jit_fn_work.resize(self.exec.len(), 0);
        }
        if self.jit_fn_size.len() < self.exec.len() {
            self.jit_fn_size.resize(self.exec.len(), 0);
        }
    }

    /// The compiled body of a function: every region of it, entry first.
    ///
    /// `None` is a refusal, and it is remembered (`jit_fn`), so a function whose
    /// shape this cannot express is asked once, not once per call. The refusal is
    /// not a failure: the interpreter runs it, which is what it did before J5.
    fn compile_function(&mut self, fn_at: usize) -> Option<Rc<lattice_jit::Program>> {
        let f = *self.exec.get(fn_at)?;
        let plans = self.fast.get(fn_at)?;
        // Lane in, lane out: a parameter that is an aggregate has no lane to be
        // written into, and a second result has no lane to come back in.
        if f.params.len() > lattice_jit::CALL_ARGS {
            return None;
        }
        // The body: the entry region first (the frame starts there), then the
        // rest of the function. `compile_chain` refuses a set that is not a
        // closed body, so a region the planner declined refuses the function.
        let mut ids: Vec<u32> = vec![f.entry];
        for r in &f.regions {
            if r.id != f.entry {
                ids.push(r.id);
            }
        }
        let mut regions = Vec::with_capacity(ids.len());
        for id in ids {
            let plan = plans.get(id as usize).and_then(Option::as_ref)?;
            regions.push(plan.jit_region(id)?);
        }
        self.ensure_frames();
        if let Some(busy) = self.jit_busy.get_mut(fn_at) {
            *busy = true;
        }
        self.bind_machine_calls(fn_at, &mut regions);
        // A body that calls back — a `Call` this machine could not bind to a
        // callee, a `push`, a `set` — reads and writes the *interpreter's* slots,
        // and a machine frame is not an interpreter frame. Such a function stays
        // in the interpreter, which is what ran it before J5. A chain body is
        // where a callback is safe (it runs in the caller's own interpreter
        // frame), and that path is not this one.
        let pure = regions.iter().all(|region| {
            region.ops.iter().all(|op| {
                !matches!(
                    op,
                    lattice_jit::Op::Call { .. }
                        | lattice_jit::Op::VecPush { .. }
                        | lattice_jit::Op::VecSet { .. }
                )
            })
        });
        if !pure {
            return None;
        }
        let program = lattice_jit::compile_cached_chain(&regions);
        if let Some(busy) = self.jit_busy.get_mut(fn_at) {
            *busy = false;
        }
        let program = program?;
        if let Some(row) = self.jit_entries.get_mut(fn_at) {
            *row = program.entry();
        }
        Some(program)
    }

    /// What a machine-code call needs from a function: lane parameters, one
    /// return region, one lane result.
    ///
    /// A function with two return regions has two lands for its result, and then
    /// the caller would have to know which one ran. Refusing that is cheaper than
    /// a convention nobody can check; the call goes back through the interpreter,
    /// which knows which region returned.
    fn machine_callable(&self, fn_at: usize) -> Option<(Vec<u32>, u32)> {
        let f = self.exec.get(fn_at)?;
        if f.params.len() > lattice_jit::CALL_ARGS {
            return None;
        }
        if !f.params.iter().all(|(_, ty)| lane_ty(ty)) {
            return None;
        }
        let plans = self.fast.get(fn_at)?;
        let mut ret = None;
        for r in &f.regions {
            let plan = plans.get(r.id as usize).and_then(Option::as_ref)?;
            if let crate::fast::FastTerm::Ret { rets, writebacks } = &plan.term {
                if !writebacks.is_empty() || rets.len() > 1 {
                    return None;
                }
                if ret.is_some() {
                    return None;
                }
                ret = Some(*rets.first()?);
            }
        }
        Some((f.params.iter().map(|(v, _)| *v).collect(), ret?))
    }

    /// Turn every call site in a compiled body that can stay in machine code into
    /// an [`lattice_jit::Op::FnCall`].
    ///
    /// A site stays only when the callee is a function this machine can enter with
    /// lanes and leave with one lane, and whose own body compiles — or is the
    /// body being compiled right now (a recursive call, whose entry row is filled
    /// when this function finishes). Everything else stays an `Op::Call` and goes
    /// back through the interpreter, which is what it did before J5.
    fn bind_machine_calls(&mut self, fn_at: usize, regions: &mut [lattice_jit::Region]) {
        let Some(plans) = self.fast.get(fn_at).cloned() else {
            return;
        };
        let Some(f) = self.exec.get(fn_at).copied() else {
            return;
        };
        let mut sites: Vec<(usize, usize, lattice_jit::Op)> = Vec::new();
        for (at, jr) in regions.iter().enumerate() {
            // By id, not by position: a chain body is a list of cycle members in
            // the order the cycle walks them, which is not the function's order.
            let Some(region) = f.regions.iter().find(|r| r.id == jr.id) else {
                continue;
            };
            let Some(plan) = plans.get(jr.id as usize).and_then(Option::clone) else {
                continue;
            };
            for (i, op) in jr.ops.iter().enumerate() {
                let lattice_jit::Op::Call {
                    dst,
                    token,
                    argc,
                    args,
                } = *op
                else {
                    continue;
                };
                let Some(site) = plan.calls.get(token as usize).copied() else {
                    continue;
                };
                let Some(lattice_lir::lir::LirInstr::Call { target, .. }) = region.instrs.get(site)
                else {
                    continue;
                };
                let Some(&callee) = self.by_name.get(target.as_str()) else {
                    continue;
                };
                let Some((params, ret)) = self.machine_callable(callee) else {
                    continue;
                };
                // The entry row has to be filled before this body runs. A callee
                // that compiles is compiled now; one that is being compiled higher
                // up the stack fills its own row when it finishes.
                let compiling = self.jit_busy.get(callee).copied().unwrap_or(false);
                if !compiling {
                    if matches!(self.jit_fn.get(callee), None | Some(None)) {
                        let compiled = self.compile_function(callee);
                        if let Some(slot) = self.jit_fn.get_mut(callee) {
                            *slot = Some(compiled);
                        }
                    }
                    if !matches!(self.jit_fn.get(callee), Some(Some(_))) {
                        continue;
                    }
                }
                let mut lanes = [0u32; lattice_jit::CALL_ARGS];
                lanes[..params.len()].copy_from_slice(&params);
                sites.push((
                    at,
                    i,
                    lattice_jit::Op::FnCall {
                        dst,
                        callee: callee as u32,
                        argc,
                        args,
                        params: lanes,
                        ret,
                        body: callee as u32,
                    },
                ));
            }
        }
        for (at, i, op) in sites {
            if let Some(region) = regions.get_mut(at) {
                region.ops[i] = op;
            }
        }
    }

    /// Run one call in machine code, or say that it is not a call this can take.
    ///
    /// The frame is a whole `JitState` out of the pool: the callee's lanes are its
    /// own, its step count starts where the caller's is, and its depth is the
    /// interpreter's depth plus this call. `Ok(None)` means "interpret it" — the
    /// same answer the planner gives an operation it has no template for, and the
    /// answer is remembered, so a refused shape is asked once.
    fn run_compiled_function(
        &mut self,
        fn_at: usize,
        args: &[Value],
    ) -> Result<Option<RunOutcome>, Trap> {
        if !self.jit_on || self.stats.is_some() || self.trace_vm {
            return Ok(None);
        }
        if args.len() > lattice_jit::CALL_ARGS {
            return Ok(None);
        }
        let Some(f) = self.exec.get(fn_at).copied() else {
            return Ok(None);
        };
        if f.params.len() != args.len() {
            return Ok(None);
        }
        // A lane in: an aggregate parameter has no lane to be written into, and
        // an `&mut` write-back has no frame to travel back through.
        let mut lanes = [0u64; lattice_jit::CALL_ARGS];
        for (i, (value, (_, ty))) in args.iter().zip(&f.params).enumerate() {
            if !lane_ty(ty) {
                return Ok(None);
            }
            lanes[i] = match value {
                Value::Int(v) => *v as u64,
                Value::Ptr(p) => u64::from(*p),
                Value::Bool(b) => u64::from(*b),
                Value::Unit => 0,
                _ => return Ok(None),
            };
        }
        self.ensure_frames();
        // Smart tier-up: bank one static body per interpreted call; compile
        // only past the breakeven threshold (see `tier_threshold`). The slot
        // stays `None` (undecided) while deferring - `Some(None)` still means
        // "refused, do not try again".
        if self.jit_smart && matches!(self.jit_fn.get(fn_at), Some(None)) {
            let size = self.jit_fn_instrs(fn_at);
            let banked = {
                let work = &mut self.jit_fn_work[fn_at];
                *work = work.saturating_add(size);
                *work
            };
            // Depth is also evidence, and a bound: interpreted frames are
            // Rust frames (D-102), so a deep recursion must not spend its
            // first hundreds of levels on the host stack waiting to tier
            // up. At depth 32 the function compiles regardless of the bank -
            // thirty-two nested calls are not a one-shot region by any
            // measure, and 32 interpreted frames fit any stack this machine
            // runs on (a debug test thread's 2 Mi included), which is the
            // property the bound exists to keep.
            if banked < tier_threshold(size) && self.depth < 32 {
                if let Some(stats) = &mut self.jit_stats {
                    stats.tier_deferred += 1;
                }
                return Ok(None);
            }
            if let Some(stats) = &mut self.jit_stats {
                stats.tier_compiled += 1;
            }
        }
        if matches!(self.jit_fn.get(fn_at), None | Some(None)) {
            let compiled = self.compile_function(fn_at);
            if let Some(slot) = self.jit_fn.get_mut(fn_at) {
                *slot = Some(compiled);
            }
        }
        let Some(program) = self
            .jit_fn
            .get(fn_at)
            .and_then(|slot| slot.as_ref())
            .and_then(|program| program.as_ref())
            .cloned()
        else {
            return Ok(None);
        };
        if self.depth >= MAX_DEPTH {
            return Err(Trap::CallDepth);
        }
        let idx = self.jit_frame_next / lattice_jit::FRAME_BYTES;
        if idx >= self.jit_frames.len() {
            return Ok(None);
        }
        let mut frame = std::mem::take(&mut self.jit_frames[idx]);
        frame.steps = self.steps;
        frame.budget = self.budget;
        frame.depth = self.depth as u64 + 1;
        frame.depth_limit = MAX_DEPTH as u64;
        frame.frame_base = self.jit_frames.as_ptr() as usize;
        frame.frame_cap = self.jit_frames.len() * lattice_jit::FRAME_BYTES;
        frame.frame_cur = self.jit_frame_next + lattice_jit::FRAME_BYTES;
        frame.entries = self.jit_entries.as_mut_ptr() as usize;
        frame.body = fn_at as u64;
        frame.from = u64::from(f.entry);
        frame.child = lattice_jit::NO_CHILD;
        frame.exit = 0;
        frame.trap = 0;
        frame.value = 0;
        // The arguments go where the function's own parameters live — the same
        // lanes the interpreter's frame would have bound them to, which is what
        // makes `regs[id]` mean one thing in both executors. A region parameter
        // that is a copy of one is filled by the edge inside the body.
        for (i, (param, _)) in f.params.iter().enumerate() {
            frame.regs[*param as usize] = lanes[i];
        }
        // The interpreter's own frame unwinds the same way: the callee's region
        // entries set the cursor for themselves, and this one comes back.
        let resume = self.cursor;
        let before = frame.steps;
        // The body's own `Call`s are still the interpreter's business: a call this
        // planner could not compile is a callback, exactly as it is in a chain
        // body, and the callee runs in the same frame model either way. (A call
        // that *is* compiled becomes an `Op::FnCall` and never comes back here.)
        let plans: Vec<Option<Rc<crate::fast::FastPlan>>> =
            self.fast.get(fn_at).cloned().unwrap_or_default();
        self.depth += 1;
        let exit = {
            let machine = &mut *self;
            let plans = &plans;
            let mut call = |state: &mut lattice_jit::JitState, token: u32| -> u64 {
                let from = state.from as u32;
                let sites: &[usize] = plans
                    .get(from as usize)
                    .and_then(|p| p.as_ref())
                    .map(|p| &p.calls[..])
                    .unwrap_or(&[]);
                let answer = machine.jit_call(fn_at, from, sites, state, token);
                machine.sync_arena(state);
                answer
            };
            program.run_with(&mut frame, &mut call)
        };
        self.depth -= 1;
        self.cursor = resume;
        self.steps = frame.steps;
        self.budget = frame.budget;
        if let Some(stats) = &mut self.jit_stats {
            stats.entries += 1;
            stats.steps += frame.steps - before;
            match exit {
                lattice_jit::EXIT_RETURN => stats.returns += 1,
                lattice_jit::EXIT_TRAP => stats.traps += 1,
                lattice_jit::EXIT_EDGE => stats.edges += 1,
                _ => {}
            }
        }
        std::mem::swap(&mut self.jit_frames[idx], &mut frame);
        match exit {
            lattice_jit::EXIT_RETURN => {
                // The plan of the region that returned, not of the region the frame
                // was entered through: a body is several regions, and a return is
                // one of them.
                let frame = &self.jit_frames[idx];
                let Some(plan) = plans.get(frame.from as usize).and_then(Option::clone) else {
                    return Err(Trap::Unsupported(
                        "a compiled function left a region its plan does not hold".into(),
                    ));
                };
                let crate::fast::FastTerm::Ret { rets, writebacks } = &plan.term else {
                    return Err(Trap::Unsupported(
                        "a compiled function returned without a return".into(),
                    ));
                };
                let mut values = Vec::with_capacity(rets.len());
                for v in rets {
                    values.push(Self::lane(&plan, *v, frame.regs[*v as usize]));
                }
                let mut updates = Vec::with_capacity(writebacks.len());
                for (i, v) in writebacks {
                    updates.push((*i as usize, Self::lane(&plan, *v, frame.regs[*v as usize])));
                }
                Ok(Some(RunOutcome {
                    rets: values,
                    updates,
                    steps: self.steps,
                    zeroized: 0,
                    pending: None,
                    yielded: Vec::new(),
                }))
            }
            other => Err(self.trap_of_exit(other, Some(idx))),
        }
    }

    /// The trap an exit reports, rebuilt from the frame that reported it.
    ///
    /// `Some(idx)` names a pooled frame; `None` is the machine's own state. The
    /// operands live in the *innermost* frame — a trap unwinds every frame above
    /// it — so `child` is followed first, and `body`/`from` say which function's
    /// plan names the operation that trapped. Without `body` a region id would
    /// name a plan that may belong to another function.
    fn trap_of_exit(&mut self, exit: u32, frame: Option<usize>) -> Trap {
        let root = (*self.jit_state).clone();
        let outer = match frame {
            Some(idx) => self
                .jit_frames
                .get(idx)
                .cloned()
                .unwrap_or_else(|| root.clone()),
            None => root,
        };
        let inner = if outer.child == lattice_jit::NO_CHILD {
            outer.clone()
        } else {
            self.jit_frames
                .get(outer.child / lattice_jit::FRAME_BYTES)
                .cloned()
                .unwrap_or_else(|| outer.clone())
        };
        let plan = self
            .fast
            .get(outer.body as usize)
            .and_then(|plans| plans.get(outer.from as usize))
            .and_then(Option::clone);
        if exit != lattice_jit::EXIT_TRAP {
            return Trap::Unsupported(format!("a compiled body reported exit {exit}"));
        }
        match outer.trap {
            lattice_jit::TRAP_BUDGET => Trap::Budget,
            lattice_jit::TRAP_CALL => self.jit_pending.take().unwrap_or_else(|| {
                Trap::Unsupported("a compiled call trapped without a trap".into())
            }),
            lattice_jit::TRAP_DEPTH => Trap::CallDepth,
            lattice_jit::TRAP_DIV_ZERO => Trap::DivisionByZero,
            lattice_jit::TRAP_VEC_RANGE => {
                if let Some(plan) = &plan {
                    let at = outer.value as usize;
                    if let Some(crate::fast::FastOp::VecAt { vec, index, .. }) = plan.ops.get(at) {
                        let handle = inner.regs[*vec as usize] as u32;
                        let i = i128::from(inner.regs[*index as usize]);
                        return match crate::vecbuf::element_at(self, handle, i) {
                            Ok(_) => Trap::Unsupported(
                                "a compiled element read failed its bound but the runtime answered"
                                    .into(),
                            ),
                            Err(trap) => trap,
                        };
                    }
                }
                Trap::Unsupported("a compiled element read failed its bound".into())
            }
            lattice_jit::TRAP_OVERFLOW => {
                if let Some(plan) = &plan {
                    let at = outer.value as usize;
                    let answer = match plan.ops.get(at) {
                        Some(crate::fast::FastOp::BinK { a, k, kind, .. }) => {
                            crate::machine::fast_int(*kind, inner.regs[*a as usize], *k)
                        }
                        Some(crate::fast::FastOp::Bin { a, b, kind, .. }) => {
                            crate::machine::fast_int(
                                *kind,
                                inner.regs[*a as usize],
                                inner.regs[*b as usize],
                            )
                        }
                        _ => Ok(0),
                    };
                    return match answer {
                        Err(trap) => trap,
                        Ok(_) => {
                            Trap::Unsupported("a compiled guard fired without an operation".into())
                        }
                    };
                }
                Trap::Unsupported("a compiled guard fired without an operation".into())
            }
            other => Trap::Unsupported(format!("a compiled region reported trap {other}")),
        }
    }

    /// Bank interpreted steps toward a region chain's tier-up threshold.
    fn add_region_work(&mut self, index: usize, region_id: u32, steps: u64) {
        if steps == 0 {
            return;
        }
        if let Some(row) = self.jit_region_work.get_mut(index) {
            if let Some(work) = row.get_mut(region_id as usize) {
                *work = work.saturating_add(steps);
            }
        }
    }

    /// Banked interpreted steps for a region chain (smart tier-up).
    fn region_work(&self, index: usize, region_id: u32) -> u64 {
        self.jit_region_work
            .get(index)
            .and_then(|row| row.get(region_id as usize))
            .copied()
            .unwrap_or(0)
    }

    /// Static instruction total of a function - the unit its tier-up work is
    /// banked in, one banking per interpreted call.
    fn jit_fn_instrs(&mut self, fn_at: usize) -> u64 {
        if let Some(&size) = self.jit_fn_size.get(fn_at) {
            if size != 0 {
                return size;
            }
        }
        let total: u64 = self
            .exec
            .get(fn_at)
            .map(|f| f.regions.iter().map(|r| r.instrs.len() as u64).sum())
            .unwrap_or(0)
            .max(1);
        if let Some(slot) = self.jit_fn_size.get_mut(fn_at) {
            *slot = total;
        }
        total
    }

    fn try_jit(
        &mut self,
        index: usize,
        region_id: u32,
        plan: &crate::fast::FastPlan,
    ) -> Result<Option<FastExit>, Trap> {
        let slot = match self
            .jit
            .get(index)
            .and_then(|regions| regions.get(region_id as usize))
        {
            Some(Some(Some(program))) => program.clone(),
            Some(Some(None)) => return Ok(None),
            _ => {
                // Smart tier-up (default): interpretation banks steps; only
                // past `tier_threshold` is this region worth compiling. A
                // plan with calls never reaches the interpreted chain, so
                // its entries bank the static estimate instead.
                if self.jit_smart {
                    let instrs = plan.ops.len() as u64;
                    let mut banked = self.region_work(index, region_id);
                    if !plan.calls.is_empty() {
                        banked += instrs + 1;
                        self.add_region_work(index, region_id, instrs + 1);
                    }
                    if banked < tier_threshold(instrs) {
                        if let Some(stats) = &mut self.jit_stats {
                            stats.tier_deferred += 1;
                        }
                        return Ok(None);
                    }
                    if let Some(stats) = &mut self.jit_stats {
                        stats.tier_compiled += 1;
                    }
                }
                // First time through: compile, or remember the refusal.
                // `compile_cached` remembers the answer (including a refusal)
                // for this thread, so a program that runs the same region from a
                // second `Machine` — `lat test` does that once per suite — does
                // not encode the same bytes twice (J4).
                let compiled = self
                    .chain_regions(index, region_id)
                    .and_then(|regions| lattice_jit::compile_cached_chain(&regions));
                if let Some(regions) = self.jit.get_mut(index) {
                    if let Some(entry) = regions.get_mut(region_id as usize) {
                        *entry = Some(compiled.clone());
                    }
                }
                match compiled {
                    Some(program) => program,
                    None => {
                        if let Some(stats) = &mut self.jit_stats {
                            let why = plan
                                .jit_region(region_id)
                                .map_or("the plan has no region", |_| "compile refused");
                            *stats.refusals.entry(why.to_string()).or_insert(0) += 1;
                        }
                        return Ok(None);
                    }
                }
            }
        };
        // The register file starts with what the interpreter would have had in
        // slots: the `u64` function parameters, then this region's parameters.
        for &p in self
            .fast_params
            .get(index)
            .map(Vec::as_slice)
            .unwrap_or(&[])
        {
            match self.get_slot(p)? {
                Value::Int(i) => self.jit_state.regs[p as usize] = *i as u64,
                Value::Ptr(a) => self.jit_state.regs[p as usize] = u64::from(*a),
                Value::Bool(b) => self.jit_state.regs[p as usize] = u64::from(*b),
                Value::Unit => self.jit_state.regs[p as usize] = 0,
                _ => return Ok(None),
            }
        }
        for &param in &plan.params {
            match self.get_slot(param)? {
                Value::Int(i) => self.jit_state.regs[param as usize] = *i as u64,
                Value::Ptr(a) => self.jit_state.regs[param as usize] = u64::from(*a),
                Value::Bool(b) => self.jit_state.regs[param as usize] = u64::from(*b),
                Value::Unit => self.jit_state.regs[param as usize] = 0,
                _ => return Ok(None),
            }
        }
        // The state is moved out of `self` for the duration of the run: the
        // callback below needs `&mut self`, and holding a borrow of
        // `self.jit_state` across it would be two mutable borrows of one object.
        self.ensure_frames();
        let mut state = std::mem::take(&mut *self.jit_state);
        state.steps = self.steps;
        state.budget = self.budget;
        // Everything a call inside this body needs: the pool it takes frames from,
        // the table it calls through, and the depth it is allowed to reach.
        state.frame_base = self.jit_frames.as_ptr() as usize;
        state.frame_cap = self.jit_frames.len() * lattice_jit::FRAME_BYTES;
        state.frame_cur = 0;
        state.entries = self.jit_entries.as_mut_ptr() as usize;
        state.depth = self.depth as u64;
        state.depth_limit = MAX_DEPTH as u64;
        state.body = index as u64;
        state.child = lattice_jit::NO_CHILD;
        self.jit_frame_next = 0;
        state.target = 0;
        state.trap = 0;
        state.value = 0;
        self.sync_arena(&mut state);
        // The plans of the body's regions: an exit — a return, an edge, a trap, a
        // call — belongs to the region that took it, and `JitState::from` names it.
        let members: Vec<Option<Rc<crate::fast::FastPlan>>> = match self.fast_cycles.get(index) {
            Some(cycles) => match cycles.get(region_id as usize) {
                Some(ids) if !ids.is_empty() => {
                    let plans = &self.fast[index];
                    let mut table: Vec<Option<Rc<crate::fast::FastPlan>>> = vec![None; plans.len()];
                    for id in ids {
                        table[*id as usize] = plans[*id as usize].clone();
                    }
                    table
                }
                _ => Vec::new(),
            },
            None => Vec::new(),
        };
        let before = state.steps;
        let exit = {
            let machine = &mut *self;
            let members = &members;
            let mut call = |state: &mut lattice_jit::JitState, token: u32| -> u64 {
                let from = state.from as u32;
                let sites: &[usize] = members
                    .get(from as usize)
                    .and_then(|p| p.as_ref())
                    .map(|p| &p.calls[..])
                    .unwrap_or(&[]);
                let answer = machine.jit_call(index, from, sites, state, token);
                // The callback ran in the interpreter, so it may have grown the
                // arena — `push` does, and a growth moves the buffer. Every
                // inline element read re-reads the address from the state, so
                // refreshing it here is what keeps the next load honest.
                machine.sync_arena(state);
                answer
            };
            slot.run_with(&mut state, &mut call)
        };
        let steps_after = state.steps;
        let from = state.from as u32;
        self.depth = state.depth as usize;
        self.jit_frame_next = state.frame_cur;
        *self.jit_state = state;
        self.steps = steps_after;
        if let Some(stats) = &mut self.jit_stats {
            stats.entries += 1;
            stats.steps += steps_after - before;
            match exit {
                lattice_jit::EXIT_EDGE => stats.edges += 1,
                lattice_jit::EXIT_RETURN => stats.returns += 1,
                lattice_jit::EXIT_TRAP => stats.traps += 1,
                _ => {}
            }
        }
        // A trap that came out of a compiled call names the *callee's* region in
        // `from`, which this body does not hold — so it is answered from the frame
        // it came out of before any plan of this body is asked for. `trap_of_exit`
        // finds the innermost frame through `child` and reads the operands there,
        // which is the same answer for a trap this body took itself.
        if exit == lattice_jit::EXIT_TRAP {
            return Err(self.trap_of_exit(exit, None));
        }
        // The exit's meaning is the plan of the region that took it, and the body
        // may hold several. A slot written by an edge *inside* the body holds a raw
        // lane (the target region's parameter), so it is published too, converted
        // back into the value its kind says.
        let exited: Option<Rc<crate::fast::FastPlan>> =
            members.get(from as usize).and_then(Option::clone);
        let plan: &crate::fast::FastPlan = match exited.as_deref() {
            Some(exit_plan) => exit_plan,
            None if from == region_id => plan,
            None => {
                return Err(Trap::Unsupported(format!(
                    "a compiled body left region {from}, which its body does not hold"
                )))
            }
        };
        match exit {
            lattice_jit::EXIT_RETURN => {
                let crate::fast::FastTerm::Ret { rets, writebacks } = &plan.term else {
                    return Err(Trap::Unsupported("a compiled region returned early".into()));
                };
                let mut values = Vec::with_capacity(rets.len());
                for v in rets {
                    let lane = self.jit_state.regs[*v as usize];
                    values.push(Self::lane(plan, *v, lane));
                }
                let mut updates = Vec::with_capacity(writebacks.len());
                for (i, v) in writebacks {
                    let lane = self.jit_state.regs[*v as usize];
                    updates.push((*i as usize, Self::lane(plan, *v, lane)));
                }
                Ok(Some(FastExit::Return(values, updates)))
            }
            lattice_jit::EXIT_EDGE => {
                let target = self.jit_state.target as u32;
                let Some(next) = self.region_of(index, target) else {
                    return Err(Trap::Unsupported(format!("region {target} missing")));
                };
                let args = match &plan.term {
                    crate::fast::FastTerm::Jmp { target: to, args } if *to == target => {
                        args.clone()
                    }
                    crate::fast::FastTerm::Br {
                        then_args,
                        then_region,
                        else_args,
                        ..
                    } if *then_region == target => then_args.clone(),
                    crate::fast::FastTerm::Br { else_args, .. } => else_args.clone(),
                    _ => {
                        return Err(Trap::Unsupported(
                            "a compiled region left somewhere its plan does not name".into(),
                        ))
                    }
                };
                for id in &plan.writes {
                    let lane = self.jit_state.regs[*id as usize];
                    self.set_slot(*id, Self::lane(plan, *id, lane));
                }
                // `bind_region_from` reads slots, not this executor's register
                // file, so every argument the edge carries has to be visible as
                // a slot first.
                for id in &args {
                    let lane = self.jit_state.regs[*id as usize];
                    self.set_slot(*id, Self::lane(plan, *id, lane));
                }
                // Slots an edge inside the body wrote: they hold the target's
                // lane, and the interpreter expects a value there.
                for id in slot.written_params() {
                    let lane = self.jit_state.regs[*id as usize];
                    let value = match Self::body_lane(&members, *id) {
                        Some(crate::fast::Lane::Ptr) => Value::Ptr(lane as u32),
                        Some(crate::fast::Lane::Bool) => Value::Bool(lane != 0),
                        Some(crate::fast::Lane::Unit) => Value::Unit,
                        _ => Value::Int(i128::from(lane)),
                    };
                    self.set_slot(*id, value);
                }
                let moves = if matches!(plan.term, crate::fast::FastTerm::Jmp { .. }) {
                    next.moves.jmp
                } else if matches!(
                    &plan.term,
                    crate::fast::FastTerm::Br { then_region, .. } if *then_region == target
                ) {
                    next.moves.then_arm
                } else {
                    next.moves.else_arm
                };
                self.bind_region_from(next.region, &args, moves)?;
                Ok(Some(FastExit::Next(target)))
            }
            other => Err(Trap::Unsupported(format!(
                "a compiled region reported exit {other}"
            ))),
        }
    }

    /// Run the unboxed integer chain that starts at `region_id`, if one exists.
    ///
    /// `Ok(None)` means "no plan": the region is not all `u64` arithmetic and the
    /// usual loop interprets it. Otherwise the chain runs across as many planned
    /// regions as its terminators reach, keeping every value in an `i128` array
    /// instead of in a `Value` slot, and hands the frame back to the interpreter
    /// in exactly the state the interpreter could have left it in — every value
    /// the chain defined is written to its slot before control leaves.
    ///
    /// `LAT_STATS` and `LAT_TRACE_VM` never come here: the instrumented
    /// interpreter is a different program by design (`docs/perf/BENCH.md` §2.6), and
    /// the trace observes every region entry.
    fn try_fast(&mut self, index: usize, region_id: u32) -> Result<Option<FastExit>, Trap> {
        let Some(entry) = self
            .fast
            .get(index)
            .and_then(|plans| plans.get(region_id as usize))
            .cloned()
            .flatten()
        else {
            return Ok(None);
        };
        // Machine code first, when `LAT_JIT` asked for it: the same region, the
        // same register file, the same semantics — one dispatch instead of one
        // per instruction.
        if self.jit_on {
            if let Some(exit) = self.try_jit(index, region_id, &entry)? {
                return Ok(Some(exit));
            }
        }
        // A plan with a call is the second executor's: the interpreted chain has
        // no call path, so without the JIT the region is interpreted normally.
        // A plan with a pointer lane is the second executor's for the same
        // reason: the chain keeps values in `i128` and would hand a handle back
        // as an integer.
        if !entry.calls.is_empty() {
            return Ok(None);
        }
        // The chain's dirty set is a `u128` bitmask over value ids, so it owns
        // the 128-id budget even though a plan may be wider (the JIT's register
        // file is `MAX_REGS`). A wider function is planned and left to the
        // interpreter by the chain.
        if self.frame().width > crate::fast::CHAIN_LOCALS {
            return Ok(None);
        }
        let mut locals = [0u64; crate::fast::MAX_LOCALS];
        // The ids this chain defined, as a bit per value id: the write-back on
        // exit is exactly this set, and a loop iteration must not grow it.
        let mut dirty: u128 = 0;
        // A chain may read a `u64` function parameter without it being passed as
        // an edge argument (the environment is function-wide), and the entry
        // region's own parameters were bound by the caller: both are read from
        // their slots once, here.
        for &p in self
            .fast_params
            .get(index)
            .map(Vec::as_slice)
            .unwrap_or(&[])
        {
            match self.get_slot(p)? {
                Value::Int(i) => locals[p as usize] = *i as u64,
                Value::Ptr(a) => locals[p as usize] = u64::from(*a),
                Value::Bool(b) => locals[p as usize] = u64::from(*b),
                Value::Unit => locals[p as usize] = 0,
                _ => return Ok(None),
            }
        }
        for &param in &entry.params {
            match self.get_slot(param)? {
                Value::Int(i) => locals[param as usize] = *i as u64,
                Value::Ptr(a) => locals[param as usize] = u64::from(*a),
                Value::Bool(b) => locals[param as usize] = u64::from(*b),
                Value::Unit => locals[param as usize] = 0,
                _ => return Ok(None),
            }
        }
        // Smart tier-up accounting: while this chain's slot is undecided and
        // machine code is in smart mode, the interpreted steps below are
        // banked against the entry region. At a region boundary past
        // `tier_threshold` the chain hands back through `FastExit::TierUp`
        // and the next entry compiles instead of interpreting.
        let account = self.jit_on
            && self.jit_smart
            && matches!(
                self.jit
                    .get(index)
                    .and_then(|regions| regions.get(region_id as usize)),
                Some(None)
            );
        let threshold = tier_threshold(entry.ops.len() as u64);
        let stored = self.region_work(index, region_id);
        let mut banked: u64 = 0;
        let mut current = entry;
        let mut current_id = region_id;
        loop {
            if account && stored + banked >= threshold {
                self.add_region_work(index, region_id, banked);
                while dirty != 0 {
                    let id = dirty.trailing_zeros();
                    dirty &= dirty - 1;
                    let value = Self::lane(&current, id, locals[id as usize]);
                    self.set_slot(id, value);
                }
                return Ok(Some(FastExit::TierUp(current_id)));
            }
            for op in &current.ops {
                self.steps += 1;
                if account {
                    banked += 1;
                }
                if self.steps > self.budget {
                    return Err(Trap::Budget);
                }
                match op {
                    // The interpreted chain has no call path: a plan with a call
                    // is the second executor's, and `try_fast` returns before
                    // this loop when it has one.
                    FastOp::Call { .. } => {
                        return Err(Trap::Unsupported(
                            "a chain with a call ran in the interpreter".into(),
                        ))
                    }
                    // A push has a call site too (the JIT's slow path uses it), so
                    // `try_fast` refuses the region before this loop — the same
                    // way it refuses a plan with a `Call`.
                    FastOp::VecPush { .. } | FastOp::VecSet { .. } => {
                        return Err(Trap::Unsupported(
                            "a chain with a vector write ran in the interpreter".into(),
                        ))
                    }
                    // A packed-lane read answers through `vecbuf`, the same
                    // functions the interpreter's own arms and the compiled
                    // region use: one bound, one trap, three executors.
                    FastOp::VecLen { dst, vec } => {
                        let answer =
                            crate::vecbuf::element_len(self, locals[*vec as usize] as u32)?;
                        match answer {
                            Value::Int(len) => locals[*dst as usize] = len as u64,
                            other => {
                                return Err(Trap::Unsupported(format!(
                                    "`Vec::len` answered `{other:?}` in a chain"
                                )))
                            }
                        }
                    }
                    FastOp::VecAt { dst, vec, index } => {
                        let answer = crate::vecbuf::element_at(
                            self,
                            locals[*vec as usize] as u32,
                            i128::from(locals[*index as usize]),
                        )?;
                        match answer {
                            Value::Int(lane) => locals[*dst as usize] = lane as u64,
                            other => {
                                return Err(Trap::Unsupported(format!(
                                    "a vector read answered `{other:?}` in a chain"
                                )))
                            }
                        }
                    }
                    FastOp::Const { dst, v } => {
                        locals[*dst as usize] = *v;
                    }
                    FastOp::Copy { dst, src } => {
                        locals[*dst as usize] = locals[*src as usize];
                    }
                    FastOp::Bin { dst, a, b, kind } => {
                        let (x, y) = (locals[*a as usize], locals[*b as usize]);
                        locals[*dst as usize] = fast_int(*kind, x, y)?;
                    }
                    FastOp::BinK { dst, a, k, kind } => {
                        let x = locals[*a as usize];
                        locals[*dst as usize] = fast_int(*kind, x, *k)?;
                    }
                    FastOp::CmpK { dst, a, k, pred } => {
                        let (x, y) = (locals[*a as usize], *k);
                        locals[*dst as usize] = u64::from(match pred {
                            Cmp::Eq => x == y,
                            Cmp::Ne => x != y,
                            Cmp::Lt => x < y,
                            Cmp::Le => x <= y,
                            Cmp::Gt => x > y,
                            Cmp::Ge => x >= y,
                        });
                    }
                    FastOp::Cmp { dst, a, b, pred } => {
                        let (x, y) = (locals[*a as usize], locals[*b as usize]);
                        locals[*dst as usize] = u64::from(match pred {
                            Cmp::Eq => x == y,
                            Cmp::Ne => x != y,
                            Cmp::Lt => x < y,
                            Cmp::Le => x <= y,
                            Cmp::Gt => x > y,
                            Cmp::Ge => x >= y,
                        });
                    }
                }
            }
            for w in &current.writes {
                dirty |= 1u128 << w;
            }
            let (target, args, moves) = match &current.term {
                FastTerm::Ret { rets, writebacks } => {
                    // The same materialisation the compiled exit does: a lane is a
                    // `u64`, and what it *is* — an integer, a pointer, a `bool` —
                    // is the plan's `kinds`. Answering `Value::Int` here was the one
                    // place the chain and machine code disagreed on a value's kind:
                    // `pub fn main(n: u64) -> bool` with a loop in it printed `0`
                    // under `LAT_JIT=0` and `false` under `LAT_JIT=1` (found by
                    // `tests/op_semantics.rs`, `docs/perf/JIT.md` §7.3).
                    let mut values = Vec::with_capacity(rets.len());
                    for v in rets {
                        values.push(Self::lane(&current, *v, locals[*v as usize]));
                    }
                    let mut updates = Vec::with_capacity(writebacks.len());
                    for (i, v) in writebacks {
                        updates.push((*i as usize, Self::lane(&current, *v, locals[*v as usize])));
                    }
                    if account {
                        self.add_region_work(index, region_id, banked);
                    }
                    return Ok(Some(FastExit::Return(values, updates)));
                }
                FastTerm::Jmp { target, args } => (
                    *target,
                    args.as_slice(),
                    self.region_of(index, *target).map_or(0, |r| r.moves.jmp),
                ),
                FastTerm::Br {
                    cond,
                    then_args,
                    then_region,
                    else_args,
                    else_region,
                } => {
                    let taken = locals[*cond as usize] != 0;
                    let (target, args) = if taken {
                        (then_region, then_args)
                    } else {
                        (else_region, else_args)
                    };
                    let moves = self.region_of(index, *target).map_or(0, |r| {
                        if taken {
                            r.moves.then_arm
                        } else {
                            r.moves.else_arm
                        }
                    });
                    (*target, args.as_slice(), moves)
                }
            };
            let Some(next) = self.region_of(index, target) else {
                return Err(Trap::Unsupported(format!("region {target} missing")));
            };
            let planned = self
                .fast
                .get(index)
                .and_then(|plans| plans.get(target as usize))
                .cloned()
                .flatten();
            match planned {
                Some(plan) if plan.calls.is_empty() => {
                    // The next region is planned too: its parameters are fresh SSA
                    // ids, so they are filled from the array directly and no slot
                    // is touched until the chain leaves.
                    for (i, (param, _)) in next.region.params.iter().enumerate() {
                        let value = match args.get(i) {
                            Some(arg) => locals[*arg as usize],
                            None => 0,
                        };
                        locals[*param as usize] = value;
                        dirty |= 1u128 << param;
                    }
                    current_id = target;
                    current = plan;
                }
                Some(_) | None => {
                    // Leaving the chain: the next region is not planned for the
                    // interpreted chain — it is not planned at all, or it holds a
                    // call, which only the JIT's callback path executes. The frame
                    // goes back to the shape the interpreter would have left it in,
                    // then the edge binds as usual.
                    while dirty != 0 {
                        let id = dirty.trailing_zeros();
                        dirty &= dirty - 1;
                        let value = Self::lane(&current, id, locals[id as usize]);
                        self.set_slot(id, value);
                    }
                    if account {
                        self.add_region_work(index, region_id, banked);
                    }
                    self.bind_region_from(next.region, args, moves)?;
                    return Ok(Some(FastExit::Next(target)));
                }
            }
        }
    }
}

/// Bind a region's parameters from a jump's arguments.
///
/// The environment is *function-wide*, not region-local. SSA ids are unique per
/// function and a region only ever reads values defined on a path that dominates
/// it, so forgetting everything but the target's parameters — which is what this
/// used to do — made every branch and every loop unexecutable with
/// `LIR value … is undefined`: `if c { x + 1 } else { x - 1 }` could not read
/// `x`, and no `fold` could read its own head parameters.
fn lit_value(lit: &LitVal) -> Value {
    match lit {
        LitVal::Int(i) => Value::Int(*i),
        LitVal::Float(f) => Value::float(*f),
        LitVal::Bool(b) => Value::Bool(*b),
        LitVal::Sym(s) => Value::Sym(s.clone()),
        LitVal::Str(s) | LitVal::Hash(s) => Value::Str(s.clone()),
        LitVal::Bytes(b) => Value::Bytes(b.clone()),
        LitVal::Char(c) => Value::Int(*c as i128),
        LitVal::Unit => Value::Unit,
    }
}

fn bits_of(ty: &LirTy) -> Option<(u8, bool)> {
    match ty {
        LirTy::Int { bits, signed } => Some((*bits, *signed)),
        _ => None,
    }
}

/// Whether an integer `add`/`sub`/`mul` computes the machine result without
/// asking about overflow: `*Wrap` by definition, `*Nocheck` because a discharged
/// certificate excluded the case (§3.3, §11.2, P3 of `docs/design/EXECUTION.md`).
///
/// The mode is a *suffix*, so it is read with `ends_with` and stays inlined: a
/// substring search for `Wrap` on every arithmetic instruction, and outlining a
/// helper for the certified case, were both measurable (P1 lever 2 — a pre-decided
/// opcode is the real fix; this is the cheap part of it).
///
/// A receipt that lies is a TCB bug, not a program's overflow, so a debug build
/// asserts that the value fits instead of trapping: the interpreter the
/// benchmarks measure is the release one, where the assertion does not exist.
#[inline]
fn certified_or_wrapping_neg(wide: i128, ty: &LirTy) -> i128 {
    debug_assert!(
        fit(wide, ty).is_ok(),
        "a discharged certificate does not hold at `negNocheck`: {wide} does not fit {ty:?}"
    );
    wrap_to(wide, ty)
}

#[inline]
fn certified_or_wrapping(op: &str, wide: i128, ty: &LirTy) -> bool {
    let submitted = op.ends_with("Nocheck");
    debug_assert!(
        !submitted || fit(wide, ty).is_ok(),
        "a discharged certificate does not hold at `{op}`: {wide} does not fit {ty:?}"
    );
    submitted || op.ends_with("Wrap")
}

/// Truncate/sign-extend an integer to the width of `ty`, and trap a checked
/// overflow rather than wrapping silently.
fn fit(i: i128, ty: &LirTy) -> Result<i128, Trap> {
    let Some((bits, signed)) = bits_of(ty) else {
        return Ok(i);
    };
    if bits >= 128 {
        return Ok(i);
    }
    if signed {
        let min = -(1i128 << (bits - 1));
        let max = (1i128 << (bits - 1)) - 1;
        if i < min || i > max {
            return Err(Trap::Overflow {
                value: i,
                bits: bits as u32,
                signed: true,
            });
        }
        Ok(i)
    } else {
        let max = (1i128 << bits) - 1;
        if i < 0 || i > max {
            return Err(Trap::Overflow {
                value: i,
                bits: bits as u32,
                signed: false,
            });
        }
        Ok(i)
    }
}

/// Float results are rounded to the operation's format: an `f32` operation
/// yields the nearest `f32`, an `f16`/`bf16` operation the nearest binary16 /
/// bfloat16 value — never the unrounded `f64` intermediate (§11.3, strict).
/// Public entry points for the conformance matrix (`conformance.rs`).
pub(crate) fn bin_op(op: &str, ty: &LirTy, a: &Value, b: &Value) -> Result<Value, Trap> {
    bin(op, ty, a, b).map(|v| round_to_width(v, ty))
}

pub(crate) fn un_op(op: &str, ty: &LirTy, a: &Value) -> Result<Value, Trap> {
    un(op, ty, a).map(|v| round_to_width(v, ty))
}

pub(crate) fn tern_op(
    op: &str,
    ty: &LirTy,
    a: &Value,
    b: &Value,
    c: &Value,
) -> Result<Value, Trap> {
    tern(op, ty, a, b, c)
}

pub(crate) fn cast_op(from: &LirTy, to: &LirTy, v: &Value) -> Result<Value, Trap> {
    cast(from, to, v)
}

/// Evaluate every binary step of an ordered reduction. This is shared by the
/// VM's structured `Reduce` instruction and the conformance reference; the
/// LLVM emitter uses the same `reduction_plan` from `lattice-lir`.
pub(crate) fn reduce_trace(
    op: &str,
    ty: &LirTy,
    values: &[Value],
    order: ReduceOrder,
) -> Result<Vec<Value>, Trap> {
    if values.is_empty() {
        return Err(Trap::Runtime("empty reduction".into()));
    }
    let value_has_type = |value: &Value| match ty {
        LirTy::Float { .. } => matches!(value, Value::Float(_)),
        LirTy::Int { .. } => matches!(value, Value::Int(_)),
        _ => false,
    };
    if !matches!(ty, LirTy::Float { .. } | LirTy::Int { .. }) {
        return Err(Trap::Unsupported(
            "reduction requires a numeric scalar operand type".into(),
        ));
    }
    if values.iter().any(|value| !value_has_type(value)) {
        return Err(Trap::Unsupported(
            "reduction operands do not match its declared type".into(),
        ));
    }
    let steps = reduction_plan(values.len(), order)
        .ok_or_else(|| Trap::Runtime("empty reduction".into()))?;
    let mut extended = values.to_vec();
    let mut trace = Vec::with_capacity(steps.len());
    for step in steps {
        // `reduction_plan` numbers intermediate results consecutively after
        // the inputs, so pushing in plan order makes every index valid.
        debug_assert_eq!(step.result, extended.len());
        let lhs = extended
            .get(step.lhs)
            .cloned()
            .ok_or(Trap::UnboundValue(step.lhs as u32))?;
        let rhs = extended
            .get(step.rhs)
            .cloned()
            .ok_or(Trap::UnboundValue(step.rhs as u32))?;
        let result = bin_op(op, ty, &lhs, &rhs)?;
        if !value_has_type(&result) {
            return Err(Trap::Unsupported(format!(
                "reduction operation `{op}` does not produce the declared operand type"
            )));
        }
        extended.push(result.clone());
        trace.push(result);
    }
    Ok(trace)
}

/// Evaluate a structured reduction, including the one-input identity case.
pub(crate) fn reduce_op(
    op: &str,
    ty: &LirTy,
    values: &[Value],
    order: ReduceOrder,
) -> Result<Value, Trap> {
    if values.len() == 1 {
        // Validate the type even when there is no binary step.
        reduce_trace(op, ty, values, order)?;
        return values
            .first()
            .cloned()
            .ok_or_else(|| Trap::Runtime("empty reduction".into()));
    }
    reduce_trace(op, ty, values, order)?
        .last()
        .cloned()
        .ok_or_else(|| Trap::Runtime("empty reduction".into()))
}

/// The integer a `Const`/`BinK` literal denotes, rounded exactly as the
/// instruction would round it. Used by the unboxed chain planner
/// (`crate::fast`), so a chain never re-derives a literal differently.
pub(crate) fn round_lit(lit: &LitVal, ty: &LirTy) -> i128 {
    round_to_width(lit_value(lit), ty).as_int().unwrap_or(0)
}

/// Whether `bin_u64` answers `op` for `u64`. The chain planner asks this once
/// per instruction rather than trusting a list that could drift from `bin`.
pub(crate) fn u64_op_supported(op: &str) -> bool {
    bin_u64(op, 1, 1).is_some()
}

fn round_to_width(v: Value, ty: &LirTy) -> Value {
    if let (Value::Float(_), LirTy::Float { kind }) = (&v, ty) {
        if *kind != FloatTy::F64 {
            return Value::float(kind.round(v.as_float().unwrap_or(0.0)));
        }
    }
    v
}

/// Width-64 unsigned integers: the fast path `bin` takes for counters, indices
/// and lengths, which is most of what a checked loop does.
///
/// The general path below answers identically; what this skips is the *decoding*
/// of the opcode string and the widening to `i128` on an operation whose width
/// is already the machine's (`docs/design/SPECIALISATION.md` §3: a `Const` dispatch
/// costs ~4 ns, so a `Bin` spending tens of nanoseconds on `strip_prefix` and
/// `ends_with` before it adds two numbers is where the loop's time went).
#[inline]
pub(crate) fn bin_u64(op: &str, x: i128, y: i128) -> Option<Result<Value, Trap>> {
    const MASK: i128 = u64::MAX as i128;
    let trap = |width: i128| {
        Err(Trap::Overflow {
            value: width,
            bits: 64,
            signed: false,
        })
    };
    Some(match op {
        // `wrap_*` are exact in `i128`: two 64-bit operands cannot overflow it
        // on add or subtract, and `mul` wraps exactly as the general path does
        // (`i128::wrapping_mul`), so the reported trap value is the same number.
        "addTrap" | "addChecked" => {
            let wide = x + y;
            if wide > MASK {
                trap(wide)
            } else {
                Ok(Value::Int(wide))
            }
        }
        "addWrap" | "addNocheck" => {
            let wide = x + y;
            debug_assert!(
                op == "addWrap" || wide <= MASK,
                "a certificate holds at addNocheck"
            );
            Ok(Value::Int(wide & MASK))
        }
        "subTrap" | "subChecked" => {
            let wide = x - y;
            if wide < 0 {
                trap(wide)
            } else {
                Ok(Value::Int(wide))
            }
        }
        "subWrap" | "subNocheck" => {
            let wide = x - y;
            debug_assert!(
                op == "subWrap" || wide >= 0,
                "a certificate holds at subNocheck"
            );
            Ok(Value::Int(wide & MASK))
        }
        "mulTrap" | "mulChecked" => {
            // `(2^64-1)^2` does not fit `i128`, so the product is taken with the
            // same wrap the general path uses and the *fit* question is asked of
            // that number. A division-based overflow test would answer a
            // different question once the intermediate wrapped.
            let wide = x.wrapping_mul(y);
            if !(0..=MASK).contains(&wide) {
                trap(wide)
            } else {
                Ok(Value::Int(wide))
            }
        }
        "mulWrap" | "mulNocheck" => Ok(Value::Int(x.wrapping_mul(y) & MASK)),
        // Unsigned division and remainder, exact in `i128`: both operands are
        // 64-bit, so the quotient fits and `y == 0` is the only edge. That edge
        // is *not* answered here: a zero divisor is `Trap::DivisionByZero`, which
        // this path cannot build (it only knows `Overflow`), so it returns `None`
        // and the general path below raises the interpreter's own trap.
        "div" if y != 0 => Ok(Value::Int(x / y)),
        "mod" if y != 0 => Ok(Value::Int(x % y)),
        "cmp:Eq" => Ok(Value::Bool(x == y)),
        "cmp:Ne" => Ok(Value::Bool(x != y)),
        "cmp:Lt" => Ok(Value::Bool(x < y)),
        "cmp:Le" => Ok(Value::Bool(x <= y)),
        "cmp:Gt" => Ok(Value::Bool(x > y)),
        "cmp:Ge" => Ok(Value::Bool(x >= y)),
        "bit:And" => Ok(Value::Int(x & y)),
        "bit:Or" => Ok(Value::Int(x | y)),
        "bit:Xor" => Ok(Value::Int(x ^ y)),
        "bit:Shl" if (0..128).contains(&y) => Ok(Value::Int(x.wrapping_shl(y as u32) & MASK)),
        "bit:Shr" if (0..128).contains(&y) => Ok(Value::Int(x >> y)),
        _ => return None,
    })
}

fn bin(op: &str, ty: &LirTy, a: &Value, b: &Value) -> Result<Value, Trap> {
    if let (
        Value::Int(x),
        Value::Int(y),
        LirTy::Int {
            bits: 64,
            signed: false,
        },
    ) = (a, b, ty)
    {
        if let Some(answer) = bin_u64(op, *x, *y) {
            return answer;
        }
    }
    if let (Some(x), Some(y)) = (a.as_float(), b.as_float()) {
        if op.starts_with('f') || ty_is_float(ty) {
            return Ok(round_to_width(fbin(op, x, y)?, ty));
        }
    }
    let x = a.as_int().unwrap_or(0);
    let y = b.as_int().unwrap_or(0);
    if let Some(pred) = op.strip_prefix("cmp:") {
        let p = match pred {
            "Eq" => CmpPred::Eq,
            "Ne" => CmpPred::Ne,
            "Lt" => CmpPred::Lt,
            "Le" => CmpPred::Le,
            "Gt" => CmpPred::Gt,
            "Ge" => CmpPred::Ge,
            other => return Err(Trap::Unsupported(format!("cmp:{other}"))),
        };
        // Equality on non-integer values (symbols, aggregates, pointers) is
        // structural; comparing them as integers made them all equal.
        let eq = match (a.as_int(), b.as_int()) {
            (Some(_), Some(_)) => x == y,
            _ => a == b,
        };
        let r = match p {
            CmpPred::Eq => eq,
            CmpPred::Ne => !eq,
            CmpPred::Lt => x < y,
            CmpPred::Le => x <= y,
            CmpPred::Gt => x > y,
            CmpPred::Ge => x >= y,
        };
        return Ok(Value::Bool(r));
    }
    let v = if let Some(kind) = op.strip_prefix("bit:") {
        match kind {
            "And" => x & y,
            "Or" => x | y,
            "Xor" => x ^ y,
            "Shl" => {
                if !(0..128).contains(&y) {
                    return Err(Trap::Unsupported("shift out of range".into()));
                }
                // Bits shifted past the width are discarded, not a trap. The
                // obligation a shift carries is the *amount* (§3.3, "shifts:
                // `shift < width`"); the value semantics are the machine's, and
                // `shl` wraps. Trapping here gave one program two answers — a VM
                // trap and a native wrap (DEVIATIONS D-75) — so the VM now
                // computes exactly what the emitter writes.
                return Ok(Value::Int(wrap_to(x.wrapping_shl(y as u32), ty)));
            }
            "Shr" => {
                if !(0..128).contains(&y) {
                    return Err(Trap::Unsupported("shift out of range".into()));
                }
                x >> y
            }
            other => return Err(Trap::Unsupported(format!("bit:{other}"))),
        }
    } else if op.starts_with("add") {
        // `addWrap` wraps by definition, `addNocheck` wraps because a discharged
        // certificate excluded the overflow (§3.3, §11.2), `addChecked`/`addTrap`
        // ask the question at run time.
        let wide = x.wrapping_add(y);
        if certified_or_wrapping(op, wide, ty) {
            return Ok(Value::Int(wrap_to(wide, ty)));
        }
        wide
    } else if op.starts_with("sub") {
        let wide = x.wrapping_sub(y);
        if certified_or_wrapping(op, wide, ty) {
            return Ok(Value::Int(wrap_to(wide, ty)));
        }
        wide
    } else if op.starts_with("mul") {
        let wide = x.wrapping_mul(y);
        if certified_or_wrapping(op, wide, ty) {
            return Ok(Value::Int(wrap_to(wide, ty)));
        }
        wide
    } else if op == "div" {
        if y == 0 {
            return Err(Trap::DivisionByZero);
        }
        // `i128::MIN / -1` (and the same edge at a narrower signed width)
        // is not a wrapping operation. Rust's `/` panics for the i128 edge;
        // report the same checked-arithmetic trap used for the other widths.
        if let LirTy::Int { bits, signed: true } = ty {
            let min = if *bits == 128 {
                i128::MIN
            } else {
                -(1i128 << (bits - 1))
            };
            if x == min && y == -1 {
                let value = if *bits == 128 {
                    i128::MAX // the positive quotient is not representable in i128
                } else {
                    1i128 << (bits - 1)
                };
                return Err(Trap::Overflow {
                    value,
                    bits: *bits as u32,
                    signed: true,
                });
            }
        }
        x / y
    } else if op == "mod" {
        if y == 0 {
            return Err(Trap::DivisionByZero);
        }
        // The remainder is zero at MIN % -1. Besides being the mathematical
        // result, this avoids Rust's i128 remainder panic and agrees with the
        // safe-denominator LLVM lowering.
        if let LirTy::Int { bits, signed: true } = ty {
            let min = if *bits == 128 {
                i128::MIN
            } else {
                -(1i128 << (bits - 1))
            };
            if x == min && y == -1 {
                return Ok(Value::Int(0));
            }
        }
        x % y
    } else if op == "min" {
        x.min(y)
    } else if op == "max" {
        x.max(y)
    } else if op == "mid" {
        // The midpoint is `(a & b) + ((a ^ b) >> 1)`, not `min(a, b)`.
        // Arithmetic shift for signed values gives the specified floor; a
        // logical shift for unsigned values avoids sign extension. The final
        // wrap is the operation's width, just like the other arithmetic ops.
        let and = x & y;
        let xor = x ^ y;
        let shifted = match ty {
            LirTy::Int { signed: true, .. } => xor >> 1,
            _ => ((xor as u128) >> 1) as i128,
        };
        return Ok(Value::Int(wrap_to(and.wrapping_add(shifted), ty)));
    } else {
        return Err(Trap::Unsupported(op.to_string()));
    };
    Ok(Value::Int(fit(v, ty)?))
}

fn ty_is_float(ty: &LirTy) -> bool {
    matches!(ty, LirTy::Float { .. })
}

fn wrap_to(i: i128, ty: &LirTy) -> i128 {
    match bits_of(ty) {
        Some((bits, signed)) if bits < 128 => {
            let mask = (1i128 << bits) - 1;
            let m = i & mask;
            if signed && (m >> (bits - 1)) & 1 == 1 {
                m - (1i128 << bits)
            } else {
                m
            }
        }
        _ => i,
    }
}

fn fbin(op: &str, x: f64, y: f64) -> Result<Value, Trap> {
    let v = match op {
        "fAdd" | "fadd" => x + y,
        "fSub" | "fsub" => x - y,
        "fMul" | "fmul" => x * y,
        "fDiv" | "fdiv" => x / y,
        // NaN-propagating, with -0 below +0 (IEEE 754-2019 minimum/maximum).
        "fmin" => fmin_ieee(x, y),
        "fmax" => fmax_ieee(x, y),
        other if other.starts_with("fcmp:") => {
            let r = match &other[5..] {
                "Eq" => x == y,
                "Ne" => x != y,
                "Lt" => x < y,
                "Le" => x <= y,
                "Gt" => x > y,
                "Ge" => x >= y,
                p => return Err(Trap::Unsupported(format!("fcmp:{p}"))),
            };
            return Ok(Value::Bool(r));
        }
        other => return Err(Trap::Unsupported(other.to_string())),
    };
    Ok(Value::Float(canonicalize_nan(v.to_bits())))
}

fn fmin_ieee(x: f64, y: f64) -> f64 {
    if x.is_nan() || y.is_nan() {
        f64::NAN
    } else if x == 0.0 && y == 0.0 {
        if x.is_sign_negative() {
            x
        } else {
            y
        }
    } else {
        x.min(y)
    }
}

fn fmax_ieee(x: f64, y: f64) -> f64 {
    if x.is_nan() || y.is_nan() {
        f64::NAN
    } else if x == 0.0 && y == 0.0 {
        if x.is_sign_positive() {
            x
        } else {
            y
        }
    } else {
        x.max(y)
    }
}

fn un(op: &str, ty: &LirTy, a: &Value) -> Result<Value, Trap> {
    match op {
        "negNocheck" => match a {
            Value::Float(_) => Ok(Value::float(-a.as_float().unwrap_or(0.0))),
            _ => Ok(Value::Int(certified_or_wrapping_neg(
                -a.as_int().unwrap_or(0),
                ty,
            ))),
        },
        "neg" | "negTrap" => match a {
            Value::Float(_) => {
                let f = a.as_float().unwrap_or(0.0);
                Ok(Value::float(-f))
            }
            _ => Ok(Value::Int(fit(-a.as_int().unwrap_or(0), ty)?)),
        },
        // A slice view is the value it views: erasure keeps the identity of the
        // base pointer (`SliceView | CopySlice` in `erase`), so the VM must
        // agree with LLVM instead of refusing the instruction (DEVIATIONS D-82).
        "slice_view" => Ok(a.clone()),
        "not" => match a {
            Value::Bool(b) => Ok(Value::Bool(!b)),
            _ => Ok(Value::Int(!a.as_int().unwrap_or(0))),
        },
        "fneg" => Ok(Value::float(-a.as_float().unwrap_or(0.0))),
        "fabs" => Ok(Value::float(a.as_float().unwrap_or(0.0).abs())),
        "fsqrt" => Ok(Value::float(a.as_float().unwrap_or(0.0).sqrt())),
        "ffloor" => Ok(Value::float(a.as_float().unwrap_or(0.0).floor())),
        "fceil" => Ok(Value::float(a.as_float().unwrap_or(0.0).ceil())),
        "ftrunc" => Ok(Value::float(a.as_float().unwrap_or(0.0).trunc())),
        "isnan" => Ok(Value::Bool(a.as_float().unwrap_or(0.0).is_nan())),
        "isfinite" => Ok(Value::Bool(a.as_float().unwrap_or(0.0).is_finite())),
        o if o.starts_with("cnt:") => {
            let x = a.as_int().unwrap_or(0) as u64;
            Ok(Value::Int(match &o[4..] {
                "Clz" => x.leading_zeros() as i128,
                "Ctz" => x.trailing_zeros() as i128,
                "Popcnt" => x.count_ones() as i128,
                "Bswap" => x.swap_bytes() as i128,
                other => return Err(Trap::Unsupported(format!("cnt:{other}"))),
            }))
        }
        other => Err(Trap::Unsupported(other.to_string())),
    }
}

fn tern(op: &str, ty: &LirTy, a: &Value, b: &Value, c: &Value) -> Result<Value, Trap> {
    if op != "ffma" {
        return Err(Trap::Unsupported(op.to_string()));
    }
    let (Some(x), Some(y), Some(z)) = (a.as_float(), b.as_float(), c.as_float()) else {
        return Err(Trap::Unsupported(
            "ffma expects three float operands".into(),
        ));
    };
    let value = match ty {
        LirTy::Float { kind: FloatTy::F32 } => {
            // Fuse at the operation's own width. Doing this in f64 and rounding
            // afterwards can double-round the result.
            Value::float((x as f32).mul_add(y as f32, z as f32) as f64)
        }
        LirTy::Float { kind: FloatTy::F64 } => Value::float(x.mul_add(y, z)),
        // A 16-bit operand widens to `f32` exactly, the fused product rounds
        // once at 24 bits, and the format rounding lands last. At 24 >=
        // 2*11 + 2 intermediate bits that double rounding is innocuous for
        // the basic operations (Roux 2014), so this agrees with a native
        // `llvm.fma.half`/`bfloat` on every operand pair (D-13).
        LirTy::Float { kind } => {
            Value::float(kind.round((x as f32).mul_add(y as f32, z as f32) as f64))
        }
        _ => return Err(Trap::Unsupported("ffma expects float operands".into())),
    };
    Ok(round_to_width(value, ty))
}

fn cast(from: &LirTy, to: &LirTy, v: &Value) -> Result<Value, Trap> {
    match (from, to) {
        (LirTy::Int { .. }, LirTy::Int { .. }) => {
            let i = v.as_int().unwrap_or(0);
            Ok(Value::Int(
                if bits_of(to).map(|(b, _)| b >= 128).unwrap_or(true) {
                    i
                } else {
                    // A cast is a truncation, never a check: that is what makes it
                    // distinguishable from an arithmetic overflow.
                    wrap_to(i, to)
                },
            ))
        }
        (LirTy::Int { .. }, LirTy::Float { kind }) => {
            // Correctly rounded to the target format (§5: `cast(int→float)`).
            let i = v.as_int().unwrap_or(0);
            let f = match kind {
                FloatTy::F32 => (i as f32) as f64,
                FloatTy::F64 => i as f64,
                // Once-rounded from the integer itself: an `f64` intermediate
                // could double-round a wide integer at the 16-bit grid.
                other => other.from_int(i),
            };
            Ok(Value::float(f))
        }
        (LirTy::Float { .. }, LirTy::Int { .. }) => {
            let f = v.as_float().unwrap_or(0.0);
            // `cast(float→int, sat)` = LLVM `fptosi.sat`/`fptoui.sat` (§5): the
            // result saturates at the bounds of the TARGET type, NaN becomes 0.
            let (bits, signed) = bits_of(to).unwrap_or((64, true));
            let (lo, hi): (i128, i128) = if signed {
                (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
            } else {
                (0, (1i128 << bits) - 1)
            };
            let i = if f.is_nan() {
                0
            } else if f >= hi as f64 {
                hi
            } else if f <= lo as f64 {
                lo
            } else {
                f.trunc() as i128
            };
            Ok(Value::Int(i))
        }
        (LirTy::Float { .. }, LirTy::Float { .. }) => {
            let f = v.as_float().unwrap_or(0.0);
            // Narrowing rounds, and a NaN stays canonical.
            let narrowed = match to.float_kind() {
                Some(kind) => kind.round(f),
                None => f,
            };
            Ok(Value::float(narrowed))
        }
        _ => Ok(v.clone()),
    }
}

fn scalar_array<const N: usize>(bytes: &[u8], ty: &LirTy) -> Result<[u8; N], Trap> {
    bytes
        .get(..N)
        .and_then(|b| b.try_into().ok())
        .ok_or_else(|| Trap::Unsupported(format!("short memory read for {ty:?}")))
}

/// An aggregate nested in another aggregate occupies a four-byte handle to its
/// own image, not inline bytes: the VM addresses every `repr(C)` aggregate,
/// which is what `&mut` into a field needs (DEVIATIONS D-79).
pub(crate) fn handle_slot(ty: &LirTy) -> bool {
    matches!(
        ty,
        LirTy::Struct { .. } | LirTy::Arr { .. } | LirTy::Fn { .. } | LirTy::Ptr { .. }
    )
}

fn put_handle(v: &Value) -> Result<Vec<u8>, Trap> {
    match v {
        Value::Ptr(p) => Ok(p.to_le_bytes().to_vec()),
        other => Err(Trap::Unsupported(format!(
            "an aggregate field holds an image address, not {other:?}"
        ))),
    }
}

fn get_handle(bytes: &[u8]) -> Result<Value, Trap> {
    let four = scalar_array::<4>(bytes, &LirTy::u64())?;
    Ok(Value::Ptr(u32::from_le_bytes(four)))
}

/// `write_scalar`, but a zero-sized field writes nothing instead of trapping.
fn write_scalar_opt(v: &Value, ty: &LirTy) -> Result<Option<Vec<u8>>, Trap> {
    match ty.size().unwrap_or(0) {
        0 => Ok(None),
        size => write_scalar(v, ty, size as usize).map(Some),
    }
}

/// The C scalar shape of a by-value bind type (§7.2, D-105).
fn ffi_scal_ty(ty: &LirTy, symbol: &str) -> Result<lattice_runtime::ffi::ScalTy, Trap> {
    use lattice_runtime::ffi::ScalTy;
    Ok(match ty {
        LirTy::Unit => ScalTy::Void,
        LirTy::Bool => ScalTy::U8,
        LirTy::Int { bits, signed } => match (*bits, *signed) {
            (8, true) => ScalTy::I8,
            (8, false) => ScalTy::U8,
            (16, true) => ScalTy::I16,
            (16, false) => ScalTy::U16,
            (32, true) => ScalTy::I32,
            (32, false) => ScalTy::U32,
            (64, true) => ScalTy::I64,
            (64, false) => ScalTy::U64,
            _ => {
                return Err(Trap::Unsupported(format!(
                    "ffi {symbol}: integer width {bits} has no C shape"
                )))
            }
        },
        LirTy::Float { kind } => match kind {
            FloatTy::F32 => ScalTy::F32,
            FloatTy::F64 => ScalTy::F64,
            _ => {
                return Err(Trap::Unsupported(format!(
                    "ffi {symbol}: half-precision floats are not dispatched"
                )))
            }
        },
        LirTy::Ptr { .. } => ScalTy::Ptr,
        _ => {
            return Err(Trap::Unsupported(format!(
                "ffi {symbol}: type {ty:?} cannot cross by value"
            )))
        }
    })
}

/// The marshalled bits of one by-value bind argument.
fn ffi_arg_val(v: &Value, ty: &LirTy, symbol: &str) -> Result<lattice_runtime::ffi::ArgVal, Trap> {
    use lattice_runtime::ffi::ArgVal;
    let bad = || {
        Trap::Unsupported(format!(
            "ffi {symbol}: argument {v:?} does not match {ty:?}"
        ))
    };
    Ok(match ty {
        LirTy::Float { kind } => match (kind, v) {
            (FloatTy::F32, Value::Float(b)) => ArgVal::Float(f32::from_bits(*b as u32) as f64),
            (FloatTy::F64, Value::Float(b)) => ArgVal::Float(f64::from_bits(*b)),
            _ => return Err(bad()),
        },
        LirTy::Bool => ArgVal::Int(match v {
            Value::Bool(b) => *b as u64,
            Value::Int(n) => (*n != 0) as u64,
            _ => return Err(bad()),
        }),
        LirTy::Int { bits, .. } => {
            let raw = match v {
                Value::Int(n) => *n as u64,
                Value::Bool(b) => *b as u64,
                _ => return Err(bad()),
            };
            ArgVal::Int(if *bits >= 64 {
                raw
            } else {
                raw & ((1u64 << bits) - 1)
            })
        }
        _ => return Err(bad()),
    })
}

fn hex_bytes(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        out.push_str(&format!("{b:02x}"));
    }
    out
}

fn read_scalar(bytes: &[u8], ty: &LirTy) -> Result<Value, Trap> {
    match ty {
        LirTy::Bool => {
            let byte = *bytes
                .first()
                .ok_or_else(|| Trap::Unsupported("empty boolean memory read".into()))?;
            Ok(Value::Bool(byte != 0))
        }
        LirTy::Float { kind: FloatTy::F64 } => {
            let b = scalar_array::<8>(bytes, ty)?;
            Ok(Value::Float(canonicalize_nan(u64::from_le_bytes(b))))
        }
        LirTy::Float { kind: FloatTy::F32 } => {
            let b = scalar_array::<4>(bytes, ty)?;
            // Value::Float stores an f64 bit pattern. Convert through the
            // actual f32 value rather than returning a zero integer or
            // mistaking the four f32 bytes for an f64 value.
            Ok(Value::float(f32::from_le_bytes(b) as f64))
        }
        LirTy::Float { kind } => {
            // A 16-bit field is two bytes in memory (D-13): decode through
            // its own format, never through the `f64` carrier's bytes.
            let b = scalar_array::<2>(bytes, ty)?;
            Ok(Value::float(kind.from_bits(u16::from_le_bytes(b) as u64)))
        }
        LirTy::Int { bits, signed } => {
            let n = (*bits as usize / 8).min(16);
            if n == 0 || bytes.len() < n {
                return Err(Trap::Unsupported(format!("short memory read for {ty:?}")));
            }
            let mut v: i128 = 0;
            for (i, byte) in bytes[..n].iter().enumerate() {
                v |= (*byte as i128) << (8 * i);
            }
            if *signed && n < 16 {
                let sign = 1i128 << (8 * n - 1);
                if v & sign != 0 {
                    v -= 1i128 << (8 * n);
                }
            }
            Ok(Value::Int(v))
        }
        _ => Err(Trap::Unsupported(format!("memory read of {ty:?}"))),
    }
}

fn write_scalar(v: &Value, ty: &LirTy, size: usize) -> Result<Vec<u8>, Trap> {
    let mut out = vec![0u8; size];
    match ty {
        LirTy::Unit => {}
        LirTy::Bool => {
            let value = match v {
                Value::Bool(b) => *b,
                Value::Int(i) if *i == 0 || *i == 1 => *i == 1,
                _ => {
                    return Err(Trap::Unsupported(
                        "boolean store requires a boolean value".into(),
                    ))
                }
            };
            if size == 0 {
                return Err(Trap::Unsupported("zero-sized boolean store".into()));
            }
            out[0] = value as u8;
        }
        LirTy::Float { kind: FloatTy::F32 } => {
            if size < 4 {
                return Err(Trap::Unsupported("short f32 memory store".into()));
            }
            let f = v
                .as_float()
                .ok_or_else(|| Trap::Unsupported("f32 store requires a float".into()))?
                as f32;
            // Store the f32 representation, not the low bytes of the f64
            // representation held by Value::Float.
            out[..4].copy_from_slice(&f.to_bits().to_le_bytes());
        }
        LirTy::Float { kind: FloatTy::F64 } => {
            if size < 8 {
                return Err(Trap::Unsupported("short f64 memory store".into()));
            }
            let f = v
                .as_float()
                .ok_or_else(|| Trap::Unsupported("f64 store requires a float".into()))?;
            out[..8].copy_from_slice(&f.to_bits().to_le_bytes());
        }
        LirTy::Float { kind } => {
            // The remaining formats are the two 16-bit ones (D-13): store
            // the format's own two bytes, not the carrier's.
            if size < 2 {
                return Err(Trap::Unsupported(format!(
                    "short {} memory store",
                    kind.name()
                )));
            }
            let f = v
                .as_float()
                .ok_or_else(|| Trap::Unsupported("16-bit float store requires a float".into()))?;
            let bits = kind.to_bits(f) as u16;
            out[..2].copy_from_slice(&bits.to_le_bytes());
        }
        LirTy::Int { bits, .. } => {
            let i = v
                .as_int()
                .ok_or_else(|| Trap::Unsupported("integer store requires an integer".into()))?;
            let n = (*bits as usize / 8).min(16);
            if n == 0 || size < n {
                return Err(Trap::Unsupported(format!(
                    "short integer memory store for {ty:?}"
                )));
            }
            for (k, b) in out.iter_mut().enumerate().take(n) {
                *b = ((i >> (8 * k)) & 0xff) as u8;
            }
        }
        LirTy::Ptr { .. } => {
            let Value::Ptr(p) = v else {
                return Err(Trap::Unsupported("pointer store requires a pointer".into()));
            };
            if size < 4 {
                return Err(Trap::Unsupported("short pointer memory store".into()));
            }
            out[..4].copy_from_slice(&p.to_le_bytes());
        }
        _ => return Err(Trap::Unsupported(format!("memory store of {ty:?}"))),
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lattice_ast::Hash;
    use lattice_lir::lir::LirRegion;

    fn ty() -> LirTy {
        LirTy::int(64, true)
    }

    fn fn_with(body: Vec<LirInstr>, results: Vec<Option<LirValue>>, term: LirTerm) -> LirProgram {
        let f = LirFn {
            name: "main".into(),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params: vec![(0, ty())],
            rets: vec![ty()],
            entry: 0,
            regions: vec![LirRegion {
                id: 0,
                label: "entry".into(),
                params: vec![(0, ty())],
                instrs: body,
                results,
                term,
            }],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        LirProgram {
            functions: vec![f],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        }
    }

    /// A `Copy` aggregate type: the one whose clone allocates.
    fn agg() -> LirTy {
        LirTy::Struct {
            name: "Point".into(),
            size: 16,
            align: 8,
        }
    }

    /// A function whose two regions are written out, for the move analysis: R0
    /// builds an aggregate `%10` and jumps to R1, which holds it as `%11`.
    fn two_regions(
        params: Vec<(LirValue, LirTy)>,
        body: Vec<LirInstr>,
        term: LirTerm,
    ) -> LirProgram {
        let f = LirFn {
            name: "main".into(),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params,
            rets: vec![agg()],
            entry: 0,
            regions: vec![
                LirRegion {
                    id: 0,
                    label: "entry".into(),
                    params: Vec::new(),
                    instrs: vec![LirInstr::Construct {
                        ty: agg(),
                        variant: None,
                        nargs: 0,
                        args: Vec::new(),
                        fields: Vec::new(),
                    }],
                    results: vec![Some(10)],
                    term: LirTerm::Jmp {
                        target: 1,
                        args: vec![10],
                    },
                },
                LirRegion {
                    id: 1,
                    label: "next".into(),
                    params: vec![(11, agg())],
                    instrs: body,
                    results: vec![Some(12)],
                    term,
                },
            ],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        LirProgram {
            functions: vec![f],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        }
    }

    #[test]
    fn an_aggregate_read_only_by_the_edge_is_moved() {
        // `%10` is read by the jump into R1 and nowhere else, so the transition
        // hands it over instead of cloning it. The emptied slot is not
        // observable: nothing reads it again.
        let prog = two_regions(vec![], vec![], LirTerm::Ret(vec![11], Vec::new()));
        let moves = edge_moves(&prog.functions[0]);
        assert_eq!(moves[0].jmp, 0b1, "the only argument is the last read");

        let out = Machine::new(&prog).run("main", vec![]).expect("run");
        assert_eq!(out.rets, vec![Value::Agg(Vec::new())]);
    }

    #[test]
    fn a_scalar_is_never_moved() {
        // R1 takes an `u64`: a copy and a move cost the same there, so the plan
        // leaves the slot alone (`fib` measured the difference).
        let mut prog = two_regions(vec![], vec![], LirTerm::Ret(vec![11], Vec::new()));
        let f = &mut prog.functions[0];
        f.regions[1].params = vec![(11, ty())];
        f.regions[0].instrs = vec![LirInstr::Const(LitVal::Int(7), ty())];
        f.regions[0].results = vec![Some(10)];
        assert_eq!(edge_moves(&prog.functions[0])[0].jmp, 0);
    }

    #[test]
    fn a_value_a_later_region_reads_is_copied() {
        // R1's own terminator reads `%10` too: the value is still wanted after
        // the transition, so neither edge may move it.
        let mut prog = two_regions(vec![], vec![], LirTerm::Ret(vec![11], Vec::new()));
        prog.functions[0].regions[1].term = LirTerm::Jmp {
            target: 1,
            args: vec![10],
        };
        let moves = edge_moves(&prog.functions[0]);
        assert_eq!(moves[0].jmp, 0, "R1's terminator reads it too");
        assert_eq!(moves[1].jmp, 0, "so does R0's");
    }

    #[test]
    fn a_value_an_instruction_reads_is_copied() {
        // `%10` is read by the successor's instruction, which runs after the
        // transition: the slot must still hold it.
        let prog = two_regions(
            vec![],
            vec![LirInstr::Field {
                base: 10,
                index: 0,
                ty: ty(),
                offset: 0,
                address: false,
            }],
            LirTerm::Ret(vec![12], Vec::new()),
        );
        let moves = edge_moves(&prog.functions[0]);
        assert_eq!(moves[0].jmp, 0, "an instruction in the successor reads it");
    }

    #[test]
    fn a_parameter_is_never_moved() {
        // `Ret` reads every function parameter to build the `&mut` writebacks
        // (D-79), so no instruction or edge mentions the last read of one.
        let mut prog = two_regions(
            vec![],
            vec![],
            LirTerm::Jmp {
                target: 1,
                args: vec![11],
            },
        );
        prog.functions[0].params = vec![(11, agg())];
        assert_eq!(edge_moves(&prog.functions[0])[1].jmp, 0);
    }

    #[test]
    fn both_arms_may_move_the_same_value() {
        // Only one arm runs, and the region is over when it does, so a value
        // read by both arms of one branch is still dead on each of them.
        let mut prog = two_regions(vec![], vec![], LirTerm::Ret(vec![11], Vec::new()));
        prog.functions[0].regions[1].term = LirTerm::Br {
            cond: 11,
            then_args: vec![11],
            then_region: 1,
            else_args: vec![11],
            else_region: 1,
        };
        let moves = edge_moves(&prog.functions[0]);
        assert_eq!(moves[1].then_arm, 0b1);
        assert_eq!(moves[1].else_arm, 0b1);
    }

    #[test]
    fn arithmetic_runs() {
        let prog = fn_with(
            vec![
                LirInstr::Const(LitVal::Int(2), ty()),
                LirInstr::Bin {
                    op: "addWrap".into(),
                    lhs: 0,
                    rhs: 1,
                    ty: ty(),
                },
            ],
            vec![Some(1), Some(2)],
            LirTerm::Ret(vec![2], Vec::new()),
        );
        let mut m = Machine::new(&prog);
        let out = m.run("main", vec![Value::Int(40)]).expect("run");
        assert_eq!(out.rets, vec![Value::Int(42)]);
    }

    /// P3: an opcode whose overflow obligation a certificate discharged runs the
    /// plain operation, and its answer is the exact one (`fit` would have passed
    /// anyway). The neighbouring `*Trap` spelling is the one that asks at run time.
    /// The width-64 fast path is a second implementation of the arithmetic, so
    /// it is checked against the first instead of trusted (the spirit of D-71):
    /// for every operation it claims to answer, and every pair of boundary
    /// values, the answer and the trap must be the general path's.
    #[test]
    fn the_u64_fast_path_answers_what_the_general_path_answers() {
        let ty = LirTy::Int {
            bits: 64,
            signed: false,
        };
        let values = [
            0i128,
            1,
            2,
            3,
            7,
            31,
            64,
            127,
            u32::MAX as i128,
            u64::MAX as i128 - 1,
            u64::MAX as i128,
        ];
        // `*Nocheck` is deliberately absent: both paths `debug_assert!` that the
        // certificate holds, so feeding them an overflowing pair is asking the
        // TCB to lie, not comparing two answers. The conformance matrix covers
        // those opcodes with pairs a receipt does discharge.
        let ops = [
            "addTrap",
            "addChecked",
            "addWrap",
            "subTrap",
            "subChecked",
            "subWrap",
            "mulTrap",
            "mulChecked",
            "mulWrap",
            "cmp:Eq",
            "cmp:Ne",
            "cmp:Lt",
            "cmp:Le",
            "cmp:Gt",
            "cmp:Ge",
            "bit:And",
            "bit:Or",
            "bit:Xor",
            "bit:Shl",
            "bit:Shr",
        ];
        for op in ops {
            for x in values {
                for y in values {
                    let Some(fast) = bin_u64(op, x, y) else {
                        continue;
                    };
                    let general = bin(op, &ty, &Value::Int(x), &Value::Int(y));
                    assert_eq!(
                        format!("{fast:?}"),
                        format!("{general:?}"),
                        "`{op}` on {x} and {y}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_certified_site_computes_the_exact_value_without_a_runtime_check() {
        let ty = LirTy::Int {
            bits: 64,
            signed: false,
        };
        let prog = fn_with(
            vec![
                LirInstr::Const(LitVal::Int(20), ty.clone()),
                LirInstr::Const(LitVal::Int(22), ty.clone()),
                LirInstr::Bin {
                    op: "addNocheck".into(),
                    lhs: 1,
                    rhs: 2,
                    ty: ty.clone(),
                },
            ],
            vec![Some(1), Some(2), Some(3)],
            LirTerm::Ret(vec![3], Vec::new()),
        );
        let mut m = Machine::new(&prog);
        let out = m.run("main", vec![Value::Int(0)]).expect("run");
        assert_eq!(out.rets, vec![Value::Int(42)]);

        // The same operands through the trapping spelling must also answer 42
        // (there is nothing to check here), so the two opcodes differ only in
        // whether the question is asked, never in the value they return.
        let prog = fn_with(
            vec![
                LirInstr::Const(LitVal::Int(20), ty.clone()),
                LirInstr::Const(LitVal::Int(22), ty.clone()),
                LirInstr::Bin {
                    op: "addTrap".into(),
                    lhs: 1,
                    rhs: 2,
                    ty,
                },
            ],
            vec![Some(1), Some(2), Some(3)],
            LirTerm::Ret(vec![3], Vec::new()),
        );
        let mut m = Machine::new(&prog);
        let out = m.run("main", vec![Value::Int(0)]).expect("run");
        assert_eq!(out.rets, vec![Value::Int(42)]);
    }

    /// `LAT_STATS` measures the interpreter, so the interpreter must be able to
    /// say what it counted: one entry region, one instruction, no calls beyond
    /// the entry, and the clock only when the second level asked for it.
    #[test]
    fn stats_count_what_the_interpreter_did() {
        let prog = fn_with(
            vec![
                LirInstr::Const(LitVal::Int(2), ty()),
                LirInstr::Bin {
                    op: "addWrap".into(),
                    lhs: 0,
                    rhs: 1,
                    ty: ty(),
                },
            ],
            vec![Some(1), Some(2)],
            LirTerm::Ret(vec![2], Vec::new()),
        );
        let mut counted = Machine::new(&prog).with_stats(false);
        counted.run("main", vec![Value::Int(40)]).expect("run");
        let stats = counted.stats().expect("stats");
        assert_eq!(stats.calls, 1, "one frame for the entry call");
        assert_eq!(stats.region_entries, 1);
        assert_eq!(stats.families.get("move"), Some(&1), "the Const");
        assert_eq!(stats.families.get("arith"), Some(&1), "the Bin");
        assert_eq!(stats.families.values().sum::<u64>(), 2);
        assert!(stats.nanos.is_empty(), "timing is the second level only");
        // headline + column header + one row per family, and no empty sections
        assert_eq!(stats.report().lines().count(), 4, "{}", stats.report());

        let mut timed = Machine::new(&prog).with_stats(true);
        timed.run("main", vec![Value::Int(40)]).expect("run");
        let stats = timed.stats().expect("stats");
        assert!(stats.timed);
        assert!(stats.nanos.values().sum::<u64>() > 0, "a clock ran");

        // Off means off: no counters, and the same answer.
        let mut plain = Machine::new(&prog);
        let out = plain.run("main", vec![Value::Int(40)]).expect("run");
        assert_eq!(out.rets, vec![Value::Int(42)]);
        assert!(plain.stats().is_none());
    }

    #[test]
    fn structured_reduction_preserves_seq_and_tree_order() {
        for (order, expected) in [(ReduceOrder::Seq, 4.0), (ReduceOrder::Tree, 6.0)] {
            let float = LirTy::float(FloatTy::F64);
            let program = LirProgram {
                functions: vec![LirFn {
                    name: "main".into(),
                    core_hash: Hash::zero(),
                    hash: Hash::zero(),
                    params: (0..4).map(|value| (value, float.clone())).collect(),
                    rets: vec![float.clone()],
                    entry: 0,
                    regions: vec![LirRegion {
                        id: 0,
                        label: "entry".into(),
                        params: Vec::new(),
                        instrs: vec![LirInstr::Reduce {
                            op: "fsub".into(),
                            args: vec![0, 1, 2, 3],
                            order,
                            ty: float.clone(),
                        }],
                        results: vec![Some(4)],
                        term: LirTerm::Ret(vec![4], Vec::new()),
                    }],
                    is_poll: false,
                    state_slots: Vec::new(),
                    calls: Vec::new(),
                }],
                exports: Default::default(),
                layouts: Default::default(),
                aggregates: Default::default(),
            };
            let values = [10.0, 3.0, 2.0, 1.0]
                .into_iter()
                .map(Value::float)
                .collect();
            let out = Machine::new(&program)
                .run("main", values)
                .expect("structured reduction");
            assert_eq!(out.rets[0].as_float(), Some(expected), "{order:?}");
        }

        assert!(reduce_op(
            "add",
            &LirTy::Bool,
            &[Value::Bool(true), Value::Bool(false)],
            ReduceOrder::Seq,
        )
        .is_err());
        assert!(reduce_op(
            "add",
            &ty(),
            &[Value::float(1.0), Value::float(2.0)],
            ReduceOrder::Seq,
        )
        .is_err());
        assert!(reduce_op(
            "cmp:Eq",
            &ty(),
            &[Value::Int(1), Value::Int(1)],
            ReduceOrder::Seq,
        )
        .is_err());
    }

    #[test]
    fn division_by_zero_is_a_trap() {
        let prog = fn_with(
            vec![
                LirInstr::Const(LitVal::Int(0), ty()),
                LirInstr::Bin {
                    op: "div".into(),
                    lhs: 0,
                    rhs: 1,
                    ty: ty(),
                },
            ],
            vec![Some(1), Some(2)],
            LirTerm::Ret(vec![2], Vec::new()),
        );
        let mut m = Machine::new(&prog);
        let d = m.run("main", vec![Value::Int(1)]).expect_err("trap");
        assert_eq!(d.subcode, Some("VM"));
        assert!(d.message.contains("division by zero"));
    }

    #[test]
    fn a_branch_picks_the_right_region() {
        let f = LirFn {
            name: "pick".into(),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params: vec![(0, LirTy::Bool)],
            rets: vec![ty()],
            entry: 0,
            regions: vec![
                LirRegion {
                    id: 0,
                    label: "entry".into(),
                    params: vec![(0, LirTy::Bool)],
                    instrs: vec![LirInstr::Const(LitVal::Int(1), ty())],
                    results: vec![Some(1)],
                    term: LirTerm::Br {
                        cond: 0,
                        then_args: vec![1],
                        then_region: 1,
                        else_args: vec![],
                        else_region: 2,
                    },
                },
                LirRegion {
                    id: 1,
                    label: "then".into(),
                    params: vec![(2, ty())],
                    instrs: Vec::new(),
                    results: Vec::new(),
                    term: LirTerm::Ret(vec![2], Vec::new()),
                },
                LirRegion {
                    id: 2,
                    label: "else".into(),
                    params: vec![],
                    instrs: vec![LirInstr::Const(LitVal::Int(0), ty())],
                    results: vec![Some(3)],
                    term: LirTerm::Ret(vec![3], Vec::new()),
                },
            ],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        let prog = LirProgram {
            functions: vec![f],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        };
        let mut m = Machine::new(&prog);
        assert_eq!(
            m.run("pick", vec![Value::Bool(true)]).unwrap().rets,
            vec![Value::Int(1)]
        );
        assert_eq!(
            m.run("pick", vec![Value::Bool(false)]).unwrap().rets,
            vec![Value::Int(0)]
        );
    }

    #[test]
    fn the_arena_aligns_and_tracks_liveness() {
        let mut a = Arena::new(4096);
        let p1 = a.alloc(3).expect("alloc");
        let p2 = a.alloc(9).expect("alloc");
        assert_eq!(p1 % 64, 0);
        assert_eq!(p2 % 64, 0);
        a.write(p2, 0, b"hi").expect("write");
        assert_eq!(a.read(p2, 0, 2).expect("read"), b"hi");
        a.free(p1).expect("free");
        assert!(a.free(p1).is_err(), "double free");
        assert!(a.read(p1, 0, 1).is_err(), "use after free");
        assert!(a.write(p2, 8, &[0; 4]).is_err(), "overrun");
        assert_eq!(a.live_blocks(), 1);
    }

    #[test]
    fn a_tiny_arena_refuses_rather_than_overruns() {
        let mut a = Arena::new(64);
        assert!(a.alloc(64).is_ok());
        assert!(matches!(a.alloc(1), Err(Trap::ArenaFull { .. })));
    }

    #[test]
    fn zeroize_clears_a_block() {
        let mut a = Arena::new(256);
        let p = a.alloc(8).expect("alloc");
        a.write(p, 0, b"secret!!").expect("write");
        a.zeroize(p).expect("zeroize");
        assert_eq!(a.read(p, 0, 8).expect("read"), &[0u8; 8]);
    }

    #[test]
    fn calls_recurse() {
        let callee = LirFn {
            name: "add1".into(),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params: vec![(0, ty())],
            rets: vec![ty()],
            entry: 0,
            regions: vec![LirRegion {
                id: 0,
                label: "entry".into(),
                params: vec![(0, ty())],
                instrs: vec![
                    LirInstr::Const(LitVal::Int(1), ty()),
                    LirInstr::Bin {
                        op: "addWrap".into(),
                        lhs: 0,
                        rhs: 1,
                        ty: ty(),
                    },
                ],
                results: vec![Some(1), Some(2)],
                term: LirTerm::Ret(vec![2], Vec::new()),
            }],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        let mut main = fn_with(
            vec![LirInstr::Call {
                target: "add1".into(),
                args: vec![(0, ty())],
                rets: vec![ty()],
                aggregate: false,
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        main.functions.push(callee);
        let mut m = Machine::new(&main);
        assert_eq!(
            m.run("main", vec![Value::Int(41)]).unwrap().rets,
            vec![Value::Int(42)]
        );
    }

    #[test]
    fn an_unknown_function_is_a_diagnostic() {
        let prog = fn_with(vec![], vec![], LirTerm::Ret(vec![], Vec::new()));
        let mut m = Machine::new(&prog);
        let d = m.run("nope", vec![]).expect_err("missing");
        assert!(d.message.contains("no such function"));
    }

    #[test]
    fn the_runtime_hook_is_used_for_primitives() {
        let prog = fn_with(
            vec![LirInstr::Runtime {
                primitive: "task.spawn".into(),
                args: vec![0],
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let mut m = Machine::new(&prog).with_runtime(Box::new(RecordingRuntime::default()));
        let out = m.run("main", vec![Value::Int(0)]).expect("run");
        assert_eq!(out.rets, vec![Value::Int(0)]);
        let mut m2 = Machine::new(&prog);
        let d = m2.run("main", vec![Value::Int(0)]).expect_err("no runtime");
        assert!(d.message.contains("task.spawn"));
    }

    #[test]
    fn a_capability_call_without_the_cap_is_denied() {
        let prog = fn_with(
            vec![LirInstr::Call {
                target: "cap:sql".into(),
                args: vec![],
                rets: vec![LirTy::Unit],
                aggregate: false,
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![], Vec::new()),
        );
        let mut m = Machine::new(&prog);
        let d = m.run("main", vec![Value::Int(0)]).expect_err("denied");
        assert_eq!(d.code, ErrorCode::RuntimeCap);
        let mut m = Machine::new(&prog).with_caps(vec!["sql".into()]);
        m.run("main", vec![Value::Int(0)]).expect("allowed");
    }

    #[test]
    fn f32_results_are_rounded_to_single_precision() {
        // 1/3 in f32 is 0.3333333432674408 (the nearest f32), not the f64 quotient.
        let t = LirTy::float(FloatTy::F32);
        let r = bin("fDiv", &t, &Value::float(1.0), &Value::float(3.0)).expect("divides");
        assert_eq!(r.as_float(), Some((1.0f32 / 3.0f32) as f64));
        let s = round_to_width(un("fsqrt", &t, &Value::float(2.0)).expect("roots"), &t);
        assert_eq!(s.as_float(), Some(2.0f32.sqrt() as f64));
    }

    #[test]
    fn fmin_fmax_propagate_nan_and_order_signed_zeros() {
        let t = LirTy::float(FloatTy::F64);
        let nan = bin("fmin", &t, &Value::float(f64::NAN), &Value::float(1.0)).unwrap();
        assert!(nan.as_float().unwrap().is_nan());
        let nan = bin("fmax", &t, &Value::float(2.0), &Value::float(f64::NAN)).unwrap();
        assert!(nan.as_float().unwrap().is_nan());
        let z = bin("fmin", &t, &Value::float(0.0), &Value::float(-0.0)).unwrap();
        assert!(z.as_float().unwrap().is_sign_negative());
        let z = bin("fmax", &t, &Value::float(-0.0), &Value::float(0.0)).unwrap();
        assert!(z.as_float().unwrap().is_sign_positive());
        let m = bin("fmin", &t, &Value::float(3.0), &Value::float(-1.0)).unwrap();
        assert_eq!(m.as_float(), Some(-1.0));
    }

    #[test]
    fn midpoint_and_signed_division_edges_match_their_contracts() {
        let signed = LirTy::int(8, true);
        let midpoint =
            bin("mid", &signed, &Value::Int(-5), &Value::Int(3)).expect("signed midpoint");
        assert_eq!(midpoint.as_int(), Some(-1));
        let unsigned = LirTy::int(8, false);
        let midpoint =
            bin("mid", &unsigned, &Value::Int(3), &Value::Int(7)).expect("unsigned midpoint");
        assert_eq!(midpoint.as_int(), Some(5));

        let overflow = bin("div", &signed, &Value::Int(-128), &Value::Int(-1))
            .expect_err("MIN / -1 must trap, not wrap or panic");
        assert!(matches!(overflow, Trap::Overflow { .. }), "{overflow:?}");
        let remainder = bin(
            "mod",
            &LirTy::int(128, true),
            &Value::Int(i128::MIN),
            &Value::Int(-1),
        )
        .expect("MIN % -1 is zero");
        assert_eq!(remainder.as_int(), Some(0));
    }

    #[test]
    fn capability_checks_are_recorded_in_order() {
        let prog = fn_with(
            vec![LirInstr::Call {
                target: "cap:sql".into(),
                args: vec![],
                rets: vec![LirTy::Unit],
                aggregate: false,
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![], Vec::new()),
        );
        let rec = Arc::new(Recorder::new(9));
        let mut m = Machine::new(&prog)
            .with_caps(vec!["sql".into()])
            .with_trace(rec.clone());
        m.run("main", vec![Value::Int(0)]).expect("allowed");
        let recs = rec.records();
        assert_eq!(recs.len(), 1);
        assert_eq!(recs[0].kind, RecordKind::CapCheck);
        assert_eq!(recs[0].cap.as_deref(), Some("sql"));
        assert_eq!((recs[0].seq, recs[0].ret), (1, 0));
        // A denied check is recorded too, then trapped.
        let rec = Arc::new(Recorder::new(9));
        let mut m = Machine::new(&prog).with_trace(rec.clone());
        assert!(m.run("main", vec![Value::Int(0)]).is_err());
        assert_eq!(rec.records()[0].ret, 1);
    }

    #[test]
    fn valued_par_join_records_schedule_and_preserves_lane_order() {
        let aggregate = LirTy::Struct {
            name: "tuple".into(),
            size: 16,
            align: 8,
        };
        let mut prog = fn_with(
            vec![
                LirInstr::Const(LitVal::Int(20), ty()),
                LirInstr::Const(LitVal::Int(22), ty()),
                LirInstr::ValuedParJoin {
                    lanes: 2,
                    args: vec![1, 2],
                    ty: Some(aggregate.clone()),
                    fields: vec![
                        lattice_lir::lir::LirField {
                            offset: 0,
                            ty: ty(),
                        },
                        lattice_lir::lir::LirField {
                            offset: 8,
                            ty: ty(),
                        },
                    ],
                },
            ],
            vec![Some(1), Some(2), Some(3)],
            LirTerm::Ret(vec![3], Vec::new()),
        );
        prog.functions[0].rets = vec![aggregate];
        let rec = Arc::new(Recorder::new(7));
        let mut machine = Machine::new(&prog).with_trace(rec.clone());
        let out = machine.run("main", vec![Value::Int(0)]).expect("join");
        assert_eq!(
            out.rets,
            vec![Value::Agg(vec![Value::Int(20), Value::Int(22)])]
        );
        let records = rec.records();
        assert_eq!(records.len(), 1);
        assert_eq!(records[0].kind, RecordKind::Schedule);
        assert_eq!((records[0].seq, records[0].worker), (1, 0));
        assert_eq!(
            records[0].payload_hash,
            lattice_ast::hash::hash_str("par:2").to_string()
        );
    }

    #[test]
    fn an_exhausted_budget_is_reported() {
        // A region that jumps to itself forever.
        let f = LirFn {
            name: "spin".into(),
            core_hash: Hash::zero(),
            hash: Hash::zero(),
            params: vec![],
            rets: vec![],
            entry: 0,
            regions: vec![LirRegion {
                id: 0,
                label: "loop".into(),
                params: vec![],
                instrs: vec![LirInstr::Const(LitVal::Int(1), ty())],
                results: vec![Some(1)],
                term: LirTerm::Jmp {
                    target: 0,
                    args: vec![],
                },
            }],
            is_poll: false,
            state_slots: Vec::new(),
            calls: Vec::new(),
        };
        let prog = LirProgram {
            functions: vec![f],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        };
        let mut m = Machine::new(&prog).with_budget(1000);
        let d = m.run("spin", vec![]).expect_err("budget");
        assert_eq!(d.code, ErrorCode::Termination);
    }

    #[test]
    fn floats_canonicalise_nan_and_keep_signed_zero() {
        let prog = fn_with(
            vec![
                LirInstr::Const(LitVal::Float(0.0), LirTy::float(FloatTy::F64)),
                LirInstr::Const(LitVal::Float(-0.0), LirTy::float(FloatTy::F64)),
                LirInstr::Bin {
                    op: "fDiv".into(),
                    lhs: 1,
                    rhs: 1,
                    ty: LirTy::float(FloatTy::F64),
                },
            ],
            vec![Some(1), Some(2), Some(3)],
            LirTerm::Ret(vec![2, 3], Vec::new()),
        );
        let mut m = Machine::new(&prog);
        let out = m.run("main", vec![Value::Int(0)]).expect("run");
        // −0.0 / −0.0 is a NaN, and it is the canonical quiet NaN.
        assert_eq!(out.rets[1], Value::Float(crate::value::QNAN_BITS));
        assert_ne!(out.rets[0], out.rets[1]);
    }

    #[test]
    fn overflow_beyond_the_type_width_is_rejected() {
        let t8 = LirTy::int(8, true);
        let prog = fn_with(vec![], vec![], LirTerm::Ret(vec![], Vec::new()));
        let mut m = Machine::new(&prog);
        // `exec` reads the frame `call` pushed; this test drives one instruction
        // directly, so it pushes a frame the same way.
        // The frame is a range of the machine's slots (`docs/perf/BENCH.md` §2.9), so
        // the slots are pushed the same way `call` pushes them.
        m.slots = vec![Some(Value::Int(100)), Some(Value::Int(100))];
        m.frames.push(Frame { base: 0, width: 2 });
        let err = m
            .exec(&LirInstr::Bin {
                op: "addChecked".into(),
                lhs: 0,
                rhs: 1,
                ty: t8,
            })
            .expect_err("overflow");
        // A dedicated trap, not an "unsupported opcode": the instruction is
        // supported, the value does not fit.
        assert!(
            matches!(
                err,
                Trap::Overflow {
                    value: 200,
                    bits: 8,
                    signed: true
                }
            ),
            "{err:?}"
        );
    }

    #[test]
    fn entry_arity_is_checked_by_the_vm_too() {
        let prog = fn_with(
            vec![LirInstr::Copy(0)],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let mut m = Machine::new(&prog);
        assert!(m.run("main", Vec::new()).is_err());
        assert!(m.run("main", vec![Value::Int(1), Value::Int(2)]).is_err());
        assert!(m.run("main", vec![Value::Int(1)]).is_ok());
    }

    #[test]
    fn f32_memory_uses_f32_bytes_and_reads_f32_values() {
        let f32ty = LirTy::float(FloatTy::F32);
        let i32ty = LirTy::int(32, false);
        let mut prog = fn_with(Vec::new(), Vec::new(), LirTerm::Ret(Vec::new(), Vec::new()));
        {
            let f = &mut prog.functions[0];
            f.params.clear();
            f.rets = vec![i32ty.clone()];
            f.regions[0].params.clear();
            f.regions[0].instrs = vec![
                LirInstr::Alloca {
                    ty: f32ty.clone(),
                    align: 64,
                },
                LirInstr::Const(LitVal::Float(1.0), f32ty.clone()),
                LirInstr::Const(LitVal::Int(0), LirTy::int(64, true)),
                LirInstr::Store {
                    ptr: 0,
                    index: 2,
                    value: 1,
                    ty: f32ty.clone(),
                },
                LirInstr::Load {
                    ptr: 0,
                    index: 2,
                    ty: i32ty.clone(),
                },
            ];
            f.regions[0].results = vec![Some(0), Some(1), Some(2), None, Some(3)];
            f.regions[0].term = LirTerm::Ret(vec![3], Vec::new());
        }
        let mut m = Machine::new(&prog);
        let out = m.run("main", Vec::new()).expect("memory round trip");
        assert_eq!(out.rets, vec![Value::Int(0x3f80_0000)]);

        let bytes = 0x3f80_0000u32.to_le_bytes();
        let value = read_scalar(&bytes, &f32ty).expect("f32 read");
        assert_eq!(value.as_float(), Some(1.0));
    }
}
