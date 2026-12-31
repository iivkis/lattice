//! The LIR datatypes: an SSA region graph like Core, minus everything erased.

use lattice_ast::core::{Decay, FloatTy, LitVal, ReduceOrder, RegionId};
use lattice_ast::Hash;
pub use lattice_core::{reduction_plan, ReduceStep};

/// A LIR value: Core's `ValueId` renumbered after erasure.
pub type LirValue = u32;

/// The types that survive erasure.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LirTy {
    Unit,
    Bool,
    /// Machine integer; `bits ∈ {8,16,32,64,128}`.
    Int {
        bits: u8,
        signed: bool,
    },
    /// A floating-point format. The format is the type, not its width:
    /// `f16` (binary16) and `bf16` (bfloat16) are both 16 bits and round
    /// differently (D-13), so a bare `bits` field could not tell them apart.
    Float {
        kind: FloatTy,
    },
    /// Pointer to a LIR type (opaque pointee is `Box<LirTy>`).
    Ptr {
        to: Box<LirTy>,
        mutable: bool,
    },
    /// A borrowed slice: the address of the first element **and** how many
    /// elements are live. The length is part of the value, so `.len()` is a
    /// field read rather than a proof obligation, an address computation, or a
    /// guess about the allocation behind it (DEVIATIONS D-01.4).
    Slice {
        elem: Box<LirTy>,
        mutable: bool,
        /// The bytes are text (`&str`) rather than raw bytes (`&[u8]`). One bit,
        /// because the two have the same layout and *different* types: a printer
        /// or a serializer must read the type, never sniff the bytes
        /// (DEVIATIONS D-01.5).
        text: bool,
    },
    /// `Arr[T, n]` — length is part of the type, as in Core.
    Arr {
        elem: Box<LirTy>,
        len: u32,
    },
    /// A `#[repr("C")]` aggregate with a computed layout.
    Struct {
        name: String,
        size: u32,
        align: u32,
    },
    /// A first-class function value (closure or fn pointer).
    Fn {
        sig: u32,
    },
    /// Nothing to store: this value was erased and must not appear in LIR.
    Erased,
}

impl LirTy {
    pub fn int(bits: u8, signed: bool) -> LirTy {
        LirTy::Int { bits, signed }
    }
    pub fn u64() -> LirTy {
        LirTy::Int {
            bits: 64,
            signed: false,
        }
    }
    pub fn bool() -> LirTy {
        LirTy::Bool
    }
    pub const fn float(kind: FloatTy) -> LirTy {
        LirTy::Float { kind }
    }
    /// The floating-point format of this type, when it is one.
    pub const fn float_kind(&self) -> Option<FloatTy> {
        match self {
            LirTy::Float { kind } => Some(*kind),
            _ => None,
        }
    }

    /// The size in bytes when the type is stored (`None` for erased types).
    pub fn size(&self) -> Option<u32> {
        Some(match self {
            LirTy::Unit => 0,
            LirTy::Bool => 1,
            LirTy::Int { bits, .. } => (*bits as u32) / 8,
            LirTy::Float { kind } => kind.bits() / 8,
            LirTy::Ptr { .. } => 8,
            // A slice value is a pointer and a `u64` length.
            LirTy::Slice { .. } => 16,
            LirTy::Arr { elem, len } => elem.size()? * *len,
            LirTy::Struct { size, .. } => *size,
            LirTy::Fn { .. } => 8,
            LirTy::Erased => return None,
        })
    }
    pub fn align(&self) -> Option<u32> {
        Some(match self {
            LirTy::Unit => 1,
            LirTy::Bool => 1,
            LirTy::Int { bits, .. } => std::cmp::max(1, (*bits as u32) / 8),
            LirTy::Float { kind } => kind.bits() / 8,
            LirTy::Ptr { .. } | LirTy::Fn { .. } => 8,
            LirTy::Slice { .. } => 8,
            LirTy::Arr { elem, .. } => elem.align()?,
            LirTy::Struct { align, .. } => *align,
            LirTy::Erased => return None,
        })
    }
    /// The C spelling used in generated trampolines and export tables.
    pub fn c_name(&self) -> String {
        match self {
            LirTy::Unit => "void".into(),
            LirTy::Bool => "bool".into(),
            LirTy::Int {
                bits: 64,
                signed: false,
            } => "uint64_t".into(),
            LirTy::Int {
                bits: 128,
                signed: false,
            } => "__uint128_t".into(),
            LirTy::Int { bits, signed: true } => match bits {
                8 => "int8_t".into(),
                16 => "int16_t".into(),
                32 => "int32_t".into(),
                _ => "int64_t".into(),
            },
            LirTy::Int {
                bits,
                signed: false,
            } => match bits {
                16 => "uint16_t".into(),
                32 => "uint32_t".into(),
                64 => "uint64_t".into(),
                _ => "uint8_t".into(),
            },
            LirTy::Float { kind } => match kind {
                FloatTy::F16 => "_Float16".into(),
                FloatTy::BF16 => "__bf16".into(),
                FloatTy::F32 => "float".into(),
                FloatTy::F64 => "double".into(),
            },
            LirTy::Ptr { to, .. } => format!("{}*", to.c_name()),
            // A slice crosses the C boundary as its two words.
            LirTy::Slice { .. } => "lat_slice".into(),
            LirTy::Arr { elem, .. } => format!("{}*", elem.c_name()),
            LirTy::Struct { name, .. } => name.clone(),
            LirTy::Fn { .. } => "void*".into(),
            LirTy::Erased => "void".into(),
        }
    }
}

/// Layout of caller-owned storage for a multi-value result.
///
/// The fields are laid out in return order using their erased C layouts.  The
/// same helper is used by the internal call ABI, exported C prototypes and the
/// LLVM emitter so all three agree on offsets and padding.
pub fn multi_return_layout(rets: &[LirTy]) -> Option<(u32, Vec<(u32, LirTy)>)> {
    let mut offset = 0u32;
    let mut max_align = 1u32;
    let mut slots = Vec::with_capacity(rets.len());
    for ty in rets {
        let align = ty.align()?;
        let size = ty.size()?;
        offset = offset
            .checked_add(align - 1)?
            .checked_div(align)?
            .checked_mul(align)?;
        slots.push((offset, ty.clone()));
        offset = offset.checked_add(size)?;
        max_align = max_align.max(align);
    }
    let size = offset
        .checked_add(max_align - 1)?
        .checked_div(max_align)?
        .checked_mul(max_align)?;
    Some((size.max(1), slots))
}

/// One initialized field of an aggregate constructor.
#[derive(Clone, Debug, PartialEq)]
pub struct LirField {
    pub offset: u32,
    pub ty: LirTy,
}

/// How one bind parameter's surface operand becomes the C argument
/// (§7.2, D-105). Erasure computes it from the declared parameter type:
/// the erased LIR type alone cannot say whether a pointer-shaped value
/// is the argument itself or a cell that must be allocated around a
/// scalar copy.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum FfiParamMode {
    /// The operand value crosses as-is (scalars, foreign handles).
    Value,
    /// A borrow of a scalar: allocate a cell, store the operand, pass
    /// its address. The cell dies with the call.
    RefCell,
    /// The operand already is the C pointer: a string/view's address, an
    /// aggregate image, a `Ptr`. The executor resolves it to a host
    /// address (VM) or passes the SSA pointer (LLVM).
    PtrDirect,
    /// A borrow of a foreign handle: the operand addresses the cell the
    /// handle lives in; the C argument is the handle itself.
    HandleDeref,
}

/// The arithmetic and memory operations LIR keeps.
#[derive(Clone, Debug, PartialEq)]
pub enum LirInstr {
    /// A literal, or a reference to another value (erasure's `copy`).
    Const(LitVal, LirTy),
    Copy(LirValue),
    /// `a op b`, where the payload names the Core opcode that generated it.
    Bin {
        op: String,
        lhs: LirValue,
        rhs: LirValue,
        ty: LirTy,
    },
    /// `lhs op k`: a binary operation whose right operand is a literal.
    ///
    /// Erasure emits `Const` + `Bin` for `i + 1u64`, and the interpreter pays two
    /// dispatches, two region-slot writes and two reads for what is one
    /// operation. A literal is data, not a value: it has no address, nothing to
    /// take ownership of, and nothing to move across an edge, so it can travel
    /// inside the instruction instead of being materialised in a slot first
    /// (`docs/design/SPECIALISATION.md`, S1 — the class called "operand from the
    /// instruction" in the literature).
    ///
    /// This is not a peephole that two backends may spell differently: both
    /// lower *this* instruction, and `lit_ty` is the type the folded `Const`
    /// declared, so the VM rounds the operand exactly as the `Const` would have
    /// and the emitter types it identically.
    BinK {
        op: String,
        lhs: LirValue,
        k: LitVal,
        lit_ty: LirTy,
        ty: LirTy,
    },
    /// A three-operand arithmetic operation. In particular, `ffma` must keep
    /// its addend; lowering it to `Bin` silently changes the operation.
    Tern {
        op: String,
        lhs: LirValue,
        rhs: LirValue,
        addend: LirValue,
        ty: LirTy,
    },
    /// A genuinely unary operation. In particular, `ffloor`/`fceil`/`ftrunc`
    /// must not be represented as `Bin` with a fabricated `rhs`.
    Un {
        op: String,
        operand: LirValue,
        ty: LirTy,
    },
    /// `itof`/`ftoi`/`trunc`/`bitcast`: the target type is explicit.
    Cast {
        from: LirTy,
        to: LirTy,
        value: LirValue,
    },
    /// Stack slot: `Arr ≤ 4096 B`, 64-byte aligned (§11.1).
    Alloca {
        ty: LirTy,
        align: u32,
    },
    /// Heap block of `count` elements, 64-byte aligned.
    Alloc {
        ty: LirTy,
        count: u32,
    },
    Free(LirValue),
    /// `base + index * sizeof(elem)`: the pointer a slice view starts at.
    ///
    /// A view with a non-zero start is *not* the base's identity: dropping the
    /// start made every read through `&xs[1..3]` land on `xs[0]`, in both
    /// executors and therefore invisibly to a differential test (DEVIATIONS
    /// D-82). Keeping the offset as its own instruction is what makes the two
    /// backends agree on the address of the first element.
    Offset {
        base: LirValue,
        index: LirValue,
        ty: LirTy,
    },
    /// A slice over `[begin, end)` of `base`, in elements of `elem`: the address
    /// is `base + begin * size(elem)` and the live count is `end - begin`. This
    /// is where a view becomes a value that carries its own length.
    MakeSlice {
        base: LirValue,
        begin: LirValue,
        end: LirValue,
        elem: LirTy,
        text: bool,
    },
    /// A slice with a length that is already a value: `base + begin *
    /// size(elem)`, `length` elements. A buffer's inline bytes and a `DynVec`'s
    /// elements are addressed this way (their length is a header field).
    SliceAt {
        base: LirValue,
        begin: LirValue,
        length: LirValue,
        elem: LirTy,
        text: bool,
    },
    /// `*p[i]` with an explicit element type.
    Load {
        ptr: LirValue,
        index: LirValue,
        ty: LirTy,
    },
    Store {
        ptr: LirValue,
        index: LirValue,
        value: LirValue,
        ty: LirTy,
    },
    /// Consuming aggregate update (`arr.with`/`arr.set`): store the element and
    /// return the updated aggregate value.
    Update {
        ptr: LirValue,
        index: LirValue,
        value: LirValue,
        ty: LirTy,
        result: LirTy,
    },
    Len(LirValue),
    /// Aggregate construction from `nargs` values.
    Construct {
        ty: LirTy,
        variant: Option<String>,
        nargs: u32,
        args: Vec<LirValue>,
        /// `(byte offset, erased type)` for each retained constructor argument.
        /// The VM uses the aggregate value directly; LLVM uses these stores.
        fields: Vec<LirField>,
    },
    Field {
        base: LirValue,
        index: u32,
        ty: LirTy,
        /// Byte offset in the declared aggregate layout (L4).
        offset: u32,
        /// The result is the field's *address*, not its stored value:
        /// this `Field` erases a borrow of the field (`&h.inner`). A
        /// value read of a reference-typed field (`s.p` for `p: &Inner`)
        /// has the same `Ptr` result type but loads the stored pointer.
        /// The VM cannot tell them apart — its image representation
        /// conflates a subobject handle with a stored pointer — and
        /// ignores the flag; the LLVM emitter must not, because inline
        /// storage has no stored word to load for a borrow (D-31). Only
        /// ever set on a `Ptr` result, the one shape where borrow and
        /// value read are otherwise indistinguishable.
        address: bool,
    },
    /// Static field replacement (§3.4 `p.f = e`): `value` becomes field
    /// `index` of `base`, at the same L4 offset `Field` reads it from. The
    /// instruction produces the updated aggregate so the lowering can rebind
    /// the place's root: a value aggregate is rebuilt, a borrowed one is
    /// written through and the produced value is that same pointer.
    FieldStore {
        base: LirValue,
        index: u32,
        ty: LirTy,
        offset: u32,
        value: LirValue,
    },
    /// Direct call by canonical hash, a runtime builtin, or a bind symbol.
    /// Both sides of the ABI are explicit: no argument or result is inferred
    /// from the spelling of `target` (L3).
    Call {
        target: String,
        args: Vec<(LirValue, LirTy)>,
        rets: Vec<LirTy>,
        /// The Core call had multiple flattened return components. Its SSA
        /// result is an aggregate even when erasure leaves only one LIR return;
        /// the backends use this to preserve tuple-field projection.
        aggregate: bool,
    },
    /// Call through a value (D-93 option (b), §4.5 callbacks): the callee is a
    /// `FnPtr` operand — an opaque code id — instead of a symbol, so the target
    /// is decided at run time.
    CallValue {
        callee: LirValue,
        args: Vec<(LirValue, LirTy)>,
        rets: Vec<LirTy>,
    },
    /// The address of a function as a value (D-93 option (b)): the callee side
    /// of an indirect call. One opaque word — the VM writes the callee's index
    /// in the program's function table, the native backend its code address —
    /// and no program reads it: `call_value` is the only consumer.
    FnAddr {
        symbol: String,
        ty: LirTy,
    },
    /// Deep copy of a fixed-size array value (D-132): operand 0 is the source
    /// `Arr[T, n]` and the result is a fresh block with the same bytes.
    ///
    /// `Arr[T, n]` is a `Copy`/`Pod` value (§4.1), so a copy must not alias the
    /// source. The length is closed in the type, so `ty.size()` is the exact
    /// number of bytes both executors copy — no length operand, no estimate.
    CopyArr {
        src: LirValue,
        ty: LirTy,
    },
    /// `ExplicitZeroize`: overwrite a `Secret` temporary before it dies.
    Zeroize(LirValue),
    /// An ordered scalar reduction. Unlike `Runtime`, this is a real LIR
    /// operation: VM and LLVM both lower the same `reduction_plan` below, so
    /// `seq` and `tree` cannot silently acquire different evaluation orders.
    Reduce {
        op: String,
        args: Vec<LirValue>,
        order: ReduceOrder,
        ty: LirTy,
    },
    /// A call into the runtime recorder (binds, channels, atomics).
    Runtime {
        primitive: String,
        args: Vec<LirValue>,
    },
    /// A certified bind call (§7.2, D-105). `params` are the C-level
    /// parameter types in declaration order (by-pointer parameters are
    /// `Ptr`), `rets` the canonical return-slot types (slot 0 = C return,
    /// then `outs`, then `passes`); `args` are the surface operands
    /// (non-`out`, non-attr-only parameters, in order). The result is the
    /// scalar slot 0 when `rets` has one entry, else an aggregate of the
    /// slots.
    FfiCall {
        symbol: String,
        lib: String,
        cap: Option<String>,
        replayable: bool,
        args: Vec<LirValue>,
        params: Vec<LirTy>,
        modes: Vec<FfiParamMode>,
        rets: Vec<LirTy>,
        outs: Vec<u32>,
        passes: Vec<u32>,
    },
    /// Fold bookkeeping that survived erasure (decay and state width matter).
    FoldBegin {
        decay: Decay,
        state_slots: u32,
    },
    FoldNext {
        state_slots: u32,
    },
    /// `par` lane join: the executor runs lanes, LIR only observes the join.
    ParJoin {
        lanes: u32,
    },
    /// A valued `par` join. Unlike the void marker above, this retains the
    /// lane operands so the VM can construct the result and record the join.
    /// `ty`/`fields` describe a multi-lane aggregate; a single lane returns
    /// its operand directly. An erased single-lane result has no operand and
    /// `ty == None`, and therefore has no LIR result value.
    ValuedParJoin {
        lanes: u32,
        args: Vec<LirValue>,
        ty: Option<LirTy>,
        fields: Vec<LirField>,
    },
}

impl LirInstr {
    /// The Core opcode family this instruction came from, for the opcode matrix.
    pub fn family(&self) -> &'static str {
        match self {
            LirInstr::Const(..) | LirInstr::Copy(_) => "move",
            LirInstr::Bin { .. }
            | LirInstr::BinK { .. }
            | LirInstr::Tern { .. }
            | LirInstr::Un { .. } => "arith",
            LirInstr::Cast { .. } => "cast",
            LirInstr::Alloca { .. } | LirInstr::Alloc { .. } | LirInstr::Free(_) => "alloc",
            LirInstr::Load { .. }
            | LirInstr::Store { .. }
            | LirInstr::Update { .. }
            | LirInstr::Offset { .. }
            | LirInstr::MakeSlice { .. }
            | LirInstr::SliceAt { .. } => "mem",
            LirInstr::Len(_) => "len",
            LirInstr::Construct { .. } | LirInstr::Field { .. } | LirInstr::FieldStore { .. } => {
                "aggregate"
            }
            LirInstr::Call { .. } => "call",
            LirInstr::CallValue { .. } => "call_value",
            LirInstr::FnAddr { .. } => "fn_addr",
            LirInstr::CopyArr { .. } => "copy_arr",
            LirInstr::FfiCall { .. } => "ffi_call",
            LirInstr::Zeroize(_) => "zeroize",
            LirInstr::Reduce { .. } => "reduce",
            LirInstr::Runtime { .. } => "runtime",
            LirInstr::FoldBegin { .. } | LirInstr::FoldNext { .. } => "fold",
            LirInstr::ParJoin { .. } | LirInstr::ValuedParJoin { .. } => "join",
        }
    }

    /// Append every value this instruction **reads**, in operand order.
    ///
    /// This is the one statement of "which values does an instruction consume".
    /// Two things depend on it and must not disagree: the validator, which
    /// refuses an instruction that reads a value its region has not defined yet
    /// (`lattice_lir::erase`), and the VM, which moves a value out of its slot
    /// instead of copying it when that read is the value's last one
    /// (`lattice_vm::machine`). A wrong answer here is not a slow program, it is
    /// a program that reads a slot it already emptied, so the match is
    /// exhaustive on purpose: a new instruction has to say what it reads.
    ///
    /// A *defined* value is not a read: `results` names what the instruction
    /// writes, and `Construct`'s `args` is the list it consumes.
    pub fn reads_into(&self, out: &mut Vec<LirValue>) {
        match self {
            LirInstr::Const(..)
            | LirInstr::Alloca { .. }
            | LirInstr::Alloc { .. }
            | LirInstr::FoldBegin { .. }
            | LirInstr::FoldNext { .. }
            | LirInstr::ParJoin { .. } => {}
            LirInstr::Copy(value)
            | LirInstr::Free(value)
            | LirInstr::Len(value)
            | LirInstr::Zeroize(value) => out.push(*value),
            // The callee is read, not defined: dispatch needs the word before
            // the arguments reach the new frame.
            LirInstr::FnAddr { .. } => {}
            LirInstr::CallValue { callee, args, .. } => {
                out.push(*callee);
                out.extend(args.iter().map(|(value, _)| *value));
            }
            LirInstr::CopyArr { src, .. } => out.push(*src),
            LirInstr::Offset { base, index, .. }
            | LirInstr::Load {
                ptr: base, index, ..
            }
            | LirInstr::FieldStore {
                base, value: index, ..
            } => {
                out.push(*base);
                out.push(*index);
            }
            LirInstr::MakeSlice {
                base, begin, end, ..
            } => {
                out.push(*base);
                out.push(*begin);
                out.push(*end);
            }
            LirInstr::SliceAt {
                base,
                begin,
                length,
                ..
            } => {
                out.push(*base);
                out.push(*begin);
                out.push(*length);
            }
            LirInstr::Bin { lhs, rhs, .. } => {
                out.push(*lhs);
                out.push(*rhs);
            }
            LirInstr::BinK { lhs, .. } => out.push(*lhs),
            LirInstr::Tern {
                lhs, rhs, addend, ..
            } => {
                out.push(*lhs);
                out.push(*rhs);
                out.push(*addend);
            }
            LirInstr::Un { operand, .. } | LirInstr::Cast { value: operand, .. } => {
                out.push(*operand);
            }
            LirInstr::Store {
                ptr, index, value, ..
            }
            | LirInstr::Update {
                ptr, index, value, ..
            } => {
                out.push(*ptr);
                out.push(*index);
                out.push(*value);
            }
            LirInstr::Field { base, .. } => out.push(*base),
            LirInstr::Construct { args, .. }
            | LirInstr::Reduce { args, .. }
            | LirInstr::Runtime { args, .. }
            | LirInstr::FfiCall { args, .. }
            | LirInstr::ValuedParJoin { args, .. } => out.extend(args.iter().copied()),
            LirInstr::Call { args, .. } => out.extend(args.iter().map(|(value, _)| *value)),
        }
    }
}

/// LIR terminators: `Suspend` survives only inside a `poll` function's state.
#[derive(Clone, Debug, PartialEq)]
pub enum LirTerm {
    Br {
        cond: LirValue,
        then_args: Vec<LirValue>,
        then_region: RegionId,
        else_args: Vec<LirValue>,
        else_region: RegionId,
    },
    Jmp {
        target: RegionId,
        args: Vec<LirValue>,
    },
    /// Return, with the final values of `&mut` parameters the caller holds no
    /// address for (see `lattice_ast::core::Terminator::Ret`).
    Ret(Vec<LirValue>, Vec<(u32, LirValue)>),
    /// Return a suspended future's state id (§11.1 async lowering).
    PollPending(u32),
    /// Cut the segment: stop here; `args` are the resume region's inputs
    /// (D-104 phase 2, certified slicing / suspension share this cut).
    Suspend {
        target: RegionId,
        args: Vec<LirValue>,
    },
    /// A stream `yield` (D-104 stream driver): stop here with `values`
    /// for the pump; `args` are the continuation region's inputs.
    Yield {
        values: Vec<LirValue>,
        target: RegionId,
        args: Vec<LirValue>,
    },
    Unreachable,
}

#[derive(Clone, Debug, PartialEq)]
pub struct LirRegion {
    pub id: RegionId,
    pub label: String,
    pub params: Vec<(LirValue, LirTy)>,
    pub instrs: Vec<LirInstr>,
    /// The SSA value each instruction defines, index-aligned with `instrs`.
    pub results: Vec<Option<LirValue>>,
    pub term: LirTerm,
}

impl LirRegion {
    pub fn result_of(&self, i: usize) -> Option<LirValue> {
        self.results.get(i).copied().flatten()
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct LirFn {
    pub name: String,
    /// Hash of the Core function this was erased from.
    pub core_hash: Hash,
    /// Hash of this LIR function (`erase(core)` content address, §11.4).
    pub hash: Hash,
    pub params: Vec<(LirValue, LirTy)>,
    pub rets: Vec<LirTy>,
    pub entry: RegionId,
    pub regions: Vec<LirRegion>,
    /// True when this function is a generated `poll` for an async fn.
    pub is_poll: bool,
    /// Byte offsets of the live-across-await locals in the future state struct.
    pub state_slots: Vec<(String, u32, LirTy)>,
    /// Symbols this function calls, for the export/link table.
    pub calls: Vec<String>,
}

impl LirFn {
    pub fn region(&self, id: RegionId) -> Option<&LirRegion> {
        self.regions.iter().find(|r| r.id == id)
    }
    /// A stable textual form used for `erase(core) == lir` comparison (§11.4).
    pub fn canonical(&self) -> String {
        let mut s = String::new();
        s.push_str(&format!("fn {}(", self.name));
        for (v, t) in &self.params {
            s.push_str(&format!("%{v}:{};", t.c_name()));
        }
        s.push_str(")->(");
        for t in &self.rets {
            s.push_str(&format!("{};", t.c_name()));
        }
        s.push_str(")\n");
        let mut regions = self.regions.clone();
        regions.sort_by_key(|r| r.id);
        for r in &regions {
            s.push_str(&format!("R{}:\n", r.id));
            for (v, t) in &r.params {
                s.push_str(&format!("  param %{v}:{}\n", t.c_name()));
            }
            for (i, ins) in r.instrs.iter().enumerate() {
                s.push_str(&format!("  {:?} => {:?}\n", ins, r.result_of(i)));
            }
            s.push_str(&format!("  {:?}\n", r.term));
        }
        s
    }
    /// Content address of the erased function.
    pub fn compute_hash(&mut self) -> Hash {
        self.hash =
            lattice_ast::hash::domain_hash(lattice_ast::DOMAIN_CANON, self.canonical().as_bytes());
        self.hash.clone()
    }
}

/// A `#[repr("C")]` aggregate resolved to what an executor actually reads.
///
/// `LirTy::Struct` carries a name, a size and an alignment, and `LayoutEnv`
/// explains it with *surface* types and layout rules. Those are frontend data: an
/// executor needs the answer, not the derivation — the byte offset and the stored
/// type of every field. Keeping the answer on the program is also what lets a
/// bundle carry a program without carrying the frontend (`lattice_lir::payload`,
/// `docs/design/DIRECTION.md` §11).
#[derive(Clone, Debug, PartialEq)]
pub struct Agg {
    /// Whether the aggregate has an L4 layout at all. Only a `repr(C)` aggregate
    /// has an image in the arena; an enum or a bare struct is a value
    /// (DEVIATIONS D-79).
    pub repr_c: bool,
    /// `(byte offset, stored type)` of each retained field, in declaration order.
    /// An erased field has no offset and is absent.
    pub fields: Vec<(u32, LirTy)>,
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct LirProgram {
    pub functions: Vec<LirFn>,
    pub exports: crate::exports::ExportTable,
    /// Aggregate layouts, keyed by the name a `LirTy::Struct` carries.
    /// A `LirTy::Struct` names its size and alignment but not its fields, so
    /// without this table a value known only by its address cannot be taken
    /// apart — which is exactly what an aggregate materialised in the arena
    /// (D-79 step 4) needs for `Debug`, equality and hashing.
    pub layouts: crate::layout::LayoutEnv,
    /// `layouts` resolved into what the executor reads. Derived, never a second
    /// opinion: [`LirProgram::resolve_aggregates`] is the only writer, and it
    /// computes from `layouts` alone.
    pub aggregates: std::collections::BTreeMap<String, Agg>,
}

impl LirProgram {
    /// Resolve `layouts` into `aggregates`.
    ///
    /// This is a cache of a computation, not a second source of truth: the field
    /// types, the C11 offsets and the erased-field skipping are the same rules
    /// `lattice_vm::machine` used to apply per read. A struct whose field types
    /// have no layout resolves to an empty field list, which is what the executor
    /// did with it before (`image_values` returned no values).
    pub fn resolve_aggregates(&mut self) {
        use crate::layout::{Layout, Repr};
        let mut out = std::collections::BTreeMap::new();
        for (name, (repr, fields)) in &self.layouts.structs {
            let mut sizes = Vec::with_capacity(fields.len());
            let mut laid_out = true;
            for field in fields {
                match self.layouts.layout(field) {
                    Some(l) => sizes.push(l),
                    None => {
                        laid_out = false;
                        break;
                    }
                }
            }
            let mut resolved = Vec::new();
            if laid_out {
                for (index, field) in fields.iter().enumerate() {
                    let Some(offset) = Layout::field_offset(&sizes, index) else {
                        break;
                    };
                    let Some(ty) = crate::erase::stored_lir_ty(field, &self.layouts) else {
                        continue;
                    };
                    resolved.push((offset, ty));
                }
            }
            out.insert(
                name.clone(),
                Agg {
                    repr_c: *repr == Repr::C,
                    fields: resolved,
                },
            );
        }
        // An aggregate with no L4 layout — an enum, or a struct without
        // `repr(C)` — has no fields to address, and the payload must still be able
        // to answer for the name a value carries. Same for any name the program
        // mentions that the environment does not define: the answer is "no image,
        // no fields", which is what the executor did with it before.
        for name in &self.layouts.aggregates {
            out.entry(name.clone()).or_insert(Agg {
                repr_c: false,
                fields: Vec::new(),
            });
        }
        for name in crate::payload::struct_names(self) {
            out.entry(name).or_insert(Agg {
                repr_c: false,
                fields: Vec::new(),
            });
        }
        self.aggregates = out;
    }

    pub fn find(&self, hash: &str) -> Option<&LirFn> {
        self.functions.iter().find(|f| f.hash.hex == hash)
    }
    pub fn by_name(&self, name: &str) -> Option<&LirFn> {
        self.functions.iter().find(|f| f.name == name)
    }
    pub fn hash(&self) -> Hash {
        let mut strs: Vec<String> = self.functions.iter().map(|f| f.hash.hex.clone()).collect();
        strs.sort();
        lattice_ast::hash::domain_hash(lattice_ast::DOMAIN_CANON, strs.join("|").as_bytes())
    }
}
