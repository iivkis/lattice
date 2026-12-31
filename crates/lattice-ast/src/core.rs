//! Core SSMF: the SSA region-graph interchange IR (SPEC §5).
//!
//! Regions are labelled basic blocks; values are unbounded `u32` SSA ids (§2.3);
//! loop state lives in named state slots; instructions carry the proof
//! obligations they generated together with the certificate that discharged
//! them (`CertRef`), or nothing when the obligation is checked structurally.

use crate::hash::Hash;
use crate::surface::{Mode, Type, TypeArg};
use crate::tok::Punct;
use std::collections::BTreeMap;
use std::fmt;

pub type ValueId = u32;
pub type RegionId = u32;

#[derive(Clone, Debug, PartialEq)]
pub enum LitVal {
    Int(i128),
    Float(f64),
    Bool(bool),
    Str(String),
    Bytes(Vec<u8>),
    Char(char),
    Hash(String),
    Unit,
    /// symbolic reference (field names, node names, capability names)
    Sym(String),
}

impl LitVal {
    pub fn describe(&self) -> String {
        match self {
            LitVal::Int(i) => i.to_string(),
            LitVal::Float(f) => format!("{:?}", f),
            LitVal::Bool(b) => b.to_string(),
            LitVal::Str(s) => format!("{:?}", s),
            LitVal::Bytes(b) => format!("b{:?}", b),
            LitVal::Char(c) => format!("{:?}", c),
            LitVal::Hash(h) => format!("#{}", h),
            LitVal::Unit => "()".into(),
            LitVal::Sym(s) => s.clone(),
        }
    }
}

/// Reference to a discharged obligation: the certificate hash plus its kind.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CertRef {
    pub id: u32,
    pub hash: String,
    pub kind: String,
}

impl CertRef {
    pub fn new(id: u32, kind: impl Into<String>, hash: impl Into<String>) -> CertRef {
        CertRef {
            id,
            hash: hash.into(),
            kind: kind.into(),
        }
    }
}

// ---------------------------------------------------------------------------
// Scalar / opcode parameter types
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum PrimTy {
    I8,
    I16,
    I32,
    I64,
    U8,
    U16,
    U32,
    U64,
    Usize,
    Isize,
    Bool,
    Char,
}

impl PrimTy {
    pub fn name(self) -> &'static str {
        match self {
            PrimTy::I8 => "i8",
            PrimTy::I16 => "i16",
            PrimTy::I32 => "i32",
            PrimTy::I64 => "i64",
            PrimTy::U8 => "u8",
            PrimTy::U16 => "u16",
            PrimTy::U32 => "u32",
            PrimTy::U64 => "u64",
            PrimTy::Usize => "usize",
            PrimTy::Isize => "isize",
            PrimTy::Bool => "bool",
            PrimTy::Char => "char",
        }
    }
    pub fn signed(self) -> bool {
        matches!(
            self,
            PrimTy::I8 | PrimTy::I16 | PrimTy::I32 | PrimTy::I64 | PrimTy::Isize
        )
    }
    pub fn bits(self) -> u32 {
        match self {
            PrimTy::I8 | PrimTy::U8 => 8,
            PrimTy::I16 | PrimTy::U16 => 16,
            PrimTy::I32 | PrimTy::U32 | PrimTy::Char => 32,
            PrimTy::I64 | PrimTy::U64 | PrimTy::Usize | PrimTy::Isize => 64,
            PrimTy::Bool => 1,
        }
    }
    pub fn min(self) -> i128 {
        if self.signed() {
            -(1i128 << (self.bits() - 1))
        } else {
            0
        }
    }
    pub fn max(self) -> i128 {
        if self.signed() {
            (1i128 << (self.bits() - 1)) - 1
        } else {
            match self.bits() {
                64 => u64::MAX as i128,
                b => (1i128 << b) - 1,
            }
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FloatTy {
    F16,
    BF16,
    F32,
    F64,
}

impl FloatTy {
    pub fn name(self) -> &'static str {
        match self {
            FloatTy::F16 => "f16",
            FloatTy::BF16 => "bf16",
            FloatTy::F32 => "f32",
            FloatTy::F64 => "f64",
        }
    }
    pub fn bits(self) -> u32 {
        match self {
            FloatTy::F16 | FloatTy::BF16 => 16,
            FloatTy::F32 => 32,
            FloatTy::F64 => 64,
        }
    }

    /// Round a host `f64` to this format (round-to-nearest, ties to even) and
    /// hand the exact value back as an `f64`. Every narrower format's values
    /// are representable in `f64`, so the VM can keep one float carrier and
    /// let the format — never the carrier — decide the result (§11.3).
    /// A NaN input becomes the format's canonical quiet NaN.
    pub fn round(self, value: f64) -> f64 {
        self.from_bits(self.to_bits(value))
    }

    /// The bit pattern of `value` rounded to this format, zero-extended to
    /// `u64` (the low 16/32 bits for the narrower formats).
    pub fn to_bits(self, value: f64) -> u64 {
        match self {
            FloatTy::F64 => value.to_bits(),
            FloatTy::F32 => (value as f32).to_bits() as u64,
            FloatTy::BF16 => bf16_bits(value) as u64,
            FloatTy::F16 => f16_bits(value) as u64,
        }
    }

    /// A stable one-byte code for serialised forms (LIR payload, derive
    /// schema). Width cannot serve: `f16` and `bf16` share one.
    pub fn tag(self) -> u8 {
        match self {
            FloatTy::F16 => 0,
            FloatTy::BF16 => 1,
            FloatTy::F32 => 2,
            FloatTy::F64 => 3,
        }
    }

    pub fn from_tag(tag: u8) -> Option<FloatTy> {
        Some(match tag {
            0 => FloatTy::F16,
            1 => FloatTy::BF16,
            2 => FloatTy::F32,
            3 => FloatTy::F64,
            _ => return None,
        })
    }

    /// The nearest value of this format to an integer, rounded once, however
    /// wide the integer. Routing through `f64` would double-round: an
    /// integer just past a 16-bit midpoint can collapse onto it in `f64`
    /// (53 bits) long before the format's own grid (11/8 bits) is reached,
    /// and then round the wrong way (D-13). The significand is rounded in
    /// integer space; the result is then exact in an `f64`.
    pub fn from_int(self, value: i128) -> f64 {
        if value == 0 {
            return 0.0;
        }
        let p: i32 = match self {
            FloatTy::F16 => 11,
            FloatTy::BF16 => 8,
            FloatTy::F32 => 24,
            FloatTy::F64 => 53,
        };
        let negative = value < 0;
        let mag = value.unsigned_abs();
        let mut e = 127 - mag.leading_zeros() as i32;
        let m: u128 = if e < p - 1 {
            mag << ((p - 1 - e) as u32)
        } else {
            let shift = (e - (p - 1)) as u32;
            let mut m = mag >> shift;
            if shift > 0 {
                let rem = mag & ((1u128 << shift) - 1);
                let half = 1u128 << (shift - 1);
                if rem > half || (rem == half && m & 1 == 1) {
                    m += 1;
                }
            }
            if m == (1u128 << p) {
                // The rounding carried into the next binade.
                m >>= 1;
                e += 1;
            }
            m
        };
        let scaled = (m as f64) * 2f64.powi(e - (p - 1));
        let rounded = self.round(scaled);
        if negative {
            -rounded
        } else {
            rounded
        }
    }

    /// The exact `f64` value of a bit pattern in this format.
    pub fn from_bits(self, bits: u64) -> f64 {
        match self {
            FloatTy::F64 => f64::from_bits(bits),
            FloatTy::F32 => f32::from_bits(bits as u32) as f64,
            FloatTy::BF16 => f32::from_bits((bits as u32) << 16) as f64,
            FloatTy::F16 => f16_from_bits(bits as u16),
        }
    }
}

/// Round `m / 2^shift` to an integer, ties to even. `m` is a 53-bit significand
/// in every use below, so a shift past 54 can only round to zero.
fn round_shift_even(m: u64, shift: u32) -> u64 {
    if shift >= 54 {
        return 0;
    }
    let q = m >> shift;
    let rem = m & ((1u64 << shift) - 1);
    let half = 1u64 << (shift - 1);
    if rem > half || (rem == half && q & 1 == 1) {
        q + 1
    } else {
        q
    }
}

fn f16_bits(value: f64) -> u16 {
    let bits = value.to_bits();
    let sign = ((bits >> 48) & 0x8000) as u16;
    let exp = ((bits >> 52) & 0x7ff) as i32;
    let frac = bits & ((1u64 << 52) - 1);
    if exp == 0x7ff {
        // Infinity keeps its sign; a NaN becomes the canonical quiet NaN.
        return sign | if frac != 0 { 0x7e00 } else { 0x7c00 };
    }
    if exp == 0 {
        // Zero or an `f64` subnormal: far below the smallest binary16
        // subnormal (2^-24), so it rounds to a signed zero.
        return sign;
    }
    let e = exp - 1023;
    if e > 15 {
        return sign | 0x7c00;
    }
    let m = (1u64 << 52) | frac;
    if e < -14 {
        // Scaled to units of 2^-24; a carry out of the subnormal range is the
        // smallest normal (0x0400), which the encoding reaches by itself.
        let q = round_shift_even(m, (28 - e) as u32);
        return sign | (q as u16);
    }
    let mut q = round_shift_even(m, 42);
    let mut e = e;
    if q == 0x800 {
        // The rounding carried into the next binade (or out of the format).
        q >>= 1;
        e += 1;
        if e > 15 {
            return sign | 0x7c00;
        }
    }
    sign | (((e + 15) as u16) << 10) | ((q & 0x3ff) as u16)
}

fn f16_from_bits(bits: u16) -> f64 {
    let sign64 = ((bits as u64) & 0x8000) << 48;
    let exp = ((bits >> 10) & 0x1f) as i32;
    let frac = (bits & 0x3ff) as u64;
    if exp == 0x1f {
        return if frac == 0 {
            f64::from_bits(sign64 | 0x7ff0_0000_0000_0000)
        } else {
            f64::from_bits(sign64 | 0x7ff8_0000_0000_0000)
        };
    }
    if exp == 0 {
        if frac == 0 {
            return f64::from_bits(sign64);
        }
        // Subnormal: frac * 2^-24. Normalise it into an `f64` normal.
        let mut m = frac;
        let mut e = -14i32;
        while m & 0x400 == 0 {
            m <<= 1;
            e -= 1;
        }
        return f64::from_bits(sign64 | (((e + 1023) as u64) << 52) | ((m & 0x3ff) << 42));
    }
    f64::from_bits(sign64 | (((exp - 15 + 1023) as u64) << 52) | (frac << 42))
}

fn bf16_bits(value: f64) -> u16 {
    // Widening is exact: a bf16 value is the top half of an `f32`, so an
    // `f64` converts through `f32` (itself correctly rounded) and then
    // rounds the low half away, ties to even. The infinity produced by
    // rounding the largest finite `f32` up is the format's own overflow.
    let f = value as f32;
    let bits = f.to_bits();
    if f.is_nan() {
        return (((bits >> 16) & 0x8000) as u16) | 0x7fc0;
    }
    let rounded = bits.wrapping_add(0x7fff).wrapping_add((bits >> 16) & 1);
    (rounded >> 16) as u16
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ArithKind {
    Add,
    Sub,
    Mul,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ArithMode {
    Checked,
    Wrap,
    Sat,
    OverflowFlag,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum FArithKind {
    Add,
    Sub,
    Mul,
    Div,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CmpPred {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CastKind {
    IntToInt,
    FloatToIntSat,
    IntToFloat,
    Bitcast,
    IntToPtr,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum BitKind {
    And,
    Or,
    Xor,
    Shl,
    Shr,
    Not,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum CntKind {
    Clz,
    Ctz,
    Popcnt,
    Rotl,
    Rotr,
    Bswap,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum MemOrder {
    Relaxed,
    Acquire,
    Release,
    AcqRel,
    SeqCst,
}

impl MemOrder {
    pub fn name(self) -> &'static str {
        match self {
            MemOrder::Relaxed => "relaxed",
            MemOrder::Acquire => "acquire",
            MemOrder::Release => "release",
            MemOrder::AcqRel => "acq_rel",
            MemOrder::SeqCst => "seq_cst",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum AtomicOp {
    Load,
    Store,
    Swap,
    FetchAdd,
    FetchSub,
    FetchAnd,
    FetchOr,
    FetchXor,
    Cas,
    Fence,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum ReduceOrder {
    Seq,
    Tree,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Decay {
    Linear,
    Half,
}

impl Decay {
    pub fn name(self) -> &'static str {
        match self {
            Decay::Linear => "LINEAR",
            Decay::Half => "HALF",
        }
    }
    /// `Iter_LINEAR(μ₀)=μ₀`, `Iter_HALF(μ₀)=bitlen(μ₀)` (§4.6.6).
    pub fn iterations(self, mu: u64) -> u64 {
        match self {
            Decay::Linear => mu,
            Decay::Half => {
                if mu == 0 {
                    0
                } else {
                    64 - mu.leading_zeros() as u64
                }
            }
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CallTarget {
    /// direct call to a function known by canonical hash (Core `call #H`)
    Hash(String),
    /// VM/runtime-provided std implementation (documented deviation, see DEVIATIONS.md)
    Builtin(String),
    /// extern "C" bind symbol
    Bind(String),
}

#[derive(Clone, Debug, PartialEq)]
pub enum Op {
    // --- arithmetic ---
    Arith {
        kind: ArithKind,
        ty: PrimTy,
        mode: ArithMode,
    },
    Div {
        ty: PrimTy,
    },
    Mod {
        ty: PrimTy,
    },
    Neg {
        ty: PrimTy,
    },
    Mid {
        ty: PrimTy,
    },
    Min {
        ty: PrimTy,
    },
    Max {
        ty: PrimTy,
    },
    /// boolean negation
    Not,
    Bit(BitKind, PrimTy),
    Cnt(CntKind, PrimTy),
    /// integer comparison producing `bool`
    Cmp(CmpPred),
    // --- float ---
    FArith {
        kind: FArithKind,
        ty: FloatTy,
    },
    FNeg(FloatTy),
    FAbs(FloatTy),
    FSqrt(FloatTy),
    FMin(FloatTy),
    FMax(FloatTy),
    FFloor(FloatTy),
    FCeil(FloatTy),
    FTrunc(FloatTy),
    FFma(FloatTy),
    FCmp {
        pred: CmpPred,
        ty: FloatTy,
    },
    IsNan(FloatTy),
    IsFinite(FloatTy),
    // --- casts ---
    Cast {
        kind: CastKind,
        from: String,
        to: String,
    },
    // --- memory ---
    Alloc {
        ty: String,
        count: u32,
    },
    TryAlloc {
        ty: String,
        count: u32,
    },
    AllocFill {
        ty: String,
        count: u32,
    },
    Free,
    Len,
    Read {
        ty: String,
    },
    Write {
        ty: String,
    },
    /// Deep copy of a fixed-size array value: operand 0 is an `Arr[T, n]` and
    /// the result is a *different* array with the same elements.
    ///
    /// `Arr[T, n]` is a `Copy`/`Pod` value (§4.1): a copy is a value, not a
    /// second handle on the same storage, so `a.with(i, v)` must not write
    /// through to `a` and a by-value argument must not let the callee mutate
    /// its caller's array (D-132). `n` is closed, so the size is a constant of
    /// the type and both executors copy exactly that many bytes. A plain
    /// `Copy` (the no-op of the SSA form) is *not* this: it duplicates a name,
    /// not storage.
    CopyArr {
        ty: String,
    },
    /// Value copy: the result is the operand's value under a fresh SSA name.
    ///
    /// Semantically a no-op, but a *typed* one: a derived `Clone` for a generic
    /// field instantiated at a scalar has no `T::clone` runtime symbol (the
    /// scalar impls are intrinsics), so the closed body needs a real operation
    /// that both backends can execute. `Ghost` is not it — erasure drops its
    /// result.
    Copy {
        ty: String,
    },
    SliceView,
    CopySlice,
    ArrLenSet,
    // --- tensor reduction ---
    //
    // `Reduce` is the one tensor operation the pipeline executes: lowering does
    // not produce it from source yet (D-10), but erasure lowers it and both the
    // interpreter and LLVM run it, and `lat conformance --op-matrix` generates
    // cases for it. The rest of §5's tensor/vector group — `tensor_shape`,
    // `reshape`, `slice_tensor`, `matmul`, `scan` and the `vec_*` operations —
    // had no erasure arm, no construction site anywhere in the tree and no
    // conformance case, so it was a name in the TCB that nothing could execute.
    // It was removed on 2026-12-29 rather than kept as a placeholder: §5's
    // group is a `stdx::linalg` task (D-10), and a primitive is only a
    // language primitive when the compiler can certify something about it.
    Reduce {
        op: String,
        order: ReduceOrder,
    },
    // --- raw / atomics ---
    PtrLoad {
        ty: String,
    },
    PtrStore {
        ty: String,
    },
    VolatileLoad {
        ty: String,
    },
    VolatileStore {
        ty: String,
    },
    Atomic {
        op: AtomicOp,
        order: MemOrder,
        ty: String,
    },
    // --- concurrency ---
    ArcNew,
    ArcClone,
    ArcBorrow,
    ArcDropLast,
    CellNew,
    CellTryAcquire,
    CellRelease,
    CellIntoInner,
    BoxNew,
    BoxIntoInner,
    ChanSend,
    ChanRecv,
    MutexLock,
    MutexUnlock,
    // --- algebraic ---
    Construct {
        ty: String,
        variant: Option<String>,
        arity: u32,
    },
    Field {
        index: u32,
        ty: String,
    },
    /// Address of element `index` of `base`, scaled by the stride of `ty`:
    /// `base + index * size_of(ty)`. The address *is* the value, so a view of
    /// inline bytes is a pointer to those bytes and not an index bias carried
    /// beside the value (DEVIATIONS D-01.4).
    Offset {
        ty: String,
    },
    /// A slice over `[begin, end)` of operand 0: `base + begin * size_of(ty)`
    /// and `end - begin` live elements, as one value. The length travels in the
    /// value, so `.len()` on a view needs neither a side table nor the viewed
    /// allocation (DEVIATIONS D-01.4).
    Slice {
        ty: String,
    },
    /// A slice of operands `[base, begin, length]` where the count is already a
    /// value: `base + begin * size_of(ty)`, `length` elements. A buffer's inline
    /// bytes and a `DynVec`'s elements are addressed this way, their length
    /// being the stored header (DEVIATIONS D-01.4).
    SliceAt {
        ty: String,
    },
    /// Static field replacement (§3.4 `p.f = e`): operand 1 becomes field
    /// `index` of operand 0, and the result is the updated aggregate. The
    /// result keeps the operand's type, so the caller rebinds the place's root:
    /// a value aggregate is rebuilt, while a borrow is written through the same
    /// pointer and the rebinding is the identity.
    FieldSet {
        index: u32,
        ty: String,
    },
    Project {
        index: u32,
        variants: u32,
    },
    Inject {
        variant: u32,
    },
    Tuple(u32),
    Pack,
    Unpack,
    // --- control ---
    Call {
        target: CallTarget,
        nargs: u32,
    },
    /// The address of a function as a value (D-93 option (b)): the callee side
    /// of an indirect call. One opaque machine word — the VM writes the callee's
    /// index in the program's function table, the native backend its code
    /// address — and no program reads it; `CallValue` is the only consumer.
    FnAddr {
        symbol: String,
    },
    /// Call through a value: operand 0 is the callee (a `FnPtr` word), followed
    /// by `nargs` argument operands. The `FnPtr` type carries the result type
    /// and nothing about the parameters, so the argument count is checked where
    /// the callee becomes known: at run time in the VM, and by refusal in the
    /// native backend, which cannot make that check (D-93).
    CallValue {
        nargs: u32,
    },
    FoldBegin {
        decay: Decay,
        state_slots: u32,
    },
    FoldNext {
        state_slots: u32,
    },
    FoldDone,
    ParJoin {
        lanes: u32,
    },
    Spawn,
    Join,
    Cancel,
    Send {
        src: String,
        dst: String,
    },
    SendTag {
        tag: String,
        src: String,
        dst: String,
    },
    // --- system / diff ---
    /// A certified `extern "C"` bind call (§7.2, D-105). `lib` is the
    /// bind block's logical library name (the VM `dlopen`s it, AOT links
    /// `-l<lib>`), `cap` its capability gate, `outs`/`passes` the parameter
    /// indices (into the C parameter list) whose values materialise as
    /// return slots after slot 0 (§7.2 canonical order).
    FfiCall {
        symbol: String,
        lib: String,
        cap: Option<String>,
        replayable: bool,
        nargs: u32,
        outs: Vec<u32>,
        passes: Vec<u32>,
    },
    CapCheck {
        cap: String,
    },
    Grad {
        target: CallTarget,
    },
    Assert {
        tactic: String,
    },
    /// zero-size ghost marker (proofs, erased tokens)
    Ghost {
        note: String,
    },
    Unreachable,
}

impl Op {
    /// The opcode family name used by `lat mcp --mask --stats` and the
    /// conformance matrix (§5, §11.4).
    pub fn family(&self) -> &'static str {
        use Op::*;
        match self {
            Arith { .. } => "arith",
            Div { .. } => "div",
            Mod { .. } => "mod",
            Neg { .. } => "neg",
            Mid { .. } => "mid",
            Min { .. } => "min",
            Max { .. } => "max",
            Bit(..) => "bit",
            Cmp(..) => "cmp",
            Not => "not",
            Cnt(..) => "count",
            FArith { .. } => "farith",
            FNeg(_) => "fneg",
            FAbs(_) => "fabs",
            FSqrt(_) => "fsqrt",
            FMin(_) => "fmin",
            FMax(_) => "fmax",
            FFloor(_) => "ffloor",
            FCeil(_) => "fceil",
            FTrunc(_) => "ftrunc",
            FFma(_) => "ffma",
            FCmp { .. } => "fcmp",
            IsNan(_) => "is_nan",
            IsFinite(_) => "is_finite",
            Cast { .. } => "cast",
            Alloc { .. } => "alloc",
            TryAlloc { .. } => "try_alloc",
            AllocFill { .. } => "alloc_fill",
            Free => "free",
            Len => "len",
            Read { .. } => "read",
            Write { .. } => "write",
            CopyArr { .. } => "copy_arr",
            Copy { .. } => "copy",
            SliceView => "slice_view",
            Offset { .. } => "offset",
            Slice { .. } => "slice",
            SliceAt { .. } => "slice_at",
            CopySlice => "copy_slice",
            ArrLenSet => "arr_len_set",
            Reduce { .. } => "reduce",
            PtrLoad { .. } => "ptr_load",
            PtrStore { .. } => "ptr_store",
            VolatileLoad { .. } => "volatile_load",
            VolatileStore { .. } => "volatile_store",
            Atomic { .. } => "atomic",
            ArcNew => "arc_new",
            ArcClone => "arc_clone",
            ArcBorrow => "arc_borrow",
            ArcDropLast => "arc_drop",
            CellNew => "cell_new",
            CellTryAcquire => "cell_try_acquire",
            CellRelease => "cell_release",
            CellIntoInner => "cell_into_inner",
            BoxNew => "box_new",
            BoxIntoInner => "box_into_inner",
            ChanSend => "chan_send",
            ChanRecv => "chan_recv",
            MutexLock => "mutex_lock",
            MutexUnlock => "mutex_unlock",
            Construct { .. } => "construct",
            Field { .. } => "field",
            FieldSet { .. } => "field_set",
            Project { .. } => "project",
            Inject { .. } => "inject",
            Tuple(_) => "tuple",
            Pack => "pack",
            Unpack => "unpack",
            Call { .. } => "call",
            FnAddr { .. } => "fn_addr",
            CallValue { .. } => "call_value",
            FoldBegin { .. } => "fold",
            FoldNext { .. } => "fold_next",
            FoldDone => "fold_done",
            ParJoin { .. } => "par_join",
            Spawn => "spawn",
            Join => "join",
            Cancel => "cancel",
            Send { .. } => "send",
            SendTag { .. } => "send_tag",
            FfiCall { .. } => "ffi_call",
            CapCheck { .. } => "cap_check",
            Grad { .. } => "grad",
            Assert { .. } => "assert",
            Ghost { .. } => "ghost",
            Unreachable => "unreachable",
        }
    }
}

// ---------------------------------------------------------------------------
// Functions, regions, terminators
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
pub struct CoreParam {
    pub name: String,
    pub ty: Type,
    pub mode: Mode,
}

/// The resolved signature of a direct call, after instantiation and const-generic
/// substitution. LIR uses this instead of guessing a call's ABI from its name.
#[derive(Clone, Debug, PartialEq)]
pub struct CoreSignature {
    pub params: Vec<Type>,
    pub rets: Vec<Type>,
    /// The instantiation environment of a generic callee.  This is metadata for
    /// monomorphisation, not a runtime operand: const arguments remain closed
    /// surface expressions until the expansion pass evaluates them.
    pub generic_args: BTreeMap<String, TypeArg>,
}

#[derive(Clone, Debug, PartialEq)]
pub enum Terminator {
    /// `br %c(%args) -> T(%targs), F(%fargs)`
    Br {
        cond: ValueId,
        then_args: Vec<ValueId>,
        then_region: RegionId,
        else_args: Vec<ValueId>,
        else_region: RegionId,
    },
    /// `jmp R(%args)` — unconditional edge carrying block parameters.
    Jmp {
        target: RegionId,
        args: Vec<ValueId>,
    },
    /// `ret %v*`
    /// Return, with the final values of `&mut` parameters that the caller has
    /// no address for: a `&mut` of an aggregate is written through on the
    /// native side, but the VM carries the aggregate in the callee's frame, so
    /// the update travels back through the exit (indexed by parameter slot,
    /// empty when every `&mut` parameter is already a pointer). Making this part
    /// of the terminator rather than a separate instruction means a return path
    /// cannot forget it — the type is the check (DEVIATIONS D-79).
    Ret(Vec<ValueId>, Vec<(u32, ValueId)>),
    /// `fold.brk R`
    FoldBrk(RegionId),
    /// `par.join R`
    ParJoin(RegionId),
    /// `suspend R(%args)` — cut the segment here; `%args` become the resume
    /// region's parameters (D-104 phase 2: the cut protocol).
    Suspend(RegionId, Vec<ValueId>),
    /// A stream `yield`: the values handed to the driver, the
    /// continuation region the nestled body resumes in, and that
    /// region's inputs (wired by the SSA threading pass, D-104).
    Yield(Vec<ValueId>, RegionId, Vec<ValueId>),
    Stop(Vec<ValueId>),
    Unreachable,
}

impl Terminator {
    pub fn successors(&self) -> Vec<RegionId> {
        match self {
            Terminator::Br {
                then_region,
                else_region,
                ..
            } => vec![*then_region, *else_region],
            Terminator::Jmp { target, .. } => vec![*target],
            Terminator::FoldBrk(r) | Terminator::ParJoin(r) => vec![*r],
            Terminator::Suspend(r, _) => vec![*r],
            _ => vec![],
        }
    }

    pub fn name(&self) -> &'static str {
        match self {
            Terminator::Br { .. } => "br",
            Terminator::Jmp { .. } => "jmp",
            Terminator::Ret(..) => "ret",
            Terminator::FoldBrk(_) => "fold.brk",
            Terminator::ParJoin(_) => "par.join",
            Terminator::Suspend(..) => "suspend",
            Terminator::Yield(..) => "yield",
            Terminator::Stop(_) => "stop",
            Terminator::Unreachable => "unreachable",
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct CoreInstr {
    pub result: Option<ValueId>,
    pub op: Op,
    pub operands: Vec<ValueId>,
    pub lits: Vec<LitVal>,
    pub cert: Option<CertRef>,
    /// An operational obligation remained undischarged. The instruction keeps
    /// its checked semantics and lowers to an explicit `TRAP_OP` path rather
    /// than silently dropping the check (§3.3, Appendix H-1).
    pub trap: bool,
    /// The declared type of the result, when the operation has one. This is
    /// lowering metadata, not a second type inference rule: field projections,
    /// accesses and calls are typed here precisely so L2–L4 can be checked.
    pub result_ty: Option<Type>,
    /// Resolved argument/result types for `Op::Call` (L3).
    pub signature: Option<CoreSignature>,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CoreRegion {
    pub id: RegionId,
    pub label: String,
    /// Block parameters: SSA values defined at region entry by predecessors.
    pub params: Vec<(ValueId, Type)>,
    pub instrs: Vec<CoreInstr>,
    pub term: Terminator,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FnKind {
    Sync,
    Async,
    Stream,
    Chor,
    Extern,
}

#[derive(Clone, Debug, PartialEq)]
pub struct CoreFn {
    pub hash: Hash,
    pub name: String,
    pub params: Vec<CoreParam>,
    pub rets: Vec<Type>,
    pub entry: RegionId,
    pub regions: Vec<CoreRegion>,
    pub kind: FnKind,
    /// declared/derived effect set (capability names)
    pub eff: Vec<String>,
    /// canonical cost triple (time, work, mem) as serialised expressions
    pub cost: Vec<(String, String)>,
}

impl CoreFn {
    pub fn region(&self, id: RegionId) -> Option<&CoreRegion> {
        self.regions.iter().find(|r| r.id == id)
    }
}

#[derive(Clone, Debug, Default, PartialEq)]
pub struct CoreProgram {
    pub functions: Vec<CoreFn>,
}

impl CoreProgram {
    pub fn find(&self, hash: &str) -> Option<&CoreFn> {
        self.functions.iter().find(|f| f.hash.hex == hash)
    }
}

impl fmt::Display for CoreFn {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "corefn #{} {} {{", self.hash.short(), self.name)?;
        for r in &self.regions {
            writeln!(f, "  {}:", r.label)?;
            if !r.params.is_empty() {
                let ps = r
                    .params
                    .iter()
                    .map(|(v, t)| format!("%v{v}: {:?}", t.kind))
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(f, "    (params {ps})")?;
            }
            for i in &r.instrs {
                let res = i.result.map(|v| format!("%v{} = ", v)).unwrap_or_default();
                let ops = i
                    .operands
                    .iter()
                    .map(|v| format!("%v{}", v))
                    .chain(i.lits.iter().map(|l| l.describe()))
                    .collect::<Vec<_>>()
                    .join(", ");
                let cert = i
                    .cert
                    .as_ref()
                    .map(|c| format!(" [proof {}]", c.hash))
                    .unwrap_or_default();
                let trap = if i.trap { " [trap]" } else { "" };
                writeln!(f, "    {}{}({}){}{}", res, i.op.family(), ops, cert, trap)?;
            }
            match &r.term {
                Terminator::Br {
                    cond,
                    then_args,
                    then_region,
                    else_args,
                    else_region,
                } => writeln!(
                    f,
                    "    br %v{} -> y{}{:?}, y{}{:?}",
                    cond, then_region, then_args, else_region, else_args
                )?,
                Terminator::Jmp { target, args } => writeln!(f, "    jmp y{target}{args:?}")?,
                Terminator::Ret(vs, _) => writeln!(
                    f,
                    "    ret {}",
                    vs.iter()
                        .map(|v| format!("%v{}", v))
                        .collect::<Vec<_>>()
                        .join(", ")
                )?,
                Terminator::FoldBrk(r) => writeln!(f, "    fold.brk y{}", r)?,
                Terminator::ParJoin(r) => writeln!(f, "    par.join y{}", r)?,
                Terminator::Suspend(r, args) => writeln!(
                    f,
                    "    suspend y{}({})",
                    r,
                    args.iter()
                        .map(|v| format!("%v{}", v))
                        .collect::<Vec<_>>()
                        .join(", ")
                )?,
                Terminator::Yield(vs, ..) => writeln!(
                    f,
                    "    yield {}",
                    vs.iter()
                        .map(|v| format!("%v{}", v))
                        .collect::<Vec<_>>()
                        .join(", ")
                )?,
                Terminator::Stop(vs) => writeln!(
                    f,
                    "    stop {}",
                    vs.iter()
                        .map(|v| format!("%v{}", v))
                        .collect::<Vec<_>>()
                        .join(", ")
                )?,
                Terminator::Unreachable => writeln!(f, "    unreachable")?,
            }
        }
        write!(f, "}}")
    }
}

// ---------------------------------------------------------------------------
// Opcode registry (generated-artifact equivalent for --mask --stats)
// ---------------------------------------------------------------------------

pub struct OpcodeFamilyInfo {
    pub family: &'static str,
    pub obligations: &'static str,
    pub llvm: &'static str,
}

/// Normative opcode-family registry (§5 table) used by tooling and conformance.
pub const OPCODE_FAMILIES: &[OpcodeFamilyInfo] = &[
    OpcodeFamilyInfo {
        family: "arith",
        obligations: "checked: no overflow (lia)",
        llvm: "add/sub/mul",
    },
    OpcodeFamilyInfo {
        family: "div",
        obligations: "b!=0; signed !(a=MIN && b=-1)",
        llvm: "sdiv/udiv",
    },
    OpcodeFamilyInfo {
        family: "mod",
        obligations: "b!=0; signed !(a=MIN && b=-1)",
        llvm: "srem/urem",
    },
    OpcodeFamilyInfo {
        family: "neg",
        obligations: "checked: no overflow",
        llvm: "sub 0, x",
    },
    OpcodeFamilyInfo {
        family: "mid",
        obligations: "a<=b (mid = (a&b)+((a^b)>>1))",
        llvm: "and/xor/lshr/ashr/add",
    },
    OpcodeFamilyInfo {
        family: "min",
        obligations: "none",
        llvm: "icmp/select",
    },
    OpcodeFamilyInfo {
        family: "max",
        obligations: "none",
        llvm: "icmp/select",
    },
    OpcodeFamilyInfo {
        family: "bit",
        obligations: "shift < width, Public(shift)",
        llvm: "and/or/xor/shl/lshr/ashr",
    },
    OpcodeFamilyInfo {
        family: "count",
        obligations: "none",
        llvm: "ctlz/cttz/ctpop/fshl/bswap",
    },
    OpcodeFamilyInfo {
        family: "farith",
        obligations: "IEEE-754-2019",
        llvm: "fadd/fsub/fmul/fdiv",
    },
    OpcodeFamilyInfo {
        family: "fmin",
        obligations: "NaN-propagating minimum",
        llvm: "llvm.minimum",
    },
    OpcodeFamilyInfo {
        family: "fmax",
        obligations: "NaN-propagating maximum",
        llvm: "llvm.maximum",
    },
    OpcodeFamilyInfo {
        family: "fcmp",
        obligations: "ordered/unordered as selected",
        llvm: "fcmp",
    },
    OpcodeFamilyInfo {
        family: "cast",
        obligations: "narrowing range; float->int saturating",
        llvm: "trunc/zext/sext/fptosi.sat",
    },
    OpcodeFamilyInfo {
        family: "alloc",
        obligations: "round_up_64(n*sizeof) <= 2^64-1",
        llvm: "calloc align 64 / alloca",
    },
    OpcodeFamilyInfo {
        family: "try_alloc",
        obligations: "same; returns Err(OutOfMemory)",
        llvm: "malloc + null check",
    },
    OpcodeFamilyInfo {
        family: "free",
        obligations: "region live",
        llvm: "free",
    },
    OpcodeFamilyInfo {
        family: "read",
        obligations: "Fin index, Public index",
        llvm: "load",
    },
    OpcodeFamilyInfo {
        family: "write",
        obligations: "Fin index, Public index",
        llvm: "store",
    },
    OpcodeFamilyInfo {
        family: "slice_view",
        obligations: "lo<=hi<=len",
        llvm: "getelementptr",
    },
    OpcodeFamilyInfo {
        family: "copy_slice",
        obligations: "non-overlap or move semantics",
        llvm: "llvm.memcpy",
    },
    OpcodeFamilyInfo {
        family: "reduce",
        obligations: "order specified; fast-mode monoid lemma",
        llvm: "tree/seq reduction",
    },
    OpcodeFamilyInfo {
        family: "ptr_load",
        obligations: "unsafe region, offset within bytes",
        llvm: "load",
    },
    OpcodeFamilyInfo {
        family: "ptr_store",
        obligations: "unsafe region, offset within bytes",
        llvm: "store",
    },
    OpcodeFamilyInfo {
        family: "volatile_load",
        obligations: "region + alignment",
        llvm: "load volatile",
    },
    OpcodeFamilyInfo {
        family: "atomic",
        obligations: "valid MemOrder",
        llvm: "atomicrmw/cmpxchg",
    },
    OpcodeFamilyInfo {
        family: "arc_new",
        obligations: "Send/Sync of T",
        llvm: "call __lat_arc_new",
    },
    OpcodeFamilyInfo {
        family: "chan_send",
        obligations: "Send(T)",
        llvm: "call __lat_chan_send",
    },
    OpcodeFamilyInfo {
        family: "construct",
        obligations: "visibility",
        llvm: "insertvalue/aggregate",
    },
    OpcodeFamilyInfo {
        family: "field",
        obligations: "visibility",
        llvm: "extractvalue/gep",
    },
    OpcodeFamilyInfo {
        family: "call",
        obligations: "effect/cost inclusion, residual equality",
        llvm: "call",
    },
    OpcodeFamilyInfo {
        family: "fold",
        obligations: "progress, invariant, cost",
        llvm: "loops with injected asserts removed",
    },
    OpcodeFamilyInfo {
        family: "par_join",
        obligations: "disjoint footprints, residual equality",
        llvm: "join (threads/tasks/sequential)",
    },
    OpcodeFamilyInfo {
        family: "spawn",
        obligations: "StrandCert: 'static + Send, token confinement",
        llvm: "call __lat_spawn",
    },
    OpcodeFamilyInfo {
        family: "send",
        obligations: "chor locality, escrow linearity",
        llvm: "call transport",
    },
    OpcodeFamilyInfo {
        family: "ffi_call",
        obligations: "FfiBoundaryCert",
        llvm: "declare + call",
    },
    OpcodeFamilyInfo {
        family: "grad",
        obligations: "diff target purity + Diff types",
        llvm: "generated VJP",
    },
    OpcodeFamilyInfo {
        family: "cap_check",
        obligations: "EffectCert (erased)",
        llvm: "(erased)",
    },
    OpcodeFamilyInfo {
        family: "assert",
        obligations: "ProofCert",
        llvm: "(erased)",
    },
];

/// The 8-tactic closed set (§2.5).
pub const TACTICS: &[&str] = &["auto", "lia", "bit", "set", "arr", "sep", "cong", "cost"];

/// Attributes of §2.1 (validated per-attribute by the parser).
pub const ATTRIBUTES: &[&str] = &[
    "cfg",
    "test",
    "export",
    "foreign",
    "bind",
    "blocking",
    "nonblocking",
    "replayable",
    "accepts_secret",
    "repr",
    "diff",
    "header_sentinel",
    "null_ptr",
    "c_len",
    "out",
    "example",
    "builtin",
    // `#[provider(k)]` on a trait: the trait is the provider trait of capability
    // kind `k` (`docs/design/TESTABILITY.md` §2a). The name is declared rather than
    // derived from the kind, because the library already spells them differently
    // (`rand` → `Draw`).
    "provider",
];

/// Derived predicates of §4.1.
pub const PREDICATES: &[&str] = &[
    "Copy", "Pod", "Send", "Sync", "Public", "CAbi", "Zeroize", "Diff",
];

/// The `#H`/wire/signature/package domain constants (§2.4, §1.3.7).
pub const DOMAIN_CANON: &[u8] = b"LATTICE_V3_CANON";
pub const DOMAIN_WIRE: &[u8] = b"LATTICE_WIRE_V3";
pub const DOMAIN_SIG: &[u8] = b"LATTICE_LATB_SIG_V3";
pub const DOMAIN_PKG_TREE: &[u8] = b"LATTICE_PKG_TREE_V3";
pub const DOMAIN_LOCK_REQ: &[u8] = b"LATTICE_LOCK_REQ_V3";
pub const FORMAT_VERSION: u32 = 3;
pub const LOCK_FORMAT: u32 = 1;

/// Editions accepted by a 3.0.6 toolchain (§1.2 normative defaults).
pub const SUPPORTED_EDITIONS: &[&str] =
    &["3.0", "3.0.1", "3.0.2", "3.0.3", "3.0.4", "3.0.5", "3.0.6"];

/// Punctuation helper used by the SSAF view.
pub fn delimiter_close(p: Punct) -> Punct {
    match p {
        Punct::LParen => Punct::RParen,
        Punct::LBracket => Punct::RBracket,
        Punct::LBrace => Punct::RBrace,
        other => other,
    }
}
