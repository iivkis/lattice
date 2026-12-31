//! Erasure: Core → LIR (SPEC §11.1).
//!
//! Total and mechanical. Ghost values disappear, tokens disappear, `assert`
//! disappears; everything else is emitted in the same order with values
//! renumbered. Any Core operation that LIR does not model structurally becomes a
//! `Runtime` primitive, so the interpreter and the LLVM backend see the same
//! program and nothing is silently dropped.

use crate::layout::{Layout, LayoutEnv};
use crate::lir::{
    FfiParamMode, LirField, LirFn, LirInstr, LirProgram, LirRegion, LirTerm, LirTy, LirValue,
};
use lattice_ast::core::{
    ArithKind, CallTarget, CoreFn, CoreInstr, CoreProgram, FloatTy, FnKind, LitVal, Op, PrimTy,
    RegionId, Terminator,
};
use lattice_ast::surface::{Type, TypeKind};
use lattice_ast::{Diagnostic, ErrorCode, Hash, Span, ValueId};
use std::collections::{BTreeMap, BTreeSet};

/// Erasure knobs. They are derived from the manifest and the Core item; they are
/// not user-facing switches that could weaken a check.
#[derive(Clone, Debug)]
pub struct EraseOptions {
    pub layout: LayoutEnv,
    /// Functions declared `#[export]` (they get C-ABI entries, §11.1).
    /// The set contains the internal LIR function name.
    pub exports: BTreeSet<String>,
    /// Optional C symbol spelling for an export. An attribute such as
    /// `#[export("uart_tx")]` names the external symbol, rather than changing
    /// the internal function name used by the VM and by call sites.
    pub export_symbols: BTreeMap<String, String>,
    /// Insert `ExplicitZeroize` for `Secret` temporaries (§11.1).
    pub zeroize_secrets: bool,
}

impl Default for EraseOptions {
    /// Zeroisation of `Secret` temporaries is unconditional (§11.1), so the
    /// default has it on; only tests turn it off to observe the difference.
    fn default() -> EraseOptions {
        EraseOptions {
            layout: LayoutEnv::default(),
            exports: BTreeSet::new(),
            export_symbols: BTreeMap::new(),
            zeroize_secrets: true,
        }
    }
}

impl EraseOptions {
    pub fn new(layout: LayoutEnv) -> EraseOptions {
        EraseOptions {
            layout,
            exports: BTreeSet::new(),
            export_symbols: BTreeMap::new(),
            zeroize_secrets: true,
        }
    }
}

/// What erasure did, for `lat stats` and the review log.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EraseReport {
    pub functions: usize,
    pub dropped_ghost_ops: usize,
    pub dropped_token_params: usize,
    pub dropped_token_ops: usize,
    pub dropped_indices: usize,
    pub zeroized: usize,
    pub promoted_arrays: usize,
    pub poll_functions: usize,
    pub runtime_primitives: usize,
    /// Known enum layouts that could not be resolved. These are errors, not
    /// permission to emit a partial function or an opaque fallback layout.
    pub layout_errors: Vec<String>,
}

/// Is this type gone after erasure? (§11.1)
pub fn is_erased_type(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Unit | TypeKind::Never => true,
        TypeKind::Path { path, .. } => {
            let name = path.segments.last().map(|i| i.name.as_str()).unwrap_or("");
            matches!(
                name,
                "Cap"
                    | "LockLevel"
                    | "Region"
                    | "CellTicket"
                    | "Escrow"
                    | "Mmio"
                    | "Nat"
                    | "Fin"
                    | "Prop"
                    | "Proof"
            )
        }
        TypeKind::Own(inner) => is_erased_type(inner),
        _ => false,
    }
}

/// A type known to have no runtime representation in a value position.
///
/// This is deliberately narrower than `stored_lir_ty(...) == None`: unknown
/// runtime pseudo-types such as `variant` use the historical opaque fallback
/// and must not be erased merely because their layout is unavailable. `Fin`
/// and `Nat` are different from tokens here: a stored or returned occurrence
/// has the §4.1 `u64` representation, even though their type-only occurrences
/// are erased by `is_erased_type`.
pub(crate) fn definitely_erased_type(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Unit | TypeKind::Never => true,
        TypeKind::Path { path, args } => {
            let Some(name) = path.segments.last().map(|id| id.name.as_str()) else {
                return false;
            };
            if matches!(name, "Fin" | "Nat") {
                return false;
            }
            if matches!(
                name,
                "Cap"
                    | "LockLevel"
                    | "Region"
                    | "CellTicket"
                    | "Escrow"
                    | "Mmio"
                    | "Prop"
                    | "Proof"
            ) {
                return true;
            }
            if name == "Secret" {
                return args.iter().any(|arg| match arg {
                    lattice_ast::surface::TypeArg::Type(inner) => definitely_erased_type(inner),
                    _ => false,
                });
            }
            false
        }
        TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } => definitely_erased_type(inner),
        _ => false,
    }
}

fn prim_ty(p: PrimTy) -> LirTy {
    match p {
        PrimTy::I8 => LirTy::int(8, true),
        PrimTy::I16 => LirTy::int(16, true),
        PrimTy::I32 => LirTy::int(32, true),
        PrimTy::I64 | PrimTy::Isize => LirTy::int(64, true),
        PrimTy::U8 => LirTy::int(8, false),
        PrimTy::U16 => LirTy::int(16, false),
        PrimTy::U32 => LirTy::int(32, false),
        PrimTy::U64 | PrimTy::Usize => LirTy::int(64, false),
        PrimTy::Bool => LirTy::Bool,
        PrimTy::Char => LirTy::int(32, false),
    }
}

/// The LIR type a literal carries.
fn lit_ty(l: &LitVal) -> LirTy {
    match l {
        LitVal::Int(_) => LirTy::int(64, true),
        LitVal::Float(_) => LirTy::float(FloatTy::F64),
        LitVal::Bool(_) => LirTy::Bool,
        LitVal::Char(_) => LirTy::int(32, false),
        LitVal::Unit => LirTy::Unit,
        LitVal::Str(_) => LirTy::Slice {
            elem: Box::new(LirTy::int(8, false)),
            mutable: false,
            text: true,
        },
        LitVal::Bytes(_) => LirTy::Slice {
            elem: Box::new(LirTy::int(8, false)),
            mutable: false,
            text: false,
        },
        // A symbol and a hash literal are also enum tags, where the value is the
        // tag slot and not a view on text (D-01.5).
        LitVal::Hash(_) | LitVal::Sym(_) => LirTy::Ptr {
            to: Box::new(LirTy::int(8, false)),
            mutable: false,
        },
    }
}

/// A Core type *name* as a LIR type. Unknown names keep the erased-to-pointer
/// width, so two erasures of the same Core function always agree.
fn ty_name(name: &str) -> LirTy {
    match name {
        // The C aliases take their C signedness here (`ffi_lir_ty`): without
        // these arms a cast keyed `c_int` fell through to the `u64` default,
        // so `rc != 0` over a `c_int` compared an `i32` load against an
        // identity-cast `i64` literal and the module did not assemble.
        "c_int" => LirTy::int(32, true),
        "c_uint" => LirTy::int(32, false),
        "c_long" => LirTy::int(64, true),
        "c_ulong" => LirTy::int(64, false),
        "c_size_t" => LirTy::int(64, false),
        "c_ssize_t" => LirTy::int(64, true),
        "i8" => LirTy::int(8, true),
        "i16" => LirTy::int(16, true),
        "i32" => LirTy::int(32, true),
        "i64" | "isize" => LirTy::int(64, true),
        "u8" => LirTy::int(8, false),
        "u16" => LirTy::int(16, false),
        "u32" => LirTy::int(32, false),
        "u64" | "usize" => LirTy::int(64, false),
        "f16" => LirTy::float(FloatTy::F16),
        "bf16" => LirTy::float(FloatTy::BF16),
        "f32" => LirTy::float(FloatTy::F32),
        "f64" => LirTy::float(FloatTy::F64),
        "bool" => LirTy::Bool,
        "char" => LirTy::int(32, false),
        _ => LirTy::u64(),
    }
}

fn float_ty(f: FloatTy) -> LirTy {
    LirTy::float(f)
}

/// The LIR type of a Core type *key* (`Op::Read { ty }` carries
/// `type_key(&elem_ty)`, a string, not a `Type`).
///
/// A primitive key is a machine scalar: `u64` must be `i64` in the IR, because
/// `load ptr` for a `u64` element is not merely ugly — clang rejects the module
/// (`ret i64 %v` where `%v` is `ptr`). Keys that are not primitives (aggregates,
/// `own`/`&` forms) keep the 8-byte opaque slot they had, which the backend
/// passes as `ptr`.
fn elem_lir_ty(key: &str) -> LirTy {
    // An enum tag's stored form is the symbol pointer the constructor
    // writes (`constructor_parts` spells it `Ptr`): a read must load that
    // pointer back. Spelling it as an opaque `Struct` here made the LLVM
    // inline arm take the slot's address instead, and every tag
    // comparison read false (D-31 successor fix, 2026-12-30).
    if key == "variant" {
        return LirTy::Ptr {
            to: Box::new(LirTy::int(8, false)),
            mutable: false,
        };
    }
    const PRIMS: &[&str] = &[
        "i8",
        "i16",
        "i32",
        "i64",
        "isize",
        "u8",
        "u16",
        "u32",
        "u64",
        "usize",
        "f16",
        "bf16",
        "f32",
        "f64",
        "bool",
        "char",
        "c_int",
        "c_uint",
        "c_long",
        "c_ulong",
        "c_size_t",
        "c_ssize_t",
    ];
    if PRIMS.contains(&key) {
        ty_name(key)
    } else {
        LirTy::Struct {
            name: key.to_string(),
            size: 8,
            align: 8,
        }
    }
}

/// The `Arr { elem, len }` shape of a type key spelled `Arr[T, n]`.
///
/// `None` unless both parts are closed and the element has a size: a copy whose
/// byte count is not known must not be guessed (that is the difference between a
/// value and a wrong value).
fn array_key_lir_ty(key: &str) -> Option<LirTy> {
    let inner = key.strip_prefix("Arr[")?.strip_suffix(']')?;
    let (elem, len) = inner.split_once(',')?;
    let elem = elem_lir_ty(elem.trim());
    if matches!(elem, LirTy::Struct { .. }) {
        // An element this erasure only knows as an opaque word cannot be copied
        // by size; the array is not closed.
        return None;
    }
    let len: u32 = len.trim().parse().ok()?;
    Some(LirTy::Arr {
        elem: Box::new(elem),
        len,
    })
}

/// The runtime representation of a type that erases *unless a value is used*:
/// §4.1 gives `Fin[n]` and `Nat` a `u64` representation, and §11.1 erases them
/// only when nothing observes the value. `None` here means "no runtime
/// representation at all", which is the case for capabilities, proofs and
/// regions — those never survive, whatever they are used in.
fn runtime_ty(ty: &Type) -> Option<LirTy> {
    match &ty.kind {
        TypeKind::Path { path, .. } => {
            let name = path.segments.last()?.name.as_str();
            match name {
                "Fin" | "Nat" => Some(LirTy::int(64, false)),
                _ => None,
            }
        }
        TypeKind::Own(inner) => runtime_ty(inner),
        _ => None,
    }
}

/// Ops whose instruction (and therefore whose result value) does not exist in
/// LIR. Their operands are proof- or placement-level uses, so they do not make
/// an otherwise-ghost value runtime-observable.
fn vanishes(op: &Op) -> bool {
    matches!(
        op,
        Op::Ghost { .. }
            | Op::Assert { .. }
            | Op::CapCheck { .. }
            | Op::Unreachable
            | Op::Send { .. }
            | Op::SendTag { .. }
            | Op::FoldDone
    )
}

fn array_lir_ty(args: &[lattice_ast::surface::TypeArg], env: &LayoutEnv) -> Option<LirTy> {
    let elem = match args.first() {
        Some(lattice_ast::surface::TypeArg::Type(t)) => stored_lir_ty(t, env)?,
        _ => return None,
    };
    let len = match args.get(1) {
        Some(lattice_ast::surface::TypeArg::Const(e)) => crate::layout::const_u32(e)?,
        Some(lattice_ast::surface::TypeArg::Type(t)) => {
            // The parser accepts a bare path as a type argument. It is a closed
            // length only when that path is literally numeric; a generic `n` is
            // not silently changed to zero (L6).
            match &t.kind {
                TypeKind::Path { path, args } if args.is_empty() => {
                    path.segments.last()?.name.parse::<u32>().ok()?
                }
                _ => return None,
            }
        }
        _ => return None,
    };
    Some(LirTy::Arr {
        elem: Box::new(elem),
        len,
    })
}

fn struct_lir_ty(name: &str, ty: &Type, env: &LayoutEnv) -> Option<LirTy> {
    // `name` is the rendered path; the head spelling is the fallback for
    // environments built programmatically under bare names.
    let last = name.rsplit("::").next().unwrap_or(name);
    if let Some(fields) = struct_fields(ty, env) {
        let mut layouts = Vec::new();
        for (i, field) in fields.iter().enumerate() {
            // Zero-sized tokens do not occupy a field in the erased aggregate.
            // Fin/Nat are different: a stored occurrence is a u64 value.
            if definitely_erased_type(field) {
                continue;
            }
            let ft = stored_lir_ty(field, env)?;
            layouts.push((i as u32, Layout::new(ft.size()?, ft.align()?)));
        }
        let layout = Layout::aggregate(&layouts);
        return Some(LirTy::Struct {
            name: name.to_string(),
            size: layout.size,
            align: layout.align,
        });
    }
    if let Some(layout) = env.fixed.get(name).or_else(|| env.fixed.get(last)) {
        return Some(LirTy::Struct {
            name: name.to_string(),
            size: layout.size,
            align: layout.align,
        });
    }
    // Source enums carry a tag and the active variant's payload. Use the
    // largest variant layout for the opaque region slot; `Project` below uses
    // the active variant's exact field offsets. Programmatically constructed
    // aggregates without variant metadata retain the historical one-word
    // fallback.
    if env.enum_variants.contains_key(name) || env.enum_variants.contains_key(last) {
        // A known enum must have a computable variant layout. Falling back to
        // an opaque word here would hide an unclosed type/const argument and
        // make later projections look valid when they are not.
        let layout = enum_layout(ty, env)?;
        return Some(LirTy::Struct {
            name: name.to_string(),
            size: layout.size,
            align: layout.align,
        });
    }
    if env.aggregates.contains(name) || env.aggregates.contains(last) {
        let layout = env.layout(ty).unwrap_or(Layout::new(8, 8));
        return Some(LirTy::Struct {
            name: name.to_string(),
            size: layout.size,
            align: layout.align,
        });
    }
    None
}

/// The LIR type of a Core type, or `None` when it is erased.
pub fn lir_ty(ty: &Type, env: &LayoutEnv) -> Option<LirTy> {
    if is_erased_type(ty) {
        return None;
    }
    match &ty.kind {
        TypeKind::Path { path, args } => {
            let name = path.segments.last()?.name.clone();
            Some(match name.as_str() {
                "bool" => LirTy::Bool,
                "char" => LirTy::int(32, false),
                "u8" => LirTy::int(8, false),
                "i8" => LirTy::int(8, true),
                "u16" => LirTy::int(16, false),
                "i16" => LirTy::int(16, true),
                "u32" => LirTy::int(32, false),
                "i32" | "c_int" | "c_uint" => LirTy::int(32, true),
                // Channel endpoints (D-104 phase 2) are machine-int handles
                // below LIR, exactly like `Fin`/`Nat` below `stored_lir_ty`:
                // without a slot type here, erasure would drop every
                // parameter and operand that mentions them.
                "u64" | "c_size_t" | "c_ssize_t" | "usize" | "Sender" | "Receiver" | "Scope"
                | "JoinHandle" | "Conn" | "Listener" => LirTy::int(64, false),
                "i64" | "isize" | "c_long" | "c_ulong" => LirTy::int(64, true),
                // A callable value (D-93 option (b)) is one machine word: the
                // VM stores the callee's index in the program's function table,
                // the native backend stores its address. Nothing in the language
                // inspects the word — it is opaque, and only `call_value` reads
                // it — so the two backends may disagree about its contents while
                // agreeing about its size and about every observable answer.
                "FnPtr" => LirTy::int(64, false),
                "u128" => LirTy::int(128, false),
                "i128" => LirTy::int(128, true),
                "f16" => LirTy::float(FloatTy::F16),
                "bf16" => LirTy::float(FloatTy::BF16),
                "f32" => LirTy::float(FloatTy::F32),
                "f64" => LirTy::float(FloatTy::F64),
                // `&str` is a view of bytes, with the one bit that says the
                // bytes are text (D-01.4/D-01.5).
                "Str" | "str" => LirTy::Slice {
                    elem: Box::new(LirTy::int(8, false)),
                    mutable: false,
                    text: true,
                },
                "CStr" | "String" | "Vec" | "VecDeque" | "DynVec" | "Box" | "Ptr" => LirTy::Ptr {
                    to: Box::new(LirTy::int(8, false)),
                    mutable: false,
                },
                "StringBuf" | "ByteBuf" => LirTy::Ptr {
                    to: Box::new(LirTy::int(8, false)),
                    mutable: true,
                },
                "Arr" => return array_lir_ty(args, env),
                "Secret" => match args.first() {
                    Some(lattice_ast::surface::TypeArg::Type(t)) => stored_lir_ty(t, env)?,
                    _ => return None,
                },
                _ => {
                    let full = path_key(ty);
                    return struct_lir_ty(&full, ty, env);
                }
            })
        }
        TypeKind::Borrow { mutable, inner, .. } => borrow_lir_ty(inner, *mutable, env),
        // A slice is its own representation: an address *and* a live length.
        // A borrow of a slice adds nothing, so `&[T]` and `[T]` erase the same.
        TypeKind::Slice(element) => Some(LirTy::Slice {
            elem: Box::new(stored_lir_ty(element, env)?),
            mutable: false,
            text: false,
        }),
        TypeKind::Tuple(ts) => {
            let mut layouts = Vec::new();
            for (i, t) in ts.iter().enumerate() {
                if definitely_erased_type(t) {
                    continue;
                }
                let lt = stored_lir_ty(t, env)?;
                layouts.push((i as u32, Layout::new(lt.size()?, lt.align()?)));
            }
            let layout = Layout::aggregate(&layouts);
            Some(LirTy::Struct {
                name: tuple_name(ts.len()),
                size: layout.size,
                align: layout.align,
            })
        }
        TypeKind::Own(inner) => stored_lir_ty(inner, env),
        _ => None,
    }
}

/// Type of a value in a runtime position. Unlike a type-only `Fin`/`Nat`, a
/// stored field, returned value, or runtime argument has a `u64` representation.
/// Scalar borrow modes currently reuse their operand in Surface lowering.
/// Keep the LIR type consistent with that representation instead of labelling
/// an integer SSA value as `ptr`. Aggregates retain the existing pointer
/// representation; this is not a general runtime-reference implementation.
fn borrow_lir_ty(inner: &Type, mutable: bool, env: &LayoutEnv) -> Option<LirTy> {
    let to = stored_lir_ty(inner, env)?;
    match to {
        LirTy::Int { .. } | LirTy::Float { .. } | LirTy::Bool => Some(to),
        // `&[T]` is a slice value: the borrow of a slice carries no second
        // indirection, only mutability.
        LirTy::Slice { elem, text, .. } => Some(LirTy::Slice {
            elem,
            mutable,
            text,
        }),
        _ => Some(LirTy::Ptr {
            to: Box::new(to),
            mutable,
        }),
    }
}

/// Whether a view is text. The answer comes from the declared type of the
/// result — `&str` says text, `&[T]` says bytes — and never from the bytes
/// themselves (D-01.5).
fn view_is_text(ins: &CoreInstr, env: &LayoutEnv) -> bool {
    ins.result_ty
        .as_ref()
        .and_then(|t| stored_lir_ty(t, env))
        .is_some_and(|t| matches!(t, LirTy::Slice { text: true, .. }))
}

/// The element type of a slice view: the `T` of the result's `&[T]`.
fn view_element_ty(ins: &CoreInstr, env: &LayoutEnv) -> Option<LirTy> {
    let mut ty = ins.result_ty.as_ref()?;
    loop {
        match &ty.kind {
            TypeKind::Borrow { inner, .. } | TypeKind::Own(inner) => ty = inner.as_ref(),
            TypeKind::Slice(element) => return stored_lir_ty(element, env),
            _ => return None,
        }
    }
}

/// The LIR type a bind parameter crosses the C boundary with (§7.2, D-105).
///
/// Distinct from [`stored_lir_ty`] in exactly the places the C ABI is:
/// a borrow crosses as a pointer (the language's by-value `&scalar`
/// representation is not an ABI), an `own` crosses as its payload, and the
/// `c_*` aliases take their C signedness (`lir_ty` spells `c_uint` signed).
pub fn ffi_lir_ty(ty: &Type, env: &LayoutEnv) -> Option<LirTy> {
    use lattice_ast::surface::TypeKind;
    match &ty.kind {
        TypeKind::Borrow { inner, .. } => {
            // `&CStr`/`&String` and friends are already pointer-shaped in
            // LIR; a second indirection would declare `char**` for a `char*`.
            if matches!(
                head_name_of(inner).as_str(),
                "CStr" | "String" | "Vec" | "Box" | "Ptr"
            ) {
                return Some(LirTy::Ptr {
                    to: Box::new(LirTy::int(8, false)),
                    mutable: false,
                });
            }
            Some(LirTy::Ptr {
                to: Box::new(ffi_lir_ty(inner, env)?),
                mutable: false,
            })
        }
        TypeKind::Own(inner) => ffi_lir_ty(inner, env),
        TypeKind::Path { path, .. } => {
            let name = path.segments.last()?.name.as_str();
            Some(match name {
                "c_int" => LirTy::int(32, true),
                "c_uint" => LirTy::int(32, false),
                "c_long" => LirTy::int(64, true),
                "c_ulong" => LirTy::int(64, false),
                "c_size_t" => LirTy::int(64, false),
                "c_ssize_t" => LirTy::int(64, true),
                _ => stored_lir_ty(ty, env)?,
            })
        }
        _ => stored_lir_ty(ty, env),
    }
}

fn head_name_of(ty: &Type) -> String {
    use lattice_ast::surface::TypeKind;
    match &ty.kind {
        TypeKind::Path { path, .. } => path
            .segments
            .last()
            .map(|i| i.name.clone())
            .unwrap_or_default(),
        TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } => head_name_of(inner),
        _ => String::new(),
    }
}

/// Whether a bind parameter head already *is* a C pointer in LIR
/// (`&CStr`, `own String`, …), so the operand crosses directly.
fn ffi_ptr_shaped(head: &str) -> bool {
    matches!(head, "CStr" | "String" | "StringBuf" | "ByteBuf" | "Ptr")
}

/// How one declared bind parameter becomes its C argument (§7.2, D-105).
/// Mirrors the shape rules lowering enforces; anything exotic lands on
/// `Value`/`PtrDirect` and is refused by the executors' own checks rather
/// than silently mis-marshalled here.
fn ffi_mode(ty: &Type, env: &LayoutEnv) -> FfiParamMode {
    match &ty.kind {
        TypeKind::Borrow { inner, .. } => {
            let head = head_name_of(inner);
            if ffi_ptr_shaped(&head) {
                return FfiParamMode::PtrDirect;
            }
            if env.foreign.contains(&head) {
                return FfiParamMode::HandleDeref;
            }
            match stored_lir_ty(inner, env) {
                Some(LirTy::Int { .. } | LirTy::Float { .. } | LirTy::Bool) => {
                    FfiParamMode::RefCell
                }
                // An aggregate borrow crosses as its image address.
                _ => FfiParamMode::PtrDirect,
            }
        }
        TypeKind::Own(inner) => ffi_mode_value(inner, env),
        _ => ffi_mode_value(ty, env),
    }
}

fn ffi_mode_value(ty: &Type, env: &LayoutEnv) -> FfiParamMode {
    let _ = env;
    match &ty.kind {
        TypeKind::Own(inner) => ffi_mode_value(inner, env),
        _ if ffi_ptr_shaped(&head_name_of(ty)) => FfiParamMode::PtrDirect,
        _ => FfiParamMode::Value,
    }
}

pub fn stored_lir_ty(ty: &Type, env: &LayoutEnv) -> Option<LirTy> {
    if matches!(&ty.kind, TypeKind::Path { path, .. }
        if matches!(path.segments.last().map(|i| i.name.as_str()), Some("Fin" | "Nat")))
    {
        return Some(LirTy::u64());
    }
    // A `#[foreign]` handle is stored as the one machine word it crosses
    // the C boundary as (§7.2): without a stored type erasure dropped
    // every value that mentions one, which is why no bind result could
    // ever be typed (D-105).
    if let TypeKind::Path { path, .. } = &ty.kind {
        if let Some(head) = path.segments.last().map(|i| i.name.as_str()) {
            let qualified = path
                .segments
                .iter()
                .map(|i| i.name.as_str())
                .collect::<Vec<_>>()
                .join("::");
            if env.foreign.contains(head) || env.foreign.contains(&qualified) {
                return Some(LirTy::int(64, false));
            }
        }
    }
    match &ty.kind {
        TypeKind::Own(inner) => stored_lir_ty(inner, env),
        TypeKind::Borrow { mutable, inner, .. } => borrow_lir_ty(inner, *mutable, env),
        TypeKind::Path { .. } => lir_ty(ty, env),
        TypeKind::Tuple(_) => lir_ty(ty, env),
        _ => lir_ty(ty, env),
    }
}

fn tuple_name(arity: usize) -> String {
    format!("tuple{arity}")
}

/// The `Secret` wrapper is transparent in LIR but its temporaries must be
/// zeroised, so erasure tracks them by value.
pub fn is_secret(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Path { path, .. } => path
            .segments
            .last()
            .map(|i| i.name == "Secret")
            .unwrap_or(false),
        _ => false,
    }
}

/// Types attached to Core values by lowering. Parameters and region parameters
/// carry their declarations; instruction results carry the metadata added at
/// the corresponding lowering site.
/// Parameter value ids in declaration order, using ghost notes when present
/// and the same used-minus-defined positional convention as `remap_params` for
/// hand-built Core. Keeping this in one place lets type-directed lowering (including
/// scalar reductions) work without requiring ghost notes in test Core programs.
fn parameter_candidates(core: &CoreFn) -> Vec<ValueId> {
    if let Some(ids) = ghost_param_ids(core) {
        return ids;
    }
    let mut defined = BTreeSet::new();
    let mut used = BTreeSet::new();
    for r in &core.regions {
        for (v, _) in &r.params {
            defined.insert(*v);
        }
        for ins in &r.instrs {
            if let Some(v) = ins.result {
                defined.insert(v);
            }
            used.extend(ins.operands.iter().copied());
        }
        match &r.term {
            Terminator::Br {
                cond,
                then_args,
                else_args,
                ..
            } => {
                used.insert(*cond);
                used.extend(then_args.iter().copied());
                used.extend(else_args.iter().copied());
            }
            Terminator::Jmp { args, .. } => used.extend(args.iter().copied()),
            Terminator::Ret(vs, _) | Terminator::Yield(vs, ..) | Terminator::Stop(vs) => {
                used.extend(vs.iter().copied());
            }
            _ => {}
        }
    }
    used.difference(&defined).copied().collect()
}

fn core_value_types(core: &CoreFn) -> BTreeMap<ValueId, Type> {
    let mut out = BTreeMap::new();
    for (id, p) in parameter_candidates(core).into_iter().zip(&core.params) {
        out.insert(id, p.ty.clone());
    }
    for r in &core.regions {
        for (v, ty) in &r.params {
            out.entry(*v).or_insert_with(|| ty.clone());
        }
        for ins in &r.instrs {
            if let (Some(v), Some(ty)) = (ins.result, &ins.result_ty) {
                out.insert(v, ty.clone());
            }
            if let (Some(v), Some(sig)) = (ins.result, &ins.signature) {
                if let Some(ty) = sig.rets.first() {
                    out.entry(v).or_insert_with(|| ty.clone());
                }
            }
        }
    }
    out
}

fn strip_value_mode(ty: &Type) -> &Type {
    match &ty.kind {
        TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } => strip_value_mode(inner),
        _ => ty,
    }
}

/// Collection element for the scalar reduction lowering. Aggregate/tensor
/// operands deliberately do not get a fabricated scalar type: they remain on
/// the explicit runtime fallback until their representation is lowered.
fn collection_element(ty: &Type) -> Option<&Type> {
    match &ty.strip_mode().kind {
        TypeKind::Slice(inner) => Some(inner),
        TypeKind::Path { path, args } => {
            if !matches!(
                path.segments.last().map(|id| id.name.as_str()),
                Some("Arr" | "Vec")
            ) {
                return None;
            }
            args.iter().find_map(|arg| match arg {
                lattice_ast::surface::TypeArg::Type(ty) => Some(ty),
                _ => None,
            })
        }
        _ => None,
    }
}

/// Type of a structured scalar reduction. `None` means that erasure must keep
/// the old explicit runtime fallback rather than inventing an operand type.
fn reduction_ty(
    ins: &CoreInstr,
    value_types: &BTreeMap<ValueId, Type>,
    opts: &EraseOptions,
) -> Option<LirTy> {
    let operands = ins
        .operands
        .iter()
        .map(|value| value_types.get(value))
        .collect::<Option<Vec<_>>>()?;
    if operands.iter().any(|ty| collection_element(ty).is_some()) {
        return None;
    }
    let candidate = ins
        .result_ty
        .as_ref()
        .or_else(|| operands.first().copied())?;
    let ty = stored_lir_ty(candidate, &opts.layout)?;
    match ty {
        LirTy::Int { .. } | LirTy::Float { .. } => Some(ty),
        _ => None,
    }
}

fn struct_fields(ty: &Type, env: &LayoutEnv) -> Option<Vec<Type>> {
    let stripped = strip_value_mode(ty);
    let TypeKind::Path { path, args } = &stripped.kind else {
        return None;
    };
    let name = path.segments.last()?.name.as_str();
    let full = path
        .segments
        .iter()
        .map(|i| i.name.as_str())
        .collect::<Vec<_>>()
        .join("::");
    let (_, fields) = env.structs.get(&full).or_else(|| env.structs.get(name))?;
    let substitutions: BTreeMap<String, lattice_ast::surface::TypeArg> = env
        .struct_generics
        .get(&full)
        .or_else(|| env.struct_generics.get(name))
        .into_iter()
        .flatten()
        .zip(args)
        .map(|(name, arg)| (name.clone(), arg.clone()))
        .collect();
    Some(
        fields
            .iter()
            .map(|field| substitute_enum_type(field, &substitutions))
            .collect(),
    )
}

fn aggregate_fields<'a>(ty: &'a Type, env: &'a LayoutEnv) -> Option<Vec<Type>> {
    match &strip_value_mode(ty).kind {
        TypeKind::Tuple(fields) => Some(fields.clone()),
        TypeKind::Path { .. } => struct_fields(ty, env),
        _ => None,
    }
}

/// The rendered path of a nominal type (`inner::Mem`): the key erasure
/// resolves layouts by, before falling back to the head spelling (D-119).
fn path_key(ty: &Type) -> String {
    match &strip_value_mode(ty).kind {
        TypeKind::Path { path, .. } => path
            .segments
            .iter()
            .map(|i| i.name.as_str())
            .collect::<Vec<_>>()
            .join("::"),
        _ => String::new(),
    }
}

fn enum_type_name(ty: &Type) -> Option<&str> {
    match &strip_value_mode(ty).kind {
        TypeKind::Path { path, .. } => path.segments.last().map(|id| id.name.as_str()),
        _ => None,
    }
}

/// Evaluate the closed integer fragment used by const-generic array lengths.
/// Keeping this small and total is intentional: an unsupported expression stays
/// unresolved and therefore cannot acquire a fabricated LIR layout.
fn eval_enum_const(
    expr: &lattice_ast::surface::Expr,
    substitutions: &BTreeMap<String, lattice_ast::surface::TypeArg>,
) -> Option<i128> {
    eval_enum_const_inner(expr, substitutions, 0)
}

fn eval_enum_const_inner(
    expr: &lattice_ast::surface::Expr,
    substitutions: &BTreeMap<String, lattice_ast::surface::TypeArg>,
    depth: usize,
) -> Option<i128> {
    // A symbolic instantiation such as `E[n]` can map a name to itself. Bound
    // recursion so that case is rejected as unresolved, never overflows the
    // compiler stack or becomes a numeric guess.
    if depth > 32 {
        return None;
    }
    use lattice_ast::surface::{BinOp, ExprKind, Lit, UnOp};
    match &expr.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(*value),
        ExprKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
            match substitutions.get(&path.segments[0].name)? {
                lattice_ast::surface::TypeArg::Const(expr) => {
                    eval_enum_const_inner(expr, substitutions, depth + 1)
                }
                lattice_ast::surface::TypeArg::Type(ty) => match &ty.kind {
                    TypeKind::Path { path, args }
                        if args.is_empty() && path.segments.len() == 1 =>
                    {
                        path.segments[0].name.parse::<i128>().ok()
                    }
                    _ => None,
                },
                _ => None,
            }
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => eval_enum_const_inner(expr, substitutions, depth + 1)?.checked_neg(),
        ExprKind::Binary { op, lhs, rhs } => {
            let lhs = eval_enum_const_inner(lhs, substitutions, depth + 1)?;
            let rhs = eval_enum_const_inner(rhs, substitutions, depth + 1)?;
            match op {
                BinOp::Add => lhs.checked_add(rhs),
                BinOp::Sub => lhs.checked_sub(rhs),
                BinOp::Mul => lhs.checked_mul(rhs),
                BinOp::Div => lhs.checked_div(rhs),
                BinOp::Rem => lhs.checked_rem(rhs),
                BinOp::BitAnd => Some(lhs & rhs),
                BinOp::BitOr => Some(lhs | rhs),
                BinOp::BitXor => Some(lhs ^ rhs),
                BinOp::Shl => lhs.checked_shl(u32::try_from(rhs).ok()?),
                BinOp::Shr => lhs.checked_shr(u32::try_from(rhs).ok()?),
                _ => None,
            }
        }
        _ => None,
    }
}

fn enum_const_literal(
    expr: &lattice_ast::surface::Expr,
    value: i128,
) -> lattice_ast::surface::Expr {
    lattice_ast::surface::Expr::new(
        lattice_ast::surface::ExprKind::Lit(lattice_ast::surface::Lit::Int {
            value,
            suffix: None,
        }),
        expr.span,
    )
}

/// Substitute both type and const arguments of a concrete enum into its
/// declared payload types. This is deliberately local to LIR: `lattice-lir`
/// must not depend on the surface expander. In particular, `Arr[u8, n]` must
/// become `Arr[u8, 2]` for `E[2]`; leaving `n` in place would make the layout
/// unknowable rather than license an opaque fallback.
fn substitute_enum_type(
    ty: &Type,
    substitutions: &BTreeMap<String, lattice_ast::surface::TypeArg>,
) -> Type {
    use lattice_ast::surface::TypeArg;
    fn argument(arg: &TypeArg, substitutions: &BTreeMap<String, TypeArg>) -> TypeArg {
        match arg {
            TypeArg::Type(inner) => {
                if let TypeKind::Path { path, args } = &inner.kind {
                    if args.is_empty() && path.segments.len() == 1 {
                        if let Some(replacement) = substitutions.get(&path.segments[0].name) {
                            return replacement.clone();
                        }
                    }
                }
                TypeArg::Type(substitute_enum_type(inner, substitutions))
            }
            TypeArg::Const(expr) => {
                if let Some(value) = eval_enum_const(expr, substitutions) {
                    TypeArg::Const(enum_const_literal(expr, value))
                } else {
                    arg.clone()
                }
            }
            TypeArg::Range(lo, hi) => {
                let lo = eval_enum_const(lo, substitutions)
                    .map(|value| enum_const_literal(lo, value))
                    .unwrap_or_else(|| lo.clone());
                let hi = hi.as_ref().map(|expr| {
                    eval_enum_const(expr, substitutions)
                        .map(|value| enum_const_literal(expr, value))
                        .unwrap_or_else(|| expr.clone())
                });
                TypeArg::Range(lo, hi)
            }
            other => other.clone(),
        }
    }

    match &ty.kind {
        TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
            match substitutions.get(&path.segments[0].name) {
                Some(TypeArg::Type(replacement)) => replacement.clone(),
                _ => ty.clone(),
            }
        }
        TypeKind::Path { path, args } => Type::new(
            TypeKind::Path {
                path: path.clone(),
                args: args
                    .iter()
                    .map(|arg| argument(arg, substitutions))
                    .collect(),
            },
            ty.span,
        ),
        TypeKind::Own(inner) => Type::new(
            TypeKind::Own(Box::new(substitute_enum_type(inner, substitutions))),
            ty.span,
        ),
        TypeKind::Borrow {
            lifetime,
            mutable,
            inner,
        } => Type::new(
            TypeKind::Borrow {
                lifetime: lifetime.clone(),
                mutable: *mutable,
                inner: Box::new(substitute_enum_type(inner, substitutions)),
            },
            ty.span,
        ),
        TypeKind::Tuple(fields) => Type::new(
            TypeKind::Tuple(
                fields
                    .iter()
                    .map(|field| substitute_enum_type(field, substitutions))
                    .collect(),
            ),
            ty.span,
        ),
        TypeKind::Slice(inner) => Type::new(
            TypeKind::Slice(Box::new(substitute_enum_type(inner, substitutions))),
            ty.span,
        ),
        _ => ty.clone(),
    }
}

/// Return the selected variant's payload types after substituting concrete
/// enum arguments. `None` means that the variant is ambiguous or unknown; it
/// is not permission to use another variant's layout.
fn enum_variant_fields(ty: &Type, variant: Option<&str>, env: &LayoutEnv) -> Option<Vec<Type>> {
    let stripped = strip_value_mode(ty);
    let name = enum_type_name(stripped)?;
    let variants = env
        .enum_variants
        .get(&path_key(stripped))
        .or_else(|| env.enum_variants.get(name))?;
    let fields = match variant {
        Some(variant) => variants
            .iter()
            .find(|(name, _)| name == variant)
            .map(|(_, fields)| fields)?,
        None if variants.len() == 1 => &variants[0].1,
        None => return None,
    };
    let args = match &stripped.kind {
        TypeKind::Path { args, .. } => args.as_slice(),
        _ => &[],
    };
    let substitutions: BTreeMap<String, lattice_ast::surface::TypeArg> = env
        .enum_generics
        .get(name)
        .into_iter()
        .flatten()
        .zip(args)
        .map(|(name, arg)| (name.clone(), arg.clone()))
        .collect();
    Some(
        fields
            .iter()
            .map(|field| substitute_enum_type(field, &substitutions))
            .collect(),
    )
}

/// Layout of the payload portion of one variant. The tag occupies the first
/// eight-byte machine slot. Each returned entry is `(source payload index,
/// byte offset, erased type)`; erased fields consume neither an offset nor a
/// VM aggregate slot.
type EnumPayloadLayout = (Vec<(u32, u32, LirTy)>, Layout);

fn enum_payload_layout(fields: &[Type], env: &LayoutEnv) -> Option<EnumPayloadLayout> {
    let mut offset = 8u32;
    let mut align = 8u32;
    let mut retained = Vec::new();
    for (index, field) in fields.iter().enumerate() {
        if definitely_erased_type(field) {
            continue;
        }
        let field_lir = stored_lir_ty(field, env)?;
        let layout = Layout::new(field_lir.size()?, field_lir.align()?);
        align = align.max(layout.align);
        offset = Layout::round_up(offset, layout.align);
        retained.push((index as u32, offset, field_lir));
        offset = offset.checked_add(layout.size)?;
    }
    Some((
        retained,
        Layout::new(Layout::round_up(offset, align), align),
    ))
}

fn enum_projection(
    ty: &Type,
    variant: Option<&str>,
    index: u32,
    result_ty: Option<&Type>,
    env: &LayoutEnv,
) -> Option<(LirTy, u32, u32)> {
    let fields = enum_variant_fields(ty, variant, env)?;
    let (payload, _) = enum_payload_layout(&fields, env)?;
    let (retained_index, (_, offset, field_lir)) = payload
        .iter()
        .enumerate()
        .find(|(_, (source, _, _))| *source == index)?;
    if let Some(declared) = result_ty.and_then(|ty| stored_lir_ty(ty, env)) {
        if declared != *field_lir {
            return None;
        }
    }
    // The tag is VM aggregate slot zero; payload slots follow it after
    // erasure of any zero-sized fields.
    Some((field_lir.clone(), *offset, retained_index as u32 + 1))
}

fn enum_layout(ty: &Type, env: &LayoutEnv) -> Option<Layout> {
    let name = enum_type_name(ty)?;
    let variants = env
        .enum_variants
        .get(&path_key(ty))
        .or_else(|| env.enum_variants.get(name))?;
    let mut result = Layout::new(8, 8);
    for (variant, _) in variants {
        let fields = enum_variant_fields(ty, Some(variant), env)?;
        let (_, layout) = enum_payload_layout(&fields, env)?;
        result.size = result.size.max(layout.size);
        result.align = result.align.max(layout.align);
    }
    result.size = Layout::round_up(result.size, result.align);
    Some(result)
}

/// Layout needed by the native process-entry `Result` shim.  The tag is the
/// first pointer-sized field; `error_offset`/`error_ty` describe the `Err`
/// payload when it has an integer or boolean representation.  Other payloads
/// deliberately have no exit-status conversion and use the fallback status.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResultLayout {
    pub size: u32,
    pub align: u32,
    pub error_offset: u32,
    pub error_ty: Option<LirTy>,
}

/// Resolve the standard `Result[T, E]` representation without guessing at an
/// erased or unresolved enum layout.  `None` means that this is not a known,
/// two-variant, one-payload `Result` type.
pub fn result_layout(ty: &Type, env: &LayoutEnv) -> Option<ResultLayout> {
    if enum_type_name(ty)? != "Result" {
        return None;
    }
    let variants = env.enum_variants.get("Result")?;
    if variants.len() != 2
        || !variants.iter().any(|(name, _)| name == "Ok")
        || !variants.iter().any(|(name, _)| name == "Err")
    {
        return None;
    }
    let layout = enum_layout(ty, env)?;
    let fields = enum_variant_fields(ty, Some("Err"), env)?;
    if fields.len() != 1 {
        return None;
    }
    let error = &fields[0];
    let (error_offset, error_ty) = if definitely_erased_type(error) {
        (8, None)
    } else {
        let (ty, offset, _) = enum_projection(ty, Some("Err"), 0, Some(error), env)?;
        let scalar = matches!(ty, LirTy::Bool | LirTy::Int { .. });
        (offset, scalar.then_some(ty))
    };
    Some(ResultLayout {
        size: layout.size,
        align: layout.align,
        error_offset,
        error_ty,
    })
}

/// Whether a field projection's result is the field's *address* rather
/// than its stored value. Taking a borrow of a field (`&h.inner`,
/// `&mut h.items`) declares a reference to the field's own type; reading
/// a reference-typed field as a value (`s.p` for `p: &Inner`) declares
/// the reference type itself. Both erase to a `Ptr` result, and the VM
/// cannot tell them apart — its image representation conflates a
/// subobject handle with a stored pointer — but LLVM storage does: an
/// inline subobject has no stored word to load. The comparison is on
/// stored LIR types, which are span-free (D-31 successor fix).
fn field_is_address(
    declared: Option<&Type>,
    field_ty: Option<&Type>,
    env: &LayoutEnv,
    result_ty: &LirTy,
) -> bool {
    // Only a `Ptr` result can be ambiguous: a scalar or aggregate result
    // already says whether to load or address. The lowering also
    // annotates value reads through a borrowed base with the
    // borrow-of-field type (derived `cmp` over `&self`, `Option` payload
    // extraction) — those erase to scalar results and must load, so the
    // declared-type test below is only consulted for `Ptr` results.
    if !matches!(result_ty, LirTy::Ptr { .. }) {
        return false;
    }
    let (Some(declared), Some(field_ty)) = (declared, field_ty) else {
        return false;
    };
    let TypeKind::Borrow { inner, .. } = &declared.kind else {
        return false;
    };
    match (stored_lir_ty(inner, env), stored_lir_ty(field_ty, env)) {
        (Some(pointee), Some(stored)) => pointee == stored,
        _ => false,
    }
}

/// Resolve a field projection against the declared aggregate, including its
/// byte offset and its index in the erased aggregate. `index` is the source
/// declaration index; erased zero-sized fields consume neither an offset nor a
/// VM aggregate slot. The third result is therefore the compacted LIR/VM index,
/// which can differ from the source index after a unit or capability field.
fn field_projection(
    base_ty: &Type,
    index: u32,
    result_ty: Option<&Type>,
    env: &LayoutEnv,
) -> Option<(LirTy, u32, u32)> {
    let fields = aggregate_fields(base_ty, env)?;
    let mut offset = 0u32;
    let mut retained_index = 0u32;
    for (i, field) in fields.iter().enumerate() {
        if definitely_erased_type(field) {
            continue;
        }
        let field_lir = stored_lir_ty(field, env)?;
        let layout = Layout::new(field_lir.size()?, field_lir.align()?);
        offset = Layout::round_up(offset, layout.align);
        if i as u32 == index {
            let result = result_ty
                .and_then(|t| stored_lir_ty(t, env))
                .unwrap_or(field_lir);
            return Some((result, offset, retained_index));
        }
        offset = offset.checked_add(layout.size)?;
        retained_index = retained_index.checked_add(1)?;
    }
    None
}

/// Constructor arguments and their initialized field metadata. The source
/// operand list and the retained LIR argument list can differ when a zero-sized
/// field was erased, so both are built together.
fn constructor_parts(
    ins: &CoreInstr,
    result_ty: Option<&Type>,
    ctx: &Ctx,
    env: &LayoutEnv,
) -> Option<(Vec<u32>, Vec<LirField>)> {
    let Some(result_ty) = result_ty else {
        return Some((ctx.values(&ins.operands), Vec::new()));
    };

    // A source enum constructor has a tag operand followed by its declared
    // payload. Keep the tag and the retained payload in lockstep with the
    // field metadata consumed by both the VM and LLVM backends.
    if let Some(name) = enum_type_name(result_ty) {
        if env.enum_variants.contains_key(&path_key(result_ty))
            || env.enum_variants.contains_key(name)
        {
            let variant = match &ins.op {
                Op::Construct { variant, .. } => variant.as_deref(),
                _ => None,
            };
            let fields = enum_variant_fields(result_ty, variant, env)?;
            let tag = ins.operands.first().and_then(|v| ctx.value(*v))?;
            let tag_ty = LirTy::Ptr {
                to: Box::new(LirTy::int(8, false)),
                mutable: false,
            };
            let mut args = vec![tag];
            let mut initialized = vec![LirField {
                offset: 0,
                ty: tag_ty,
            }];
            for (i, operand) in ins.operands.iter().skip(1).enumerate() {
                let field_ty = fields.get(i)?;
                if definitely_erased_type(field_ty) {
                    continue;
                }
                let value = ctx.value(*operand)?;
                let (field_lir, offset, _) =
                    enum_projection(result_ty, variant, i as u32, Some(field_ty), env)?;
                args.push(value);
                initialized.push(LirField {
                    offset,
                    ty: field_lir,
                });
            }
            return Some((args, initialized));
        }
    }

    let Some(fields) = aggregate_fields(result_ty, env) else {
        return Some((ctx.values(&ins.operands), Vec::new()));
    };
    let mut args = Vec::new();
    let mut initialized = Vec::new();
    for (i, operand) in ins.operands.iter().enumerate() {
        let Some(field_ty) = fields.get(i) else {
            break;
        };
        let Some(value) = ctx.value(*operand) else {
            continue;
        };
        let Some((field_lir, offset, _)) =
            field_projection(result_ty, i as u32, Some(field_ty), env)
        else {
            continue;
        };
        args.push(value);
        initialized.push(LirField {
            offset,
            ty: field_lir,
        });
    }
    Some((args, initialized))
}

struct Ctx {
    map: BTreeMap<ValueId, Option<u32>>,
    next: u32,
    dropped_ghost: usize,
    dropped_indices: usize,
    dropped_tokens: usize,
    token_ops: usize,
    runtime: usize,
    promoted: usize,
    zeroized: usize,
    layout_errors: Vec<String>,
}

impl Ctx {
    fn fresh(&mut self) -> u32 {
        let v = self.next;
        self.next += 1;
        v
    }
    fn value(&self, v: ValueId) -> Option<u32> {
        self.map.get(&v).copied().flatten()
    }
    fn values(&self, vs: &[ValueId]) -> Vec<u32> {
        vs.iter().filter_map(|v| self.value(*v)).collect()
    }
}

/// Erase one Core function.
pub fn erase_fn(core: &CoreFn, opts: &EraseOptions, report: &mut EraseReport) -> LirFn {
    let mut ctx = Ctx {
        map: BTreeMap::new(),
        next: 0,
        dropped_ghost: 0,
        dropped_indices: 0,
        dropped_tokens: 0,
        token_ops: 0,
        runtime: 0,
        promoted: 0,
        zeroized: 0,
        layout_errors: Vec::new(),
    };
    // Parameters: erased ones keep a tombstone so uses of them are dropped too.
    // Their Core value ids are recovered from the graph (see `remap_params`),
    // because lowering interleaves them with note nodes.
    let mut params = Vec::new();
    remap_params(core, opts, &mut ctx, &mut params);

    // A return is a runtime occurrence, just like a stored field or a call
    // result. In particular, a returned `Fin`/`Nat` has its u64 representation;
    // a capability or unit still has no representation at all.
    let rets: Vec<LirTy> = core
        .rets
        .iter()
        .filter_map(|t| stored_lir_ty(t, &opts.layout))
        .collect();

    let value_types = core_value_types(core);
    let mut regions = Vec::new();
    let mut secrets: Vec<u32> = Vec::new();
    if opts.zeroize_secrets {
        for (i, p) in core.params.iter().enumerate() {
            if is_secret(&p.ty) {
                if let Some(nv) = ctx.value(i as ValueId) {
                    secrets.push(nv);
                }
            }
        }
    }
    for r in &core.regions {
        // Block parameters.
        let mut lparams = Vec::new();
        for (v, ty) in &r.params {
            match lir_ty(ty, &opts.layout) {
                Some(t) => {
                    let nv = ctx.fresh();
                    ctx.map.insert(*v, Some(nv));
                    lparams.push((nv, t));
                }
                None => {
                    ctx.map.insert(*v, None);
                    ctx.dropped_tokens += 1;
                }
            }
        }
        let mut instrs = Vec::new();
        let mut results = Vec::new();
        for ins in &r.instrs {
            let error_start = ctx.layout_errors.len();
            let translated = translate(ins, &mut ctx, opts, &mut secrets, core, &value_types);
            for error in ctx.layout_errors.drain(error_start..) {
                report.layout_errors.push(format!(
                    "function `{}` region R{}: {error}",
                    core.name, r.id
                ));
            }
            if let Some((l, res)) = translated {
                instrs.push(l);
                results.push(res);
            }
        }
        let term = translate_term(&r.term, &ctx, core.entry, core, opts);
        // `ExplicitZeroize`: every Secret temporary that is not returned dies
        // here (§11.1). The VM's arena honours this instruction.
        if opts.zeroize_secrets {
            for v in secrets.iter().copied() {
                let returned = matches!(&term, LirTerm::Ret(vs, _) if vs.contains(&v));
                if returned {
                    continue;
                }
                instrs.push(LirInstr::Zeroize(v));
                results.push(None);
                ctx.zeroized += 1;
            }
        }
        if lattice_ast::debug::dump("ERASE") {
            eprintln!(
                "erase {}.R{} core_params={} lir_params={:?} term={:?}",
                core.name,
                r.id,
                r.params.len(),
                lparams,
                term
            );
        }
        // Specialisation is part of erasure, not a separate stage after it:
        // `erase(core) == lir` (§11.4) must hold for the program the executors
        // actually run, so the shorter spelling is what leaves this function.
        // `matches` and the `.latb` claim are computed from this result.
        let (instrs, results) = crate::specialise::fold_literals(instrs, results, &term);
        regions.push(LirRegion {
            id: r.id,
            label: r.label.clone(),
            params: lparams,
            instrs,
            results,
            term,
        });
    }

    let mut calls: Vec<String> = Vec::new();
    for r in &regions {
        for i in &r.instrs {
            if let LirInstr::Call { target, .. } = i {
                if !calls.contains(target) {
                    calls.push(target.clone());
                }
            }
        }
    }

    let mut f = LirFn {
        name: core.name.clone(),
        core_hash: core.hash.clone(),
        hash: Hash::zero(),
        params,
        rets,
        entry: core.entry,
        regions,
        is_poll: false,
        state_slots: Vec::new(),
        calls,
    };
    // S2: a header region whose body is the comparison stops being a region, so
    // a loop pays one entry per iteration instead of two
    // (`docs/design/SPECIALISATION.md`). This is still erasure: the program the
    // executors run and the `.latb` claim describes is the shorter one.
    crate::specialise::inline_single_instruction_regions(&mut f);
    f.compute_hash();
    ctx.promoted += crate::promote::promote(&mut f, &|ty| ty.size().unwrap_or(8));
    report.functions += 1;
    report.dropped_ghost_ops += ctx.dropped_ghost;
    report.dropped_token_params += ctx.dropped_tokens;
    report.dropped_token_ops += ctx.token_ops;
    report.dropped_indices += ctx.dropped_indices;
    report.runtime_primitives += ctx.runtime;
    report.promoted_arrays += ctx.promoted;
    report.zeroized += ctx.zeroized;

    if matches!(core.kind, FnKind::Async | FnKind::Stream) {
        let polls = state_machines(&f, core);
        if !polls.is_empty() {
            report.poll_functions += polls.len();
            return make_poll(polls, f);
        }
    }
    f
}

/// Recover the Core value ids of the parameters and assign them LIR ids.
///
/// Lowering allocates a parameter's value before the `Ghost { note: "param …" }`
/// note that documents it, so parameter ids are **not** `0..n`: they are
/// interleaved with note nodes. Guessing positionally would silently drop any
/// instruction whose operand happened to be a parameter, which is how an `add`
/// once erased to `ret` with no arithmetic at all. Instead the graph is read:
/// a parameter is a value used as an operand but defined by no instruction and
/// by no region entry, and parameters are allocated in declaration order, so the
/// sorted set of such values is the parameter list.
///
/// Hand-built Core that follows the positional convention lands on the same
/// answer, so the two conventions agree.
/// The value ids the lowering gave the parameters, in declaration order: the
/// `Ghost` results with note `param <name>` or `self` in the entry region.
/// `None` unless there is exactly one per declared parameter.
fn ghost_param_ids(core: &CoreFn) -> Option<Vec<ValueId>> {
    let entry = core.regions.iter().find(|r| r.id == core.entry)?;
    let ids: Vec<ValueId> = entry
        .instrs
        .iter()
        .filter_map(|ins| match (&ins.op, ins.result) {
            (Op::Ghost { note }, Some(v)) if note.starts_with("param ") || note == "self" => {
                Some(v)
            }
            _ => None,
        })
        .collect();
    (ids.len() == core.params.len()).then_some(ids)
}

fn remap_params(core: &CoreFn, opts: &EraseOptions, ctx: &mut Ctx, params: &mut Vec<(u32, LirTy)>) {
    let mut defined: std::collections::BTreeSet<ValueId> = std::collections::BTreeSet::new();
    let mut used: std::collections::BTreeSet<ValueId> = std::collections::BTreeSet::new();
    // Uses that survive erasure. A `Fin`/`Nat` value used only by a proof, a
    // capability check or a `Ghost` note is not observable at runtime and still
    // erases; used as an *index* — which is what `Fin` exists for — it is a
    // `u64` in LIR (§4.1). D-28 was the missing half of that rule.
    let mut runtime_used: std::collections::BTreeSet<ValueId> = std::collections::BTreeSet::new();
    for r in &core.regions {
        for (v, _) in &r.params {
            defined.insert(*v);
        }
        for ins in &r.instrs {
            if let Some(v) = ins.result {
                defined.insert(v);
            }
            for v in &ins.operands {
                used.insert(*v);
                if !vanishes(&ins.op) {
                    runtime_used.insert(*v);
                }
            }
        }
        match &r.term {
            Terminator::Br {
                cond,
                then_args,
                else_args,
                ..
            } => {
                used.insert(*cond);
                used.extend(then_args.iter().copied());
                used.extend(else_args.iter().copied());
            }
            Terminator::Jmp { args, .. } => used.extend(args.iter().copied()),
            Terminator::Ret(vs, _) | Terminator::Yield(vs, ..) | Terminator::Stop(vs) => {
                used.extend(vs.iter().copied());
            }
            _ => {}
        }
    }
    // Lowering defines each parameter with a `Ghost` note `param <name>` (or
    // `self`) at the head of the entry region (D-46). Those ids are exact. The
    // positional guess below is only a fallback for Core without them: it
    // misbinds parameters whose value is unused (`f(a: &A, k: i64)` with `a`
    // unused gave `k` the slot of `a`, and `k` read as 0).
    let candidates: Vec<ValueId> = match ghost_param_ids(core) {
        Some(ids) => ids,
        None => used.difference(&defined).copied().collect(),
    };
    // A parameter nothing refers to cannot be found this way; give it a fresh id
    // above every id the function mentions so it can never collide.
    let mut spare = defined
        .iter()
        .chain(used.iter())
        .copied()
        .max()
        .map(|m| m + 1)
        .unwrap_or(0);

    params.clear();
    ctx.map.clear();
    let mut next = 0u32;
    for (i, p) in core.params.iter().enumerate() {
        let src = candidates.get(i).copied().unwrap_or_else(|| {
            let v = spare;
            spare += 1;
            v
        });
        // Erasure is occurrence-based for the types that *have* a runtime
        // representation: `lir_ty` says "erased", but if the value is used by
        // an instruction that survives, the parameter stays, typed as §4.1
        // says. Erasing it here used to drop the operand of every `arr[i]`
        // instead, and the backend then indexed the array by its own pointer.
        let kept = match lir_ty(&p.ty, &opts.layout) {
            Some(t) => Some(t),
            None if runtime_used.contains(&src) => runtime_ty(&p.ty),
            None => None,
        };
        match kept {
            Some(t) => {
                params.push((next, t));
                ctx.map.insert(src, Some(next));
                next += 1;
            }
            None => {
                ctx.dropped_tokens += 1;
                ctx.map.insert(src, None);
            }
        }
    }
    ctx.next = next;
}

/// The index operand of a `Read`/`Write`.
///
/// A one-operand access (`PtrLoad`, `*p`) has no index and uses 0. A
/// *two*-operand access must resolve its index: substituting 0 there is how an
/// erased `Fin` turned into "index the array by its own base pointer", which the
/// backend faithfully emitted as `mul i64 %v0, 8` with `%v0` a `ptr`. A missing
/// index is counted and the access is dropped, so the failure is visible in
/// `EraseReport::dropped_indices` instead of in the IR.
fn index_of(ctx: &mut Ctx, ins: &CoreInstr) -> Option<u32> {
    if ins.operands.len() < 2 {
        return Some(0);
    }
    match ctx.map.get(&ins.operands[1]).copied().flatten() {
        Some(v) => Some(v),
        None => {
            ctx.dropped_indices += 1;
            None
        }
    }
}

fn translate(
    ins: &CoreInstr,
    ctx: &mut Ctx,
    opts: &EraseOptions,
    secrets: &mut Vec<u32>,
    _core: &CoreFn,
    value_types: &BTreeMap<ValueId, Type>,
) -> Option<(LirInstr, Option<u32>)> {
    use Op::*;
    let out_val = |ctx: &mut Ctx, ins: &CoreInstr| -> Option<u32> {
        match ins.result {
            Some(v) => {
                let nv = ctx.fresh();
                ctx.map.insert(v, Some(nv));
                Some(nv)
            }
            None => None,
        }
    };
    let a =
        |ctx: &Ctx, i: usize| -> Option<u32> { ins.operands.get(i).and_then(|v| ctx.value(*v)) };
    let all =
        |ctx: &Ctx| -> Vec<u32> { ins.operands.iter().filter_map(|v| ctx.value(*v)).collect() };
    let drop_value = |ctx: &mut Ctx, ins: &CoreInstr| {
        if let Some(v) = ins.result {
            ctx.map.insert(v, None);
        }
    };

    // A value defined by a literal alone is a `Const`: the literal keeps its type
    // through erasure, and the VM needs it (§11.1).
    if let (Some(_), None, Some(l)) = (ins.result, ins.operands.first(), ins.lits.first()) {
        // `lit_ty` is only the fallback for Core without result metadata.  A
        // declared `u8`/`f32` literal must not become an `i64`/`f64` value just
        // because its spelling is unsuffixed.
        let ty = ins
            .result_ty
            .as_ref()
            .and_then(|ty| stored_lir_ty(ty, &opts.layout))
            .unwrap_or_else(|| lit_ty(l));
        let lir = LirInstr::Const(l.clone(), ty);
        let result = out_val(ctx, ins);
        return Some((lir, result));
    }

    // Ops that vanish entirely.
    match &ins.op {
        Ghost { .. } => {
            ctx.dropped_ghost += 1;
            // A parameter's marker keeps the parameter's mapping (D-46).
            let is_param = ins
                .result
                .is_some_and(|v| matches!(ctx.map.get(&v), Some(Some(_))));
            if !is_param {
                drop_value(ctx, ins);
            }
            return None;
        }
        Assert { .. } => {
            ctx.dropped_ghost += 1;
            drop_value(ctx, ins);
            return None;
        }
        CapCheck { .. } => {
            ctx.token_ops += 1;
            drop_value(ctx, ins);
            return None;
        }
        Unreachable => {
            ctx.dropped_ghost += 1;
            drop_value(ctx, ins);
            return None;
        }
        Send { .. } | SendTag { .. } => {
            // Chorographic placement is static; nothing to execute.
            ctx.dropped_ghost += 1;
            drop_value(ctx, ins);
            return None;
        }
        _ => {}
    }

    let (instr, has_result) = match &ins.op {
        Arith { kind, ty, mode } => {
            let (x, y) = (a(ctx, 0)?, a(ctx, 1)?);
            // Three answers, and they are three different instructions (§3.3,
            // §11.2): the obligation was discharged by a certificate, it stayed
            // undischarged and must trap, or it was never represented. `Nocheck`
            // says the overflow case is excluded *by the receipt*, so the runtime
            // does not ask the question again — the receipt is what makes the
            // difference observable, in the opcode name and in the program's #H.
            let mode = if ins.trap {
                "Trap".to_string()
            } else if ins.cert.is_some() {
                "Nocheck".to_string()
            } else {
                format!("{mode:?}")
            };
            (
                LirInstr::Bin {
                    op: format!("{}{}", arith_name(*kind), mode),
                    lhs: x,
                    rhs: y,
                    ty: prim_ty(*ty),
                },
                true,
            )
        }
        Div { ty } | Mod { ty } => {
            let name = if matches!(&ins.op, Div { .. }) {
                "div"
            } else {
                "mod"
            };
            (
                LirInstr::Bin {
                    op: name.into(),
                    lhs: a(ctx, 0)?,
                    rhs: a(ctx, 1)?,
                    ty: prim_ty(*ty),
                },
                true,
            )
        }
        Neg { ty } => {
            let ty_l = prim_ty(*ty);
            let name = if ins.trap {
                "negTrap"
            } else if ins.cert.is_some() {
                "negNocheck"
            } else {
                "neg"
            };
            (
                LirInstr::Un {
                    op: name.into(),
                    operand: a(ctx, 0)?,
                    ty: ty_l,
                },
                true,
            )
        }
        Not => {
            let ty_l = LirTy::Bool;
            (
                LirInstr::Un {
                    op: "not".into(),
                    operand: a(ctx, 0)?,
                    ty: ty_l,
                },
                true,
            )
        }
        Mid { ty } | Min { ty } | Max { ty } => {
            let name = match &ins.op {
                Mid { .. } => "mid",
                Min { .. } => "min",
                _ => "max",
            };
            (
                LirInstr::Bin {
                    op: name.into(),
                    lhs: a(ctx, 0)?,
                    rhs: a(ctx, 1)?,
                    ty: prim_ty(*ty),
                },
                true,
            )
        }
        Bit(k, ty) => {
            let name = format!("bit:{:?}", k);
            let ty_l = prim_ty(*ty);
            match ins.operands.len() {
                1 => (
                    LirInstr::Un {
                        op: name,
                        operand: a(ctx, 0)?,
                        ty: ty_l,
                    },
                    true,
                ),
                _ => (
                    LirInstr::Bin {
                        op: name,
                        lhs: a(ctx, 0)?,
                        rhs: a(ctx, 1)?,
                        ty: ty_l,
                    },
                    true,
                ),
            }
        }
        Cnt(k, ty) => (
            LirInstr::Un {
                op: format!("cnt:{:?}", k),
                operand: a(ctx, 0)?,
                ty: prim_ty(*ty),
            },
            true,
        ),
        Cmp(pred) => (
            LirInstr::Bin {
                op: format!("cmp:{pred:?}"),
                lhs: a(ctx, 0)?,
                rhs: a(ctx, 1)?,
                ty: LirTy::Bool,
            },
            true,
        ),
        FArith { kind, ty } => (
            LirInstr::Bin {
                op: format!("f{:?}", kind),
                lhs: a(ctx, 0)?,
                rhs: a(ctx, 1)?,
                ty: float_ty(*ty),
            },
            true,
        ),
        FNeg(t) | FAbs(t) | FSqrt(t) => {
            let name = match &ins.op {
                FNeg(_) => "fneg",
                FAbs(_) => "fabs",
                _ => "fsqrt",
            };
            (
                LirInstr::Un {
                    op: name.into(),
                    operand: a(ctx, 0)?,
                    ty: float_ty(*t),
                },
                true,
            )
        }
        FMin(t) | FMax(t) => {
            let name = if matches!(&ins.op, FMin(_)) {
                "fmin"
            } else {
                "fmax"
            };
            (
                LirInstr::Bin {
                    op: name.into(),
                    lhs: a(ctx, 0)?,
                    rhs: a(ctx, 1)?,
                    ty: float_ty(*t),
                },
                true,
            )
        }
        FFloor(t) | FCeil(t) | FTrunc(t) => {
            let name = match &ins.op {
                FFloor(_) => "ffloor",
                FCeil(_) => "fceil",
                _ => "ftrunc",
            };
            (
                LirInstr::Un {
                    op: name.into(),
                    operand: a(ctx, 0)?,
                    ty: float_ty(*t),
                },
                true,
            )
        }
        FFma(t) => (
            LirInstr::Tern {
                op: "ffma".into(),
                lhs: a(ctx, 0)?,
                rhs: a(ctx, 1)?,
                addend: a(ctx, 2)?,
                ty: float_ty(*t),
            },
            true,
        ),
        FCmp { pred, ty } => (
            LirInstr::Bin {
                op: format!("fcmp:{pred:?}"),
                lhs: a(ctx, 0)?,
                rhs: a(ctx, 1)?,
                ty: float_ty(*ty),
            },
            true,
        ),
        IsNan(t) | IsFinite(t) => (
            LirInstr::Un {
                op: if matches!(&ins.op, IsNan(_)) {
                    "isnan".into()
                } else {
                    "isfinite".into()
                },
                operand: a(ctx, 0)?,
                ty: float_ty(*t),
            },
            true,
        ),
        Cast { kind: _, from, to } => (
            LirInstr::Cast {
                from: ty_name(from),
                to: ty_name(to),
                value: a(ctx, 0)?,
            },
            true,
        ),
        Alloc { ty, count } | TryAlloc { ty, count } | AllocFill { ty, count } => {
            let elem = opts
                .layout
                .fixed
                .get(ty)
                .map(|l| LirTy::Struct {
                    name: ty.clone(),
                    size: l.size,
                    align: l.align,
                })
                .unwrap_or_else(|| elem_lir_ty(ty));
            // Keep the allocation on the heap until the whole LIR function is
            // available. `promote` then applies the §11.1 non-escaping rule to
            // actual SSA uses; choosing `alloca` here could not see a later
            // return or call and could return dangling stack storage.
            (
                LirInstr::Alloc {
                    ty: elem,
                    count: *count,
                },
                true,
            )
        }
        Free => (LirInstr::Free(a(ctx, 0)?), false),
        Len => (LirInstr::Len(a(ctx, 0)?), true),
        Read { ty } | PtrLoad { ty } | VolatileLoad { ty } => {
            let declared = ins
                .result_ty
                .as_ref()
                .or_else(|| ins.result.and_then(|v| value_types.get(&v)));
            let result_ty = declared
                .and_then(|t| stored_lir_ty(t, &opts.layout))
                .unwrap_or_else(|| elem_lir_ty(ty));
            (
                LirInstr::Load {
                    ptr: a(ctx, 0)?,
                    index: index_of(ctx, ins)?,
                    ty: result_ty,
                },
                true,
            )
        }
        Write { ty } | PtrStore { ty } | VolatileStore { ty } => {
            let declared = ins
                .result_ty
                .as_ref()
                .or_else(|| ins.result.and_then(|v| value_types.get(&v)));
            let value_id = if ins.operands.len() >= 3 {
                ins.operands.get(2).copied()
            } else {
                ins.operands.get(1).copied()
            };
            // `Write.ty` and the result type are different for a consuming
            // array update: the former is the element, the latter the array.
            // The value's declared type is authoritative for the stored scalar.
            let elem_ty = value_id
                .and_then(|v| value_types.get(&v))
                .and_then(|t| stored_lir_ty(t, &opts.layout))
                .or_else(|| declared.and_then(|t| stored_lir_ty(t, &opts.layout)))
                .unwrap_or_else(|| elem_lir_ty(ty));
            let ptr = a(ctx, 0)?;
            let index = index_of(ctx, ins)?;
            let value = if ins.operands.len() >= 3 {
                a(ctx, 2)?
            } else {
                a(ctx, 1)?
            };
            if ins.result.is_some() {
                let result = declared
                    .and_then(|t| stored_lir_ty(t, &opts.layout))
                    .unwrap_or(LirTy::u64());
                (
                    LirInstr::Update {
                        ptr,
                        index,
                        value,
                        ty: elem_ty,
                        result,
                    },
                    true,
                )
            } else {
                (
                    LirInstr::Store {
                        ptr,
                        index,
                        value,
                        ty: elem_ty,
                    },
                    false,
                )
            }
        }
        CopyArr { ty } => {
            // A deep array copy (D-132): the size is the closed array type's own
            // size, so the LIR instruction carries the type and nothing else.
            let declared = ins
                .result_ty
                .as_ref()
                .or_else(|| ins.result.and_then(|v| value_types.get(&v)))
                .and_then(|t| stored_lir_ty(t, &opts.layout));
            // The copy's own `ty` is spelled `Arr[T, n]`, so a closed key carries
            // the closed size even when the erasure named no array type for the
            // value (an `Arr::from_static` result, for one).
            let arr = match declared {
                Some(arr @ LirTy::Arr { .. }) => Some(arr),
                _ => array_key_lir_ty(ty),
            };
            let Some(ty) = arr else {
                // Fail closed: an array copy whose size is unknown cannot be
                // executed, and guessing a size would copy the wrong bytes.
                drop_value(ctx, ins);
                ctx.layout_errors.push(format!(
                    "array copy {} of `{ty}` has no closed `Arr[T, n]` result type",
                    ins.result.unwrap_or(0)
                ));
                return None;
            };
            (
                LirInstr::CopyArr {
                    src: a(ctx, 0)?,
                    ty,
                },
                true,
            )
        }
        Copy { .. } => {
            // A value copy is the operand under a fresh SSA name. Its LIR form is
            // `Copy`, which both backends execute without a stack slot: the VM
            // returns the value, LLVM bitcasts it to its own type (a null-offset
            // `gep` for a pointer) — a move, never an arithmetic step, so -0 and
            // NaN payloads survive identically on both legs. `Ghost` cannot
            // express it — erasure drops that result.
            (LirInstr::Copy(a(ctx, 0)?), true)
        }
        Offset { ty } => {
            // `base + index * size_of(ty)`: the address is the value. Every
            // consumer then sees a pointer whose bytes start where they say they
            // start — no side table decides what an index means.
            let element = elem_lir_ty(ty);
            (
                LirInstr::Offset {
                    base: a(ctx, 0)?,
                    index: a(ctx, 1)?,
                    ty: element,
                },
                true,
            )
        }
        SliceView | CopySlice => {
            // A view is a slice value: address and live count together. The
            // count is `end - begin`, so a view answers `.len()` on its own
            // instead of consulting the allocation it points into.
            let element = view_element_ty(ins, &opts.layout);
            match element {
                Some(elem) if ins.operands.len() > 1 => (
                    LirInstr::MakeSlice {
                        base: a(ctx, 0)?,
                        begin: a(ctx, 1)?,
                        end: a(ctx, 2)?,
                        elem,
                        text: view_is_text(ins, &opts.layout),
                    },
                    true,
                ),
                _ => (
                    LirInstr::Un {
                        op: "slice_view".into(),
                        operand: a(ctx, 0)?,
                        ty: LirTy::Ptr {
                            to: Box::new(LirTy::int(8, false)),
                            mutable: false,
                        },
                    },
                    true,
                ),
            }
        }
        Slice { ty } => (
            LirInstr::MakeSlice {
                base: a(ctx, 0)?,
                begin: a(ctx, 1)?,
                end: a(ctx, 2)?,
                elem: elem_lir_ty(ty),
                text: view_is_text(ins, &opts.layout),
            },
            true,
        ),
        SliceAt { ty } => (
            LirInstr::SliceAt {
                base: a(ctx, 0)?,
                begin: a(ctx, 1)?,
                length: a(ctx, 2)?,
                elem: elem_lir_ty(ty),
                text: view_is_text(ins, &opts.layout),
            },
            true,
        ),
        Construct {
            ty,
            variant,
            arity: _,
        } => {
            let declared = ins
                .result_ty
                .as_ref()
                .or_else(|| ins.result.and_then(|v| value_types.get(&v)));
            let known_enum = declared.is_some_and(|t| {
                opts.layout.enum_variants.contains_key(&path_key(t))
                    || enum_type_name(t)
                        .is_some_and(|name| opts.layout.enum_variants.contains_key(name))
            });
            let result_ty = match declared.and_then(|t| stored_lir_ty(t, &opts.layout)) {
                Some(result_ty) => result_ty,
                None if known_enum => {
                    drop_value(ctx, ins);
                    ctx.layout_errors.push(format!(
                        "enum constructor {} has no closed erased layout",
                        ins.result.unwrap_or(0)
                    ));
                    return None;
                }
                None => LirTy::Struct {
                    name: ty.clone(),
                    size: 8,
                    align: 8,
                },
            };
            let (args, fields) = match constructor_parts(ins, declared, ctx, &opts.layout) {
                Some(parts) => parts,
                None if known_enum => {
                    drop_value(ctx, ins);
                    ctx.layout_errors.push(format!(
                        "enum constructor {} has no closed erased layout",
                        ins.result.unwrap_or(0)
                    ));
                    return None;
                }
                None => return None,
            };
            (
                LirInstr::Construct {
                    ty: result_ty,
                    variant: variant.clone(),
                    nargs: args.len() as u32,
                    args,
                    fields,
                },
                true,
            )
        }
        Field { index, ty } => {
            let base_ty = ins.operands.first().and_then(|v| value_types.get(v));
            let declared = ins
                .result_ty
                .as_ref()
                .or_else(|| ins.result.and_then(|v| value_types.get(&v)));
            // A projection of an erased field is erased too. Emitting a
            // fallback scalar here would manufacture a value that the
            // constructor deliberately omitted (notably Cap and unit fields).
            let source_field_ty = base_ty.and_then(|base| {
                aggregate_fields(base, &opts.layout)
                    .and_then(|fields| fields.get(*index as usize).cloned())
            });
            let effective_declared = declared.or(source_field_ty.as_ref());
            if effective_declared.is_some_and(definitely_erased_type) {
                drop_value(ctx, ins);
                return None;
            }
            let projected = base_ty
                .and_then(|base| field_projection(base, *index, effective_declared, &opts.layout));
            let (result_ty, offset, retained_index) = projected.unwrap_or_else(|| {
                let fallback = effective_declared
                    .and_then(|t| stored_lir_ty(t, &opts.layout))
                    .unwrap_or_else(|| elem_lir_ty(ty));
                let offset = index
                    .checked_mul(fallback.size().unwrap_or(1).max(1))
                    .unwrap_or(0);
                (fallback, offset, *index)
            });
            let address =
                field_is_address(declared, source_field_ty.as_ref(), &opts.layout, &result_ty);
            (
                LirInstr::Field {
                    base: a(ctx, 0)?,
                    index: retained_index,
                    ty: result_ty,
                    offset,
                    address,
                },
                true,
            )
        }
        FieldSet { index, .. } => {
            // The mirror of `Field`, with the value becoming the field and the
            // base coming back as the result so the lowering can rebind the
            // place's root (§3.4 `p.f = e`).
            let base_ty = ins.operands.first().and_then(|v| value_types.get(v));
            let declared = ins
                .result_ty
                .as_ref()
                .or_else(|| ins.result.and_then(|v| value_types.get(&v)));
            let value = a(ctx, 1)?;
            let (stored_ty, offset, retained_index) = base_ty
                .and_then(|base| field_projection(base, *index, None, &opts.layout))
                .unwrap_or_else(|| {
                    let fallback = declared
                        .and_then(|t| stored_lir_ty(t, &opts.layout))
                        .unwrap_or(LirTy::u64());
                    (fallback, 0, *index)
                });
            (
                LirInstr::FieldStore {
                    base: a(ctx, 0)?,
                    index: retained_index,
                    ty: stored_ty,
                    offset,
                    value,
                },
                true,
            )
        }
        Project { index, .. } => {
            let base_ty = ins.operands.first().and_then(|v| value_types.get(v));
            let declared = ins
                .result_ty
                .as_ref()
                .or_else(|| ins.result.and_then(|v| value_types.get(&v)));
            // `Project` carries the selected variant as a symbol literal. The
            // literal is metadata, not a runtime operand.
            let variant = ins.lits.iter().find_map(|lit| match lit {
                LitVal::Sym(name) => Some(name.as_str()),
                _ => None,
            });
            let source_field_ty = base_ty.and_then(|base| {
                enum_variant_fields(base, variant, &opts.layout)
                    .and_then(|fields| fields.get(*index as usize).cloned())
            });
            let effective_declared = declared.or(source_field_ty.as_ref());
            if effective_declared.is_some_and(definitely_erased_type)
                || source_field_ty.as_ref().is_some_and(definitely_erased_type)
            {
                drop_value(ctx, ins);
                return None;
            }
            let projected = base_ty.and_then(|base| {
                enum_projection(base, variant, *index, effective_declared, &opts.layout)
            });
            let (result_ty, offset, retained_index) = match projected {
                Some(projected) => projected,
                None => {
                    drop_value(ctx, ins);
                    ctx.layout_errors.push(format!(
                        "enum payload projection #{} has no closed erased layout",
                        ins.result.unwrap_or(0)
                    ));
                    return None;
                }
            };
            let address =
                field_is_address(declared, source_field_ty.as_ref(), &opts.layout, &result_ty);
            (
                LirInstr::Field {
                    base: a(ctx, 0)?,
                    index: retained_index,
                    ty: result_ty,
                    offset,
                    address,
                },
                true,
            )
        }
        Tuple(_) => {
            let tuple_ty =
                ins.result_ty
                    .clone()
                    .or_else(|| ins.result.and_then(|v| value_types.get(&v)).cloned())
                    .unwrap_or_else(|| {
                        Type::new(
                            TypeKind::Tuple(
                                ins.operands
                                    .iter()
                                    .map(|v| {
                                        value_types.get(v).cloned().unwrap_or_else(|| {
                                            Type::unit(lattice_ast::Span::dummy())
                                        })
                                    })
                                    .collect(),
                            ),
                            lattice_ast::Span::dummy(),
                        )
                    });
            let result_ty = stored_lir_ty(&tuple_ty, &opts.layout).unwrap_or(LirTy::Struct {
                name: "tuple".into(),
                size: 8,
                align: 8,
            });
            let (args, fields) = constructor_parts(ins, Some(&tuple_ty), ctx, &opts.layout)?;
            (
                LirInstr::Construct {
                    ty: result_ty,
                    variant: None,
                    nargs: args.len() as u32,
                    args,
                    fields,
                },
                true,
            )
        }
        Pack | Unpack => (
            LirInstr::Construct {
                ty: LirTy::Struct {
                    name: "pack".into(),
                    size: 8,
                    align: 8,
                },
                variant: None,
                nargs: ins.operands.len() as u32,
                args: all(ctx),
                fields: Vec::new(),
            },
            true,
        ),
        Call { target, nargs } => {
            let sym = match target {
                CallTarget::Hash(h) => format!("#{h}"),
                CallTarget::Builtin(b) => b.clone(),
                CallTarget::Bind(b) => b.clone(),
            };
            let formal = ins.signature.as_ref().map(|s| s.params.clone());
            let returns = ins
                .signature
                .as_ref()
                .map(|s| s.rets.clone())
                .or_else(|| {
                    ins.result_ty
                        .clone()
                        .or_else(|| ins.result.and_then(|v| value_types.get(&v)).cloned())
                        .map(|t| vec![t])
                })
                .unwrap_or_default();
            let mut args = Vec::new();
            for (i, operand) in ins
                .operands
                .iter()
                .take((*nargs as usize).min(ins.operands.len()))
                .enumerate()
            {
                let formal_ty = formal
                    .as_ref()
                    .and_then(|ps| ps.get(i))
                    .or_else(|| value_types.get(operand));
                let actual_ty = value_types.get(operand);
                let lir_ty = formal_ty
                    .and_then(|t| stored_lir_ty(t, &opts.layout))
                    .or_else(|| actual_ty.and_then(|t| stored_lir_ty(t, &opts.layout)));
                let Some(lir_ty) = lir_ty else {
                    // A genuinely erased formal has no operand in LIR. Anything
                    // else is a missing Φ entry, not permission to invent a value.
                    let erased = formal_ty.map(definitely_erased_type).unwrap_or(false);
                    if erased {
                        continue;
                    }
                    return None;
                };
                if let Some(value) = ctx.value(*operand) {
                    args.push((value, lir_ty));
                } else {
                    let erased = formal_ty.map(definitely_erased_type).unwrap_or(false);
                    if !erased {
                        return None;
                    }
                }
            }
            let aggregate = returns.len() > 1;
            let rets = returns
                .iter()
                .filter_map(|t| stored_lir_ty(t, &opts.layout))
                .collect::<Vec<_>>();
            (
                LirInstr::Call {
                    target: sym,
                    args,
                    rets,
                    aggregate,
                },
                ins.result.is_some(),
            )
        }
        FfiCall {
            symbol,
            lib,
            cap,
            replayable,
            outs,
            passes,
            ..
        } => {
            // A certified bind call (§7.2, D-105): the C parameter list and
            // the canonical return slots ride on the instruction signature
            // lowering annotated. The mapping is strict — a parameter or
            // slot with no LIR type fails the whole erasure rather than
            // silently shifting `outs`/`passes` indices onto wrong
            // arguments. (Lowering refuses the shapes it can see; this is
            // the backstop for the ones it cannot.)
            ctx.runtime += 1;
            let sig = ins.signature.as_ref()?;
            let mut params = Vec::with_capacity(sig.params.len());
            let mut modes = Vec::with_capacity(sig.params.len());
            for t in &sig.params {
                params.push(ffi_lir_ty(t, &opts.layout)?);
                modes.push(ffi_mode(t, &opts.layout));
            }
            let mut rets = Vec::with_capacity(sig.rets.len());
            for t in &sig.rets {
                rets.push(stored_lir_ty(t, &opts.layout)?);
            }
            let rets = if rets.is_empty() {
                vec![LirTy::Unit]
            } else {
                rets
            };
            (
                LirInstr::FfiCall {
                    symbol: symbol.clone(),
                    lib: lib.clone(),
                    cap: cap.clone(),
                    replayable: *replayable,
                    args: ctx.values(&ins.operands),
                    params,
                    modes,
                    rets,
                    outs: outs.clone(),
                    passes: passes.clone(),
                },
                true,
            )
        }
        ChanSend
        | ChanRecv
        | MutexLock
        | MutexUnlock
        | ArcNew
        | ArcClone
        | ArcBorrow
        | ArcDropLast
        | CellNew
        | CellTryAcquire
        | CellRelease
        | CellIntoInner
        | BoxNew
        | BoxIntoInner
        | Atomic { .. }
        | Spawn
        | Join
        | Cancel
        | Grad { .. } => {
            ctx.runtime += 1;
            (
                LirInstr::Runtime {
                    primitive: op_primitive(&ins.op),
                    args: ctx.values(&ins.operands),
                },
                true,
            )
        }
        Reduce { op, order } => {
            let args = ins
                .operands
                .iter()
                .map(|value| ctx.value(*value))
                .collect::<Option<Vec<_>>>();
            if let (Some(args), Some(ty)) = (args, reduction_ty(ins, value_types, opts)) {
                (
                    LirInstr::Reduce {
                        op: op.clone(),
                        args,
                        order: *order,
                        ty,
                    },
                    true,
                )
            } else {
                // Aggregate/tensor representations are not scalar LIR values.
                // Retain the existing explicit runtime fallback; it is not a
                // tensor implementation and must not be mistaken for one.
                ctx.runtime += 1;
                (
                    LirInstr::Runtime {
                        primitive: op_primitive(&ins.op),
                        args: ctx.values(&ins.operands),
                    },
                    true,
                )
            }
        }
        FoldBegin { decay, state_slots } => (
            LirInstr::FoldBegin {
                decay: *decay,
                state_slots: *state_slots,
            },
            false,
        ),
        FoldNext { state_slots } => (
            LirInstr::FoldNext {
                state_slots: *state_slots,
            },
            false,
        ),
        FoldDone => {
            ctx.dropped_ghost += 1;
            drop_value(ctx, ins);
            return None;
        }
        ParJoin { lanes } => {
            if ins.result.is_none() {
                // A void join is only a scheduling marker. Source lowering uses
                // a valued join, so ordinary programs never execute this stub.
                (LirInstr::ParJoin { lanes: *lanes }, false)
            } else if *lanes == 1 {
                // §4.6.5: one lane yields its binding, not a one-element tuple.
                // An erased unit/proof lane has no operand; its result is erased
                // with it rather than being replaced by a fabricated value.
                let operand = a(ctx, 0);
                let result_ty = ins
                    .result_ty
                    .clone()
                    .or_else(|| ins.result.and_then(|v| value_types.get(&v)).cloned())
                    .and_then(|ty| stored_lir_ty(&ty, &opts.layout));
                let has_result = operand.is_some();
                (
                    LirInstr::ValuedParJoin {
                        lanes: *lanes,
                        args: operand.into_iter().collect(),
                        ty: result_ty,
                        fields: Vec::new(),
                    },
                    has_result,
                )
            } else {
                // A valued multi-lane join is exactly the tuple constructor's
                // representation. Reuse its layout/field metadata so VM `Agg`
                // values and LLVM memory objects agree.
                let tuple_ty = ins
                    .result_ty
                    .clone()
                    .or_else(|| ins.result.and_then(|v| value_types.get(&v)).cloned())
                    .unwrap_or_else(|| {
                        Type::new(
                            TypeKind::Tuple(
                                ins.operands
                                    .iter()
                                    .map(|v| {
                                        value_types.get(v).cloned().unwrap_or_else(|| {
                                            Type::unit(lattice_ast::Span::dummy())
                                        })
                                    })
                                    .collect(),
                            ),
                            lattice_ast::Span::dummy(),
                        )
                    });
                let result_ty = stored_lir_ty(&tuple_ty, &opts.layout).unwrap_or(LirTy::Struct {
                    name: "tuple".into(),
                    size: 8,
                    align: 8,
                });
                let (args, fields) = constructor_parts(ins, Some(&tuple_ty), ctx, &opts.layout)?;
                (
                    LirInstr::ValuedParJoin {
                        lanes: *lanes,
                        args,
                        ty: Some(result_ty),
                        fields,
                    },
                    true,
                )
            }
        }
        // An indirect call is structural, not a runtime primitive (D-93): the
        // callee is an operand, so falling into the arm below would have made it
        // `Runtime { primitive: "op:call_value" }` — a hook nothing implements.
        FnAddr { symbol } => {
            let ty = ins
                .result_ty
                .clone()
                .and_then(|t| stored_lir_ty(&t, &opts.layout))
                .unwrap_or(LirTy::int(64, false));
            (
                LirInstr::FnAddr {
                    symbol: symbol.clone(),
                    ty,
                },
                true,
            )
        }
        CallValue { nargs } => {
            let callee = a(ctx, 0)?;
            let formal = ins.signature.as_ref().map(|s| s.params.clone());
            let mut args = Vec::new();
            for (i, operand) in ins
                .operands
                .iter()
                .skip(1)
                .take((*nargs as usize).min(ins.operands.len().saturating_sub(1)))
                .enumerate()
            {
                let ty = formal
                    .as_ref()
                    .and_then(|ps| ps.get(i))
                    .and_then(|t| stored_lir_ty(t, &opts.layout))
                    .or_else(|| {
                        value_types
                            .get(operand)
                            .and_then(|t| stored_lir_ty(t, &opts.layout))
                    });
                let Some(ty) = ty else { continue };
                if let Some(value) = ctx.value(*operand) {
                    args.push((value, ty));
                }
            }
            let returns = ins
                .signature
                .as_ref()
                .map(|s| s.rets.clone())
                .or_else(|| ins.result_ty.clone().map(|t| vec![t]))
                .unwrap_or_default();
            let rets = returns
                .iter()
                .filter_map(|t| stored_lir_ty(t, &opts.layout))
                .collect::<Vec<_>>();
            (LirInstr::CallValue { callee, args, rets }, true)
        }
        other => {
            // Everything else (tensors, vector lanes, gradients) is a runtime
            // primitive: the VM and the LLVM backend implement the same set.
            ctx.runtime += 1;
            (
                LirInstr::Runtime {
                    primitive: op_primitive(other),
                    args: ctx.values(&ins.operands),
                },
                true,
            )
        }
    };

    let result = if has_result { out_val(ctx, ins) } else { None };
    // `Secret` results are zeroised before they die (§11.1). The Core type of a
    // constructed aggregate names the wrapper, which is where a secret temporary
    // is created.
    if let (true, Some(nv), Op::Construct { ty, .. }) = (opts.zeroize_secrets, result, &ins.op) {
        if ty
            .split(['[', '<'])
            .next()
            .map(|t| t.trim() == "Secret")
            .unwrap_or(false)
        {
            secrets.push(nv);
        }
    }
    if !has_result {
        drop_value(ctx, ins);
    }
    Some((instr, result))
}

fn arith_name(k: ArithKind) -> &'static str {
    match k {
        ArithKind::Add => "add",
        ArithKind::Sub => "sub",
        ArithKind::Mul => "mul",
    }
}

/// The runtime primitive name for an op that LIR does not model structurally.
fn op_primitive(op: &Op) -> String {
    match op {
        Op::ChanSend => "chan.send".into(),
        Op::ChanRecv => "chan.recv".into(),
        Op::MutexLock => "mutex.lock".into(),
        Op::MutexUnlock => "mutex.unlock".into(),
        Op::ArcNew => "arc.new".into(),
        Op::ArcClone => "arc.clone".into(),
        Op::ArcBorrow => "arc.borrow".into(),
        Op::ArcDropLast => "arc.drop_last".into(),
        Op::CellNew => "cell.new".into(),
        Op::CellTryAcquire => "cell.try_acquire".into(),
        Op::CellRelease => "cell.release".into(),
        Op::CellIntoInner => "cell.into_inner".into(),
        Op::BoxNew => "box.new".into(),
        Op::BoxIntoInner => "box.into_inner".into(),
        Op::Atomic { op, .. } => format!("atomic:{op:?}"),
        Op::Spawn => "task.spawn".into(),
        Op::Join => "task.join".into(),
        Op::Cancel => "task.cancel".into(),
        Op::Grad { .. } => "grad".into(),
        other => format!("op:{}", other.family()),
    }
}

fn translate_term(
    t: &Terminator,
    ctx: &Ctx,
    _entry: RegionId,
    core: &CoreFn,
    opts: &EraseOptions,
) -> LirTerm {
    // Arguments are positional, so an argument whose parameter was erased (a
    // `()` block parameter, a token) must go too. Keeping it shifted every later
    // argument by one slot: `for i in 0..n with (acc = 0) { if i < 2 { acc = acc
    // + 1; } }` bound `()` to the accumulator and returned unit.
    let args_to = |target: RegionId, args: &[ValueId]| -> Vec<u32> {
        let params = core
            .regions
            .iter()
            .find(|r| r.id == target)
            .map(|r| r.params.clone())
            .unwrap_or_default();
        args.iter()
            .enumerate()
            .filter(|(k, _)| match params.get(*k) {
                // `()` and token parameters have no runtime representation, so
                // the argument that would fill them is dropped as well.
                Some((_, ty)) => lir_ty(ty, &opts.layout).is_some(),
                None => true,
            })
            .filter_map(|(_, a)| ctx.value(*a))
            .collect()
    };
    match t {
        Terminator::Br {
            cond,
            then_args,
            then_region,
            else_args,
            else_region,
        } => LirTerm::Br {
            cond: ctx.value(*cond).unwrap_or(0),
            then_args: args_to(*then_region, then_args),
            then_region: *then_region,
            else_args: args_to(*else_region, else_args),
            else_region: *else_region,
        },
        Terminator::Jmp { target, args } => LirTerm::Jmp {
            target: *target,
            args: args_to(*target, args),
        },
        Terminator::Ret(vs, writebacks) => {
            // Core returns are positional. Filter both sides by the declared
            // return types: an erased field must not leave a hole or shift a
            // later scalar into the wrong C/LIR return slot. If the lists have
            // different lengths, retain the values so validation reports the
            // malformed lowering instead of silently repairing it.
            let values = if core.rets.len() == vs.len() {
                vs.iter()
                    .zip(&core.rets)
                    .filter(|(_, ty)| stored_lir_ty(ty, &opts.layout).is_some())
                    .filter_map(|(v, _)| ctx.value(*v))
                    .collect()
            } else {
                ctx.values(vs)
            };
            LirTerm::Ret(
                values,
                writebacks
                    .iter()
                    .filter_map(|(index, v)| ctx.value(*v).map(|v| (*index, v)))
                    .collect(),
            )
        }
        Terminator::Unreachable => LirTerm::Unreachable,
        Terminator::Suspend(target, args) => LirTerm::Suspend {
            target: *target,
            args: args_to(*target, args),
        },
        Terminator::FoldBrk(t) | Terminator::ParJoin(t) => LirTerm::Jmp {
            target: *t,
            args: Vec::new(),
        },
        Terminator::Yield(vs, target, args) => LirTerm::Yield {
            values: vs.iter().filter_map(|v| ctx.value(*v)).collect(),
            target: *target,
            args: args_to(*target, args),
        },
        Terminator::Stop(vs) => {
            // A stream `stop` is the pump's completion: the retained
            // values are the task result, exactly like a return.
            let values = if core.rets.len() == vs.len() {
                vs.iter()
                    .zip(&core.rets)
                    .filter(|(_, ty)| stored_lir_ty(ty, &opts.layout).is_some())
                    .filter_map(|(v, _)| ctx.value(*v))
                    .collect()
            } else {
                ctx.values(vs)
            };
            LirTerm::Ret(values, Vec::new())
        }
    }
}

/// Split an async function at its suspension points (§11.1).
fn state_machines(f: &LirFn, core: &CoreFn) -> Vec<LirFn> {
    let suspend_targets: Vec<RegionId> = core
        .regions
        .iter()
        .filter_map(|r| match r.term {
            Terminator::Suspend(t, _) => Some(t),
            // A stream yield cuts the poll the same way (D-104 driver):
            // its continuation region's parameters are future state.
            Terminator::Yield(_, t, _) => Some(t),
            _ => None,
        })
        .collect();
    if suspend_targets.is_empty() {
        return Vec::new();
    }
    // The future state holds every region parameter of a resume target.
    let mut slots: Vec<(String, u32, LirTy)> = Vec::new();
    let mut offset = 0u32;
    for r in &f.regions {
        if suspend_targets.contains(&r.id) {
            for (v, t) in &r.params {
                slots.push((format!("R{}_v{}", r.id, v), offset, t.clone()));
                offset += t.size().unwrap_or(8);
            }
        }
    }
    let mut polls = vec![LirFn {
        // The poll function keeps the original name: entry lookup (`main`)
        // and call targets resolve by it, and `is_poll` distinguishes it
        // (renaming to `$poll` broke entry resolution, D-104 phase 2).
        name: f.name.clone(),
        core_hash: f.core_hash.clone(),
        hash: Hash::zero(),
        params: f.params.clone(),
        // The poll function keeps the original result types: `Ret` is Ready
        // with typed values, `Suspend` is Pending with resume inputs
        // (D-104 phase 2). Encoding Ready as one u64 state word was the
        // sketch this replaces.
        rets: f.rets.clone(),
        entry: f.entry,
        regions: f.regions.clone(),
        is_poll: true,
        state_slots: slots,
        calls: f.calls.clone(),
    }];
    for p in &mut polls {
        p.compute_hash();
    }
    polls
}

fn make_poll(mut polls: Vec<LirFn>, _f: LirFn) -> LirFn {
    polls.remove(0)
}

/// Erase a whole program.
pub fn erase_program(prog: &CoreProgram, opts: &EraseOptions) -> (LirProgram, EraseReport) {
    let mut report = EraseReport::default();
    let mut functions = Vec::new();
    for f in &prog.functions {
        functions.push(erase_fn(f, opts, &mut report));
    }
    resolve_short_targets(&mut functions);
    let exports = crate::exports::ExportTable::build(&functions, opts);
    let mut program = LirProgram {
        functions,
        exports,
        // The layout the erasure already computed for every aggregate, kept
        // on the program: a `LirTy::Struct` carries only a size and an
        // alignment, and the VM needs the field types to take an aggregate
        // image apart (Debug, equality, hashing).
        layouts: opts.layout.clone(),
        aggregates: Default::default(),
    };
    // The same information in the form an executor reads, so that a bundle can
    // carry a program without carrying the frontend (`lattice_lir::payload`).
    program.resolve_aggregates();
    (program, report)
}

/// Short method targets (`Fnv1a64::write_u64`, `u64::hash`) are emitted by
/// lowering/monomorphisation when the concrete impl lives in a stdlib
/// module: the runtime symbol is qualified (`core::hash::Fnv1a64::write_u64`)
/// and no backend resolved the short form, so the call died with
/// `no such function` (Phase C). Resolve each call target that is not
/// already a function name to the unique function whose name (before any
/// `@` specialization suffix) ends with `::{target}`; ambiguous or
/// unmatched targets are left untouched so they fail loudly at the backend
/// that cannot resolve them.
fn resolve_short_targets(functions: &mut [LirFn]) {
    let names: Vec<String> = functions.iter().map(|f| f.name.clone()).collect();
    let known: BTreeSet<&str> = names.iter().map(String::as_str).collect();
    for f in functions.iter_mut() {
        for region in &mut f.regions {
            for ins in &mut region.instrs {
                let target = match ins {
                    LirInstr::Call { target, .. } => target,
                    _ => continue,
                };
                if known.contains(target.as_str())
                    || !target.contains("::")
                    || target.starts_with("__lat")
                    || target.starts_with("cap:")
                    || target.starts_with("fnptr")
                    || target.starts_with('#')
                {
                    continue;
                }
                let suffix = format!("::{target}");
                let mut found: Option<String> = None;
                for name in &names {
                    let base = name.split('@').next().unwrap_or(name);
                    if base.ends_with(&suffix) {
                        if found.is_some() {
                            found = None;
                            break;
                        }
                        found = Some(name.clone());
                    }
                }
                if let Some(full) = found {
                    *target = full;
                }
            }
        }
    }
}

fn erasure_diagnostic(function: &str, message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Erasure,
        Span::dummy(),
        format!("function `{function}`: {}", message.into()),
    )
    .with_subcode("LIR_INVALID")
}

fn check_lir_value(
    defined: &BTreeSet<LirValue>,
    function: &str,
    region: u32,
    value: LirValue,
    use_site: &str,
) -> Result<(), Diagnostic> {
    if defined.contains(&value) {
        return Ok(());
    }
    Err(erasure_diagnostic(
        function,
        format!("region R{region} uses undefined LIR value %{value} in {use_site}"),
    ))
}

fn check_lir_values(
    defined: &BTreeSet<LirValue>,
    function: &str,
    region: u32,
    values: impl IntoIterator<Item = LirValue>,
    use_site: &str,
) -> Result<(), Diagnostic> {
    for value in values {
        check_lir_value(defined, function, region, value, use_site)?;
    }
    Ok(())
}

/// Check the part of LIR that must not be silently repaired by the backend.
///
/// Erasure can intentionally remove a value only when its Core type had no
/// runtime representation. If a reachable `ret` no longer has the number of
/// values required by the function signature, there is no honest LIR value to
/// emit. Callers must reject that program instead of emitting `ret void` (or
/// substituting zero) for a declared non-unit result. Operands and branch
/// targets are checked as well: a missing SSA definition is an erasure error,
/// not an invitation for the VM or LLVM backend to substitute zero.
pub fn validate_program(program: &LirProgram) -> Result<(), Diagnostic> {
    // Validate export signatures before they reach a C header or backend.
    // Multi-value exports use the caller-owned result structure defined by
    // `exports::result_struct`; scalar and single-aggregate exports retain
    // their original ABI.
    for export in &program.exports.entries {
        if export.rets.len() > 1
            && crate::exports::result_struct(&export.symbol, &export.rets).is_none()
        {
            return Err(Diagnostic::new(
                ErrorCode::RawEscape,
                Span::dummy(),
                format!(
                    "multi-value export `{}` has no computable C result layout",
                    export.name
                ),
            )
            .with_subcode("RAW_ESCAPE"));
        }
        for ty in export.params.iter().chain(export.rets.iter()) {
            if let LirTy::Struct { name, size, align } = ty {
                let Some(c) = program.exports.structs.get(name) else {
                    return Err(Diagnostic::new(
                        ErrorCode::NotPodCabi,
                        Span::dummy(),
                        format!(
                            "export `{}` uses aggregate `{name}`, which is not a non-empty #[repr(\"C\")] C ABI struct",
                            export.name
                        ),
                    )
                    .with_subcode("NOT_CABI"));
                };
                if *size == 0 || c.size == 0 {
                    return Err(Diagnostic::new(
                        ErrorCode::NotPodCabi,
                        Span::dummy(),
                        format!(
                            "export `{}` has a zero-sized C aggregate `{name}`",
                            export.name
                        ),
                    )
                    .with_subcode("NOT_CABI"));
                }
                if *size != c.size || *align != c.align {
                    return Err(Diagnostic::new(
                        ErrorCode::Erasure,
                        Span::dummy(),
                        format!(
                            "export `{}` has inconsistent layout for C aggregate `{name}`",
                            export.name
                        ),
                    )
                    .with_subcode("LAYOUT_MISMATCH"));
                }
            }
        }
    }
    for f in &program.functions {
        let poll = f.is_poll;
        let mut defined = BTreeSet::new();
        for (v, _) in &f.params {
            defined.insert(*v);
        }
        for r in &f.regions {
            for (v, _) in &r.params {
                defined.insert(*v);
            }
            for i in 0..r.instrs.len() {
                if let Some(v) = r.result_of(i) {
                    defined.insert(v);
                }
            }
        }

        // The validation closures below only read the definition set. Keep a
        // shared reference so checking one edge cannot move the set needed by
        // the next region.
        let defined = &defined;
        let mut reachable = BTreeSet::new();
        let mut pending = vec![f.entry];
        while let Some(id) = pending.pop() {
            if !reachable.insert(id) {
                continue;
            }
            let Some(region) = f.region(id) else {
                return Err(erasure_diagnostic(
                    &f.name,
                    format!("entry or edge refers to missing region R{id}"),
                ));
            };
            match &region.term {
                LirTerm::Br {
                    then_region,
                    else_region,
                    ..
                } => {
                    pending.push(*then_region);
                    pending.push(*else_region);
                }
                LirTerm::Jmp { target, .. } => pending.push(*target),
                _ => {}
            }
        }

        // Check edges while walking the graph as well as in the region pass
        // below. The latter also covers malformed code in an unreachable
        // region, which must not be hidden by reachability filtering.
        //
        // One buffer, cleared per instruction: an instruction's reads are asked
        // of the instruction itself, never re-enumerated here.
        let mut reads = Vec::new();
        for r in &f.regions {
            let check_edge =
                |target: u32, args: &[LirValue], site: &str| -> Result<(), Diagnostic> {
                    if f.region(target).is_none() {
                        return Err(erasure_diagnostic(
                            &f.name,
                            format!("region R{} has {site} to missing region R{target}", r.id),
                        ));
                    }
                    check_lir_values(defined, &f.name, r.id, args.iter().copied(), site)
                };

            for (index, ins) in r.instrs.iter().enumerate() {
                let site = format!("instruction {index}");
                // What an instruction reads is `LirInstr::reads_into`'s answer,
                // not a second match here: the VM moves a value out of its slot
                // on the last read, so the two enumerations disagreeing would be
                // a miscompile (`lattice_vm::machine`).
                reads.clear();
                ins.reads_into(&mut reads);
                check_lir_values(defined, &f.name, r.id, reads.iter().copied(), &site)?;
            }

            match &r.term {
                LirTerm::Br {
                    cond,
                    then_args,
                    then_region,
                    else_args,
                    else_region,
                } => {
                    check_lir_value(defined, &f.name, r.id, *cond, "branch condition")?;
                    check_edge(*then_region, then_args, "then edge")?;
                    check_edge(*else_region, else_args, "else edge")?;
                }
                LirTerm::Jmp { target, args } => {
                    check_edge(*target, args, "jump")?;
                }
                LirTerm::Suspend { target, args } => {
                    check_edge(*target, args, "suspend")?;
                }
                LirTerm::Yield {
                    values,
                    target,
                    args,
                } => {
                    check_lir_values(defined, &f.name, r.id, values.iter().copied(), "yield")?;
                    check_edge(*target, args, "yield edge")?;
                }
                LirTerm::Ret(values, _) => {
                    check_lir_values(defined, &f.name, r.id, values.iter().copied(), "return")?;
                    // Generated poll functions retain the original regions and
                    // result types: `Ret` is Ready, `Suspend` is Pending.
                    if !poll && reachable.contains(&r.id) && values.len() != f.rets.len() {
                        return Err(erasure_diagnostic(
                            &f.name,
                            format!(
                                "region R{} returns {} value(s), but the LIR signature requires {}",
                                r.id,
                                values.len(),
                                f.rets.len()
                            ),
                        ));
                    }
                }
                LirTerm::PollPending(_) | LirTerm::Unreachable => {}
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lir::{LirInstr, LirTerm};
    use lattice_ast::core::{
        ArithMode, CoreParam, CoreRegion, Decay, FloatTy, LitVal, RegionId, Terminator,
    };
    use lattice_ast::surface::Mode;
    use lattice_ast::Hash;

    fn param(name: &str, ty: &str) -> CoreParam {
        CoreParam {
            name: name.into(),
            ty: crate::test_type(ty),
            mode: Mode::Elided,
        }
    }

    fn region(id: RegionId, instrs: Vec<CoreInstr>, term: Terminator) -> CoreRegion {
        CoreRegion {
            id,
            label: format!("r{id}"),
            params: Vec::new(),
            instrs,
            term,
        }
    }

    fn instr(
        result: Option<ValueId>,
        op: Op,
        operands: Vec<ValueId>,
        lits: Vec<LitVal>,
    ) -> CoreInstr {
        CoreInstr {
            result,
            op,
            operands,
            lits,
            cert: None,
            trap: false,
            result_ty: None,
            signature: None,
        }
    }

    fn add_fn() -> CoreFn {
        let entry = region(
            0,
            vec![
                instr(None, Op::Ghost { note: "cap".into() }, vec![], vec![]),
                instr(
                    Some(2),
                    Op::Arith {
                        kind: ArithKind::Add,
                        ty: PrimTy::U32,
                        mode: ArithMode::Wrap,
                    },
                    vec![0, 1],
                    vec![],
                ),
                instr(
                    None,
                    Op::Assert {
                        tactic: "lia".into(),
                    },
                    vec![],
                    vec![],
                ),
                instr(Some(3), Op::CapCheck { cap: "sql".into() }, vec![], vec![]),
            ],
            Terminator::Ret(vec![2], Vec::new()),
        );
        CoreFn {
            hash: Hash::zero(),
            name: "add".into(),
            params: vec![param("a", "u32"), param("b", "u32")],
            rets: vec![crate::test_type("u32")],
            entry: 0,
            regions: vec![entry],
            kind: FnKind::Sync,
            eff: vec![],
            cost: vec![],
        }
    }

    #[test]
    fn scalar_reduce_is_structured_not_a_runtime_primitive() {
        let mut f = add_fn();
        f.params = vec![param("a", "f64"), param("b", "f64")];
        f.rets = vec![crate::test_type("f64")];
        f.regions[0].instrs = vec![CoreInstr {
            result: Some(2),
            op: Op::Reduce {
                op: "fsub".into(),
                order: lattice_ast::core::ReduceOrder::Tree,
            },
            operands: vec![0, 1],
            lits: Vec::new(),
            cert: None,
            trap: false,
            result_ty: Some(crate::test_type("f64")),
            signature: None,
        }];
        f.regions[0].term = Terminator::Ret(vec![2], Vec::new());
        let mut report = EraseReport::default();
        let lir = erase_fn(&f, &EraseOptions::default(), &mut report);
        assert_eq!(report.runtime_primitives, 0);
        match &lir.regions[0].instrs[0] {
            LirInstr::Reduce {
                op,
                args,
                order,
                ty,
            } => {
                assert_eq!(op, "fsub");
                assert_eq!(args, &vec![0, 1]);
                assert_eq!(*order, lattice_ast::core::ReduceOrder::Tree);
                assert_eq!(ty, &LirTy::float(FloatTy::F64));
            }
            other => panic!("expected structured reduce, got {other:?}"),
        }
    }

    #[test]
    fn ghost_assert_and_capcheck_disappear() {
        let mut report = EraseReport::default();
        let lir = erase_fn(&add_fn(), &EraseOptions::default(), &mut report);
        assert_eq!(report.dropped_ghost_ops, 2, "ghost and assert");
        assert_eq!(report.dropped_token_ops, 1, "the capability check");
        assert_eq!(lir.regions[0].instrs.len(), 1);
        match &lir.regions[0].instrs[0] {
            LirInstr::Bin { op, lhs, rhs, .. } => {
                assert!(op.starts_with("add"));
                assert_eq!((*lhs, *rhs), (0, 1));
            }
            other => panic!("expected the add, got {other:?}"),
        }
        assert_eq!(lir.regions[0].term, LirTerm::Ret(vec![2], Vec::new()));
    }

    #[test]
    fn a_literal_defined_value_becomes_a_const() {
        let f = CoreFn {
            hash: Hash::zero(),
            name: "lit".into(),
            params: Vec::new(),
            rets: vec![crate::test_type("i64")],
            entry: 0,
            regions: vec![region(
                0,
                vec![instr(
                    Some(1),
                    Op::Ghost {
                        note: "literal 42".into(),
                    },
                    vec![],
                    vec![LitVal::Int(42)],
                )],
                Terminator::Ret(vec![1], Vec::new()),
            )],
            kind: FnKind::Sync,
            eff: vec![],
            cost: vec![],
        };
        let mut report = EraseReport::default();
        let lir = erase_fn(&f, &EraseOptions::default(), &mut report);
        match &lir.regions[0].instrs[0] {
            LirInstr::Const(LitVal::Int(42), ty) => assert_eq!(*ty, LirTy::int(64, true)),
            other => panic!("expected a const, got {other:?}"),
        }
    }

    #[test]
    fn c_alias_type_keys_take_c_signedness() {
        // `ty_name` keys the cast operands erasure derives from Core type
        // keys: without the `c_*` arms a cast to `c_int` fell through to the
        // `u64` default, so `rc != 0` over a bind result compared an `i32`
        // load against an identity-cast `i64` literal and the module did
        // not assemble (D-105).
        assert_eq!(ty_name("c_int"), LirTy::int(32, true));
        assert_eq!(ty_name("c_uint"), LirTy::int(32, false));
        assert_eq!(ty_name("c_long"), LirTy::int(64, true));
        assert_eq!(ty_name("c_ulong"), LirTy::int(64, false));
        assert_eq!(ty_name("c_size_t"), LirTy::int(64, false));
        assert_eq!(ty_name("c_ssize_t"), LirTy::int(64, true));
        assert_eq!(elem_lir_ty("c_int"), LirTy::int(32, true));
    }

    #[test]
    fn token_parameters_vanish() {
        let mut f = add_fn();
        f.params.insert(0, param("cap", "&Cap[sql]"));
        // Values shift: the parameters are now 0=cap, 1=a, 2=b, 3=sum.
        f.regions[0].instrs[1].operands = vec![1, 2];
        f.regions[0].instrs[1].result = Some(3);
        f.regions[0].term = Terminator::Ret(vec![3], Vec::new());
        let mut report = EraseReport::default();
        let lir = erase_fn(&f, &EraseOptions::default(), &mut report);
        assert_eq!(report.dropped_token_params, 1);
        assert_eq!(lir.params.len(), 2, "only the two integers survive");
        assert_eq!(lir.params[0].0, 0);
        assert_eq!(lir.params[1].0, 1);
    }

    #[test]
    fn erased_types_are_recognised() {
        for t in [
            "Cap[x]",
            "LockLevel[2]",
            "Region",
            "CellTicket",
            "Escrow[u64]",
            "Nat",
            "Fin[8]",
        ] {
            assert!(is_erased_type(&crate::test_type(t)), "{t} must erase");
        }
        for t in ["u32", "&u8", "(u8, u8)"] {
            assert!(!is_erased_type(&crate::test_type(t)), "{t} must survive");
        }
    }

    #[test]
    fn value_position_erasure_keeps_runtime_indices_and_unknown_fallbacks() {
        let env = LayoutEnv::default();
        for t in ["Cap[x]", "()", "&Cap[x]", "Secret[Cap[x]]"] {
            assert!(
                definitely_erased_type(&crate::test_type(t)),
                "{t} must be absent in a value position"
            );
        }
        for t in ["Fin[8]", "Nat", "&Fin[8]", "variant"] {
            assert!(
                !definitely_erased_type(&crate::test_type(t)),
                "{t} must not be treated as an unknown erased value"
            );
        }
        assert_eq!(
            stored_lir_ty(&crate::test_type("Fin[8]"), &env),
            Some(LirTy::u64())
        );
        assert!(stored_lir_ty(&crate::test_type("variant"), &env).is_none());
    }

    #[test]
    fn fold_and_par_bookkeeping_survive() {
        let f = CoreFn {
            hash: Hash::zero(),
            name: "loopy".into(),
            params: vec![param("n", "u32")],
            rets: vec![],
            entry: 0,
            regions: vec![region(
                0,
                vec![
                    instr(
                        None,
                        Op::FoldBegin {
                            decay: Decay::Half,
                            state_slots: 2,
                        },
                        vec![],
                        vec![],
                    ),
                    instr(None, Op::FoldNext { state_slots: 2 }, vec![], vec![]),
                    instr(None, Op::ParJoin { lanes: 3 }, vec![], vec![]),
                ],
                Terminator::Ret(vec![], Vec::new()),
            )],
            kind: FnKind::Sync,
            eff: vec![],
            cost: vec![],
        };
        let mut report = EraseReport::default();
        let lir = erase_fn(&f, &EraseOptions::default(), &mut report);
        assert!(matches!(
            lir.regions[0].instrs[0],
            LirInstr::FoldBegin {
                decay: Decay::Half,
                state_slots: 2
            }
        ));
        assert!(matches!(
            lir.regions[0].instrs[2],
            LirInstr::ParJoin { lanes: 3 }
        ));
    }

    #[test]
    fn unmodelled_ops_become_runtime_primitives() {
        let f = CoreFn {
            hash: Hash::zero(),
            name: "chan".into(),
            params: vec![param("c", "u64"), param("v", "u32")],
            rets: vec![],
            entry: 0,
            regions: vec![region(
                0,
                vec![instr(Some(2), Op::ChanSend, vec![0, 1], vec![])],
                Terminator::Ret(vec![], Vec::new()),
            )],
            kind: FnKind::Sync,
            eff: vec![],
            cost: vec![],
        };
        let mut report = EraseReport::default();
        let lir = erase_fn(&f, &EraseOptions::default(), &mut report);
        assert_eq!(report.runtime_primitives, 1);
        match &lir.regions[0].instrs[0] {
            LirInstr::Runtime { primitive, args } => {
                assert_eq!(primitive, "chan.send");
                assert_eq!(args, &vec![0, 1]);
            }
            other => panic!("expected a runtime primitive, got {other:?}"),
        }
    }

    #[test]
    fn hashes_are_content_addressed_and_stable() {
        let mut report = EraseReport::default();
        let a = erase_fn(&add_fn(), &EraseOptions::default(), &mut report);
        let b = erase_fn(&add_fn(), &EraseOptions::default(), &mut report);
        assert_eq!(a.hash.hex, b.hash.hex);
        let mut renamed = add_fn();
        renamed.name = "add2".into();
        let c = erase_fn(&renamed, &EraseOptions::default(), &mut report);
        assert_ne!(a.hash.hex, c.hash.hex, "the name participates in the hash");
    }

    #[test]
    fn async_functions_get_a_poll_function() {
        let f = CoreFn {
            hash: Hash::zero(),
            name: "fetch".into(),
            params: vec![param("x", "u32")],
            rets: vec![crate::test_type("u32")],
            entry: 0,
            regions: vec![
                region(0, vec![], Terminator::Suspend(1, Vec::new())),
                CoreRegion {
                    id: 1,
                    label: "resume".into(),
                    params: vec![(5, crate::test_type("u32"))],
                    instrs: vec![],
                    term: Terminator::Ret(vec![5], Vec::new()),
                },
            ],
            kind: FnKind::Async,
            eff: vec![],
            cost: vec![],
        };
        let mut report = EraseReport::default();
        let lir = erase_fn(&f, &EraseOptions::default(), &mut report);
        assert!(lir.is_poll);
        assert_eq!(lir.name, "fetch", "the poll function keeps the name");
        assert_eq!(report.poll_functions, 1);
        assert_eq!(
            lir.state_slots.len(),
            1,
            "the resume region's parameter is live"
        );
        assert_eq!(
            lir.rets,
            vec![LirTy::int(32, false)],
            "poll keeps the original result types: Ret is Ready"
        );
        assert!(
            matches!(lir.regions[0].term, LirTerm::Suspend { target: 1, .. }),
            "the suspend point survives erasure as a cut, not a jump"
        );
    }

    #[test]
    fn secret_temporaries_are_zeroised() {
        let f = CoreFn {
            hash: Hash::zero(),
            name: "hash_pw".into(),
            params: vec![param("pw", "Secret[u64]")],
            rets: vec![],
            entry: 0,
            regions: vec![region(
                0,
                vec![instr(
                    Some(1),
                    Op::Construct {
                        ty: "Secret[u64]".into(),
                        variant: None,
                        arity: 0,
                    },
                    vec![],
                    vec![],
                )],
                Terminator::Ret(vec![], Vec::new()),
            )],
            kind: FnKind::Sync,
            eff: vec![],
            cost: vec![],
        };
        let mut report = EraseReport::default();
        let lir = erase_fn(&f, &EraseOptions::default(), &mut report);
        assert!(report.zeroized >= 1, "a secret temporary must be zeroised");
        assert!(lir.regions[0]
            .instrs
            .iter()
            .any(|i| matches!(i, LirInstr::Zeroize(_))));
        // With zeroisation disabled the instruction is absent.
        let opts = EraseOptions {
            zeroize_secrets: false,
            ..EraseOptions::default()
        };
        let plain = erase_fn(&f, &opts, &mut report);
        assert!(!plain.regions[0]
            .instrs
            .iter()
            .any(|i| matches!(i, LirInstr::Zeroize(_))));
    }

    #[test]
    fn fma_keeps_its_addend_and_rounding_ops_stay_unary() {
        let f = CoreFn {
            hash: Hash::zero(),
            name: "float_ops".into(),
            params: vec![param("x", "f64"), param("y", "f64"), param("z", "f64")],
            rets: vec![crate::test_type("f64")],
            entry: 0,
            regions: vec![CoreRegion {
                id: 0,
                label: "entry".into(),
                params: Vec::new(),
                instrs: vec![
                    instr(Some(3), Op::FFma(FloatTy::F64), vec![0, 1, 2], vec![]),
                    instr(Some(4), Op::FFloor(FloatTy::F64), vec![3], vec![]),
                    instr(Some(5), Op::FCeil(FloatTy::F64), vec![3], vec![]),
                    instr(Some(6), Op::FTrunc(FloatTy::F64), vec![3], vec![]),
                ],
                term: Terminator::Ret(vec![6], Vec::new()),
            }],
            kind: FnKind::Sync,
            eff: vec![],
            cost: vec![],
        };
        let mut report = EraseReport::default();
        let lir = erase_fn(&f, &EraseOptions::default(), &mut report);
        match &lir.regions[0].instrs[0] {
            LirInstr::Tern {
                lhs, rhs, addend, ..
            } => assert_eq!((*lhs, *rhs, *addend), (0, 1, 2)),
            other => panic!("ffma lost an operand: {other:?}"),
        }
        for (index, expected) in ["ffloor", "fceil", "ftrunc"].into_iter().enumerate() {
            match &lir.regions[0].instrs[index + 1] {
                LirInstr::Un { op, operand, .. } => {
                    assert_eq!(op, expected);
                    assert_eq!(*operand, 3);
                }
                other => panic!("{expected} must be unary: {other:?}"),
            }
        }
        validate_program(&LirProgram {
            functions: vec![lir.clone()],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        })
        .expect("all fma and unary rounding operands are defined");

        let mut invalid = lir;
        invalid.regions[0].instrs[0] = LirInstr::Tern {
            op: "ffma".into(),
            lhs: 0,
            rhs: 1,
            addend: 999,
            ty: LirTy::float(FloatTy::F64),
        };
        let error = validate_program(&LirProgram {
            functions: vec![invalid],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        })
        .expect_err("an undefined fma addend must be rejected");
        assert!(
            error.message.contains("undefined LIR value %999"),
            "{error:?}"
        );
    }

    #[test]
    fn validation_rejects_a_missing_return_value() {
        let mut report = EraseReport::default();
        let valid = erase_fn(&add_fn(), &EraseOptions::default(), &mut report);
        validate_program(&LirProgram {
            functions: vec![valid.clone()],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        })
        .expect("a well-formed erased function");

        let mut invalid = valid;
        invalid.regions[0].term = LirTerm::Ret(Vec::new(), Vec::new());
        let error = validate_program(&LirProgram {
            functions: vec![invalid],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        })
        .expect_err("a missing value must not become ret void");
        assert_eq!(error.code, ErrorCode::Erasure);
        assert_eq!(error.subcode, Some("LIR_INVALID"));
        assert!(error.message.contains("function `add`"));
        assert!(error.message.contains("signature requires 1"));
    }

    #[test]
    fn validation_rejects_undefined_operands_and_edges() {
        let mut report = EraseReport::default();
        let mut valid = erase_fn(&add_fn(), &EraseOptions::default(), &mut report);
        let instruction = valid.regions[0]
            .instrs
            .iter_mut()
            .find(|instruction| matches!(instruction, LirInstr::Bin { .. }))
            .expect("the arithmetic instruction survives erasure");
        let LirInstr::Bin { lhs, .. } = instruction else {
            unreachable!()
        };
        *lhs = 999;
        let error = validate_program(&LirProgram {
            functions: vec![valid.clone()],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        })
        .expect_err("an undefined arithmetic operand");
        assert!(
            error.message.contains("undefined LIR value %999"),
            "{error:?}"
        );

        let mut missing_edge = erase_fn(&add_fn(), &EraseOptions::default(), &mut report);
        missing_edge.regions[0].term = LirTerm::Jmp {
            target: 99,
            args: Vec::new(),
        };
        let error = validate_program(&LirProgram {
            functions: vec![missing_edge],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        })
        .expect_err("an edge to a missing region");
        assert!(error.message.contains("missing region R99"), "{error:?}");
    }

    #[test]
    fn program_erasure_collects_exports() {
        let prog = CoreProgram {
            functions: vec![add_fn()],
        };
        let mut opts = EraseOptions::default();
        opts.exports.insert("add".into());
        let (lirprog, report) = erase_program(&prog, &opts);
        assert_eq!(report.functions, 1);
        assert_eq!(lirprog.exports.entries.len(), 1);
        assert!(lirprog.by_name("add").is_some());
    }
}
