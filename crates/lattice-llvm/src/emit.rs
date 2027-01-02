//! LIR → LLVM IR, opaque pointers (§11.2).
//!
//! Aggregates are memory objects behind `ptr`: the emitter never invents an
//! aggregate SSA type, so `repr("C")` layout is carried by the byte offsets in
//! `getelementptr`, exactly as the layout module computed them.

use lattice_ast::core::Decay;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use lattice_lir::exports::CStruct;
use lattice_lir::lir::{
    closure_env_layout, fn_sig_id, multi_return_layout, reduction_plan, BindFn, LirFn, LirInstr,
    LirProgram, LirTerm, LirTy,
};
use std::collections::BTreeMap;
use std::fmt::Write;

/// Native process-entry status metadata for a `Result[T, E]` return.
///
/// `Ok` maps to status zero.  For an `Err`, an integer/bool error payload is
/// converted to the C `i32` status; other error payloads use status one.  The
/// payload itself is not silently presented as a process result.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeResult {
    pub size: u32,
    pub align: u32,
    pub error_offset: u32,
    pub error_ty: Option<LirTy>,
}

/// Emission options.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EmitOptions {
    /// The target triple; `None` leaves it to the toolchain.
    pub triple: Option<String>,
    /// `--fp-mode strict` disables contraction and reassociation (§11.3).
    pub strict_fp: bool,
    /// Emit a `main` shim that calls the program's entry export.
    pub emit_main: bool,
    /// Source-typed `Result` returns keyed by their lowered function name.
    /// Library clients that construct LIR directly may leave this empty; the
    /// CLI fills it from Core so the shim does not guess an error payload type.
    pub native_results: BTreeMap<String, NativeResult>,
    /// Libraries named by the program's bind table (§7.2, D-105), linked with
    /// `-l<lib>` for executable/shared targets. The CLI fills this from the
    /// program's binds; a freestanding/static artifact declares the symbols
    /// but links nothing, leaving the resolution to its consumer.
    pub bind_libs: Vec<String>,
}

impl Default for EmitOptions {
    fn default() -> Self {
        EmitOptions {
            triple: None,
            strict_fp: true,
            emit_main: false,
            native_results: BTreeMap::new(),
            bind_libs: Vec::new(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum TrapHelperOp {
    Add,
    Sub,
    Mul,
    Neg,
}

impl TrapHelperOp {
    fn name(self) -> &'static str {
        match self {
            TrapHelperOp::Add => "add",
            TrapHelperOp::Sub => "sub",
            TrapHelperOp::Mul => "mul",
            TrapHelperOp::Neg => "neg",
        }
    }
}

struct Emitter {
    out: String,
    /// The first unsupported operation encountered. Emission stops returning
    /// an IR module as soon as this is set; a fallback must never become a
    /// different, plausible operation.
    error: Option<Diagnostic>,
    declared: Vec<(String, String)>,
    /// Runtime trap helpers needed by undischarged operational arithmetic.
    trap_helpers: std::collections::BTreeMap<String, (TrapHelperOp, LirTy)>,
    /// Type of every LIR value emitted so far.
    ///
    /// LIR does not carry result types — an instruction's type is on the
    /// operation (`Bin { ty }`, `Const(_, ty)`) — so the backend has to remember
    /// them to type the *operands* of a comparison: `icmp sgt i1 %v0, %v1` was
    /// emitted for `x > 3` because the result type of a comparison is `bool`.
    types: std::collections::BTreeMap<u32, LirTy>,
    /// Fresh SSA id for intermediate values introduced while lowering a
    /// structured reduction. It is reset for each function.
    next_value: Option<u32>,
    /// Fresh id for backend-only temporary names. Unlike LIR values, these
    /// names are not present in `results`; a per-function counter keeps two
    /// void stores (or two void loads) from reusing `%soff0`/`%addr0`.
    next_temp: u32,
    /// Internal LIR name -> external C/LLVM symbol for `#[export]` functions.
    export_symbols: std::collections::BTreeMap<String, String>,
    /// The program's bind table (§7.2): a call naming a key here crosses to
    /// the C symbol instead of a LIR function body (D-105).
    binds: std::collections::BTreeMap<String, BindFn>,
    /// Hash-based Core calls can name an exported function as well.
    export_hashes: std::collections::BTreeMap<String, String>,
    /// C layouts used by exported aggregate parameters and results.
    export_structs: std::collections::BTreeMap<String, CStruct>,
    /// Runtime symbols (notably enum tags) interned as module-level strings.
    /// A single global per spelling gives pointer equality the same meaning as
    /// structural equality of `Value::Sym` in the VM.
    symbols: std::collections::BTreeMap<String, u32>,
    /// Return signatures of functions emitted in this module.  Calls need the
    /// signature to select the caller-owned aggregate ABI; a builtin with the
    /// same SSA shape must not accidentally be changed.
    internal_returns: std::collections::BTreeMap<String, Vec<LirTy>>,
    /// String/bytes literal payloads interned as module-level constants, keyed
    /// by their bytes.  Identifier is the `@lat_str_N` suffix, so identical
    /// literals share one object and pointer identity keeps meaning value
    /// identity.
    strings: std::collections::BTreeMap<Vec<u8>, u32>,
    /// Stack slots of the function being emitted, in the order they were asked
    /// for, and where in `out` they belong.
    ///
    /// A value that has to be *addressed* — an aggregate temporary, a scalar
    /// spilled to be passed by pointer — is a stack slot.  Emitted where it is
    /// used, that `alloca` sits inside the enclosing region, and a `-O0` build
    /// re-executes it on every iteration of a loop: the stack grows by the slot
    /// size per iteration and a long loop dies by SIGSEGV (DEVIATIONS D-91).
    /// Slots are therefore written once, at the top of the entry block, and
    /// every execution of the site reuses its own slot — which is what clang's
    /// own `-O0` output does for a local variable.
    spills: String,
    /// Byte offset in `out` where `spills` is spliced in: after the entry
    /// region's `phi` nodes (`phi`s must be the first instructions of a block).
    spill_mark: Option<usize>,
    /// Values of the function being emitted whose storage outlives this
    /// frame: stored into another aggregate, passed to a callee, captured.
    /// A `Construct` landing here is heap-allocated, because an alloca in
    /// this frame dangles the moment the frame returns (`escaping_values`).
    escaping: std::collections::BTreeSet<u32>,
}

/// The hosted runtime's allocation header (`lat_alloc_len`) is 64 bytes and sits
/// immediately before the payload.  A literal gets the same header, with the
/// `LATS` magic instead of `LATT`, so `len` reads a static string exactly like
/// an allocated one and `lat_free` can tell that the object is not owned.
const LIT_HEADER_BYTES: usize = 64;
const LIT_STATIC_MAGIC: u64 = 0x4c41_5453;

impl Emitter {
    fn symbol(&self, name: &str) -> String {
        self.export_symbols
            .get(name)
            .cloned()
            .unwrap_or_else(|| mangle(name))
    }

    fn symbol_pointer(&mut self, name: &str) -> String {
        let next = self.symbols.len() as u32;
        let id = *self.symbols.entry(name.to_string()).or_insert(next);
        format!("@lat_symbol_{id}")
    }

    /// Resolve both source-name calls and content-addressed Core calls to an
    /// exported function.  Other hash calls retain their existing lowering.
    fn export_call_name(&self, target: &str) -> Option<String> {
        if self.export_symbols.contains_key(target) {
            return Some(target.to_string());
        }
        target
            .strip_prefix('#')
            .and_then(|hash| self.export_hashes.get(hash))
            .cloned()
    }

    fn ty_of(&self, v: &u32) -> LirTy {
        self.types.get(v).cloned().unwrap_or(LirTy::int(64, true))
    }

    fn fresh_value(&mut self) -> Option<u32> {
        let value = self.next_value?;
        self.next_value = value.checked_add(1);
        Some(value)
    }

    fn fresh_temp(&mut self) -> Option<u32> {
        let value = self.next_temp;
        self.next_temp = value.checked_add(1)?;
        Some(value)
    }

    /// Intern a literal payload and return the global that carries it.
    ///
    /// A string literal used to erase to `LirTy::Ptr` with no object behind it:
    /// the emitter fell through to `add ptr 0, 0`, which is not IR, so any
    /// native program with a string literal failed in clang (D-65).
    fn string_pointer(&mut self, bytes: &[u8]) -> String {
        let next = self.strings.len() as u32;
        let id = *self.strings.entry(bytes.to_vec()).or_insert(next);
        format!("@lat_str_{id}")
    }

    /// A compiler-generated §12.2 traversal call reached a native target.
    ///
    /// `__lat_derive_*` is executed by the VM's reflective walker, which works
    /// on `Value`s and host sinks; no target has that walker, so the call used
    /// to be emitted as a reference to an undefined symbol and clang rejected
    /// the module with `use of undefined value '@lat___lat_derive_…'`. Failing
    /// here says which operation is missing instead of leaking a linker-shaped
    /// error, and `lat check` is unchanged (it stops before erasure).
    fn fail_derive(&mut self, operation: &str) {
        if self.error.is_some() {
            return;
        }
        let what = match operation {
            "debug" => "`Debug::fmt_debug`",
            "to-string" => "`std::fmt::to_string` (derived `Debug`)",
            "render" => "`Debug::fmt_debug` (a `format!` hole)",
            "hash" | "hash-value" => "`Hash::hash`",
            "serialize" | "to-json" | "to-bytes" => "`Serialize::serialize`",
            "deserialize" | "from-json" | "from-bytes" => "`Deserialize::deserialize`",
            other => other,
        };
        self.error = Some(
            Diagnostic::new(
                ErrorCode::Backend,
                Span::dummy(),
                format!(
                    "derived {what} has no runtime for this target: the §12.2 traversal \
                     `__lat_derive_{operation}` is implemented only by the VM, so the program \
                     cannot execute natively (DEVIATIONS D-65). Run it with `lat run`, or derive \
                     `Clone`/`Eq`/`Ord`/`Free`/`Default`, which are written as field walks and \
                     compile for every backend"
                ),
            )
            .with_subcode("DERIVE_RUNTIME"),
        );
    }

    /// Write one instruction only after the translator agrees that this is what
    /// the LIR operation means for its operand type (D-71).
    ///
    /// The backend is not trusted here: the emitter still decides what to write,
    /// and the decision is checked against an independent table before the
    /// instruction reaches the module. A disagreement — and a cell the table does
    /// not describe — fails the build instead of shipping a "similar" instruction.
    fn emit_translated(&mut self, line: String, expected: Option<crate::translate::Expected>) {
        let Some(expected) = expected else {
            let d = crate::translate::refusal(
                &line,
                "the translation table has no cell for this operation",
            );
            if self.error.is_none() {
                self.error = Some(d);
            }
            return;
        };
        if let Err(problem) = crate::translate::validate(&line, &expected) {
            let d = crate::translate::refusal(&line, &problem);
            if self.error.is_none() {
                self.error = Some(d);
            }
            return;
        }
        let _ = writeln!(self.out, "  {line}");
    }

    fn fail(&mut self, message: impl Into<String>) {
        if self.error.is_none() {
            self.error = Some(
                Diagnostic::new(ErrorCode::Erasure, Span::dummy(), message)
                    .with_subcode("UNSUPPORTED_OP"),
            );
        }
    }
}

impl Emitter {
    fn declare(&mut self, name: &str, ret: &str, params: &[&str]) {
        if self.declared.iter().any(|(n, _)| n == name) {
            return;
        }
        self.declared.push((
            name.to_string(),
            format!("declare {} @{}({})", ret, name, params.join(", ")),
        ));
    }
    /// Record a stack slot for the function's entry block.
    ///
    /// `line` is the whole `alloca` definition, with the name the site already
    /// uses, so the slot keeps the SSA identity (`%v67`, `%agg3`) the rest of
    /// the region refers to; only *where* it is defined changes.  Nothing is
    /// written until the function is emitted, because the entry block is
    /// already behind us by the time the instruction that needs the slot is
    /// reached.
    fn spill(&mut self, line: String) {
        let _ = writeln!(self.spills, "  {line}");
    }

    fn need_intrinsic(&mut self, name: &str, ret: &str, params: &[&str]) -> String {
        self.declare(name, ret, params);
        name.to_string()
    }

    fn trap_helper(&mut self, op: TrapHelperOp, ty: &LirTy) -> String {
        let (bits, signed) = match ty {
            LirTy::Int { bits, signed } => (*bits, *signed),
            _ => (64, true),
        };
        let name = format!(
            "lat_trap_{}_{}_{}",
            op.name(),
            bits,
            if signed { "s" } else { "u" }
        );
        self.trap_helpers.insert(name.clone(), (op, ty.clone()));
        name
    }
}

fn trap_binary_op(op: &str) -> Option<TrapHelperOp> {
    match op {
        "addTrap" => Some(TrapHelperOp::Add),
        "subTrap" => Some(TrapHelperOp::Sub),
        "mulTrap" => Some(TrapHelperOp::Mul),
        _ => None,
    }
}

fn ir_ty(t: &LirTy) -> String {
    match t {
        // A unit *value* still needs a type in SSA: LLVM has no void values, and
        // `%v22 = add void 0, 0` (which is what `Unit => "void"` produced for
        // every `()` constant) is not IR. The placeholder is never observed —
        // unit-typed region parameters are erased before this point.
        LirTy::Unit => "i8".into(),
        LirTy::Bool => "i1".into(),
        LirTy::Int { bits, .. } => format!("i{bits}"),
        LirTy::Float { bits: 16 } => "half".into(),
        LirTy::Float { bits: 32 } => "float".into(),
        LirTy::Float { .. } => "double".into(),
        // Opaque pointers: an aggregate lives in memory and is reached by `ptr`.
        // A slice is two words: the address and the live element count. It is a
        // first-class value, not a pointer plus a convention (D-01.4).
        LirTy::Slice { .. } => "{ ptr, i64 }".into(),
        LirTy::Ptr { .. } | LirTy::Arr { .. } | LirTy::Struct { .. } | LirTy::Fn { .. } => {
            "ptr".into()
        }
        LirTy::Erased => "i8".into(),
    }
}

fn llvm_struct_name(name: &str) -> String {
    let mut out = String::from("%struct.");
    for c in name.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            out.push(c);
        } else {
            out.push('_');
        }
    }
    out
}

fn llvm_c_ty(ty: &LirTy) -> String {
    match ty {
        LirTy::Unit | LirTy::Erased => "i8".into(),
        LirTy::Bool => "i1".into(),
        LirTy::Int { bits, .. } => format!("i{bits}"),
        LirTy::Float { bits: 16 } => "half".into(),
        LirTy::Float { bits: 32 } => "float".into(),
        LirTy::Float { .. } => "double".into(),
        LirTy::Ptr { .. } | LirTy::Fn { .. } => "ptr".into(),
        LirTy::Slice { .. } => "{ ptr, i64 }".into(),
        LirTy::Arr { elem, len } => format!("[{} x {}]", len, llvm_c_ty(elem)),
        LirTy::Struct { name, .. } => llvm_struct_name(name),
    }
}

/// Build an LLVM struct with explicit C padding.  LLVM's target data layout
/// then sees the same size and field offsets as the C11 declaration.
fn llvm_struct_body(c: &CStruct) -> String {
    let mut fields = c.fields.iter().collect::<Vec<_>>();
    fields.sort_by_key(|field| field.offset);
    let mut parts = Vec::new();
    let mut cursor = 0u32;
    for field in fields {
        if field.offset > cursor {
            parts.push(format!("[{} x i8]", field.offset - cursor));
        }
        parts.push(llvm_c_ty(&field.ty));
        let size = field.ty.size().unwrap_or(1).max(1);
        cursor = field.offset.saturating_add(size);
    }
    if c.size > cursor {
        parts.push(format!("[{} x i8]", c.size - cursor));
    }
    format!("{{ {} }}", parts.join(", "))
}

/// Escape bytes for an LLVM `c"..."` literal: only printable ASCII stays, and
/// `"`/`\` are the two characters LLVM requires in octal-like escapes.
fn llvm_byte_literal(bytes: &[u8]) -> String {
    let mut out = String::new();
    for byte in bytes {
        match *byte {
            b'"' => out.push_str("\\22"),
            b'\\' => out.push_str("\\5c"),
            0x20..=0x7e => out.push(*byte as char),
            other => out.push_str(&format!("\\{other:02X}")),
        }
    }
    out
}

fn llvm_symbol_literal(symbol: &str) -> String {
    llvm_byte_literal(symbol.as_bytes())
}

fn int_literal(i: i128, bits: u8) -> String {
    if bits >= 128 {
        return i.to_string();
    }
    let modulus = 1i128 << bits;
    let low = i & (modulus - 1);
    if low & (modulus >> 1) != 0 {
        (low - modulus).to_string()
    } else {
        low.to_string()
    }
}

fn mangle(name: &str) -> String {
    let mut s = String::from("lat_");
    for c in name.chars() {
        if c.is_ascii_alphanumeric() || c == '_' {
            s.push(c);
        } else {
            s.push('_');
        }
    }
    s
}

/// Emit the small runtime helpers used when an operational arithmetic proof
/// was not discharged. A helper keeps the overflow branch out of the source
/// region graph: overflow calls `llvm.trap`, while the non-overflow path returns
/// the same wrapped value that the VM would produce before its range check.
fn emit_trap_helpers(e: &mut Emitter) {
    let helpers = e
        .trap_helpers
        .iter()
        .map(|(name, (op, ty))| (name.clone(), *op, ty.clone()))
        .collect::<Vec<_>>();
    for (name, op, ty) in helpers {
        let it = ir_ty(&ty);
        let (bits, signed) = match ty {
            LirTy::Int { bits, signed } => (bits, signed),
            _ => (64, true),
        };
        let prefix = if signed { "s" } else { "u" };
        let operation = match op {
            TrapHelperOp::Add => "add",
            TrapHelperOp::Sub | TrapHelperOp::Neg => "sub",
            TrapHelperOp::Mul => "mul",
        };
        let intrinsic = format!("llvm.{prefix}{operation}.with.overflow.i{bits}");
        let pair = format!("{{ {it}, i1 }}");
        let params = [it.as_str(), it.as_str()];
        let overflow = e.need_intrinsic(&intrinsic, &pair, &params);
        let trap = e.need_intrinsic("llvm.trap", "void", &[]);
        let (signature, args) = if op == TrapHelperOp::Neg {
            (format!("{it} %a"), format!("{it} 0, {it} %a"))
        } else {
            (format!("{it} %a, {it} %b"), format!("{it} %a, {it} %b"))
        };
        let _ = writeln!(e.out, "define {it} @{name}({signature}) {{");
        let _ = writeln!(e.out, "entry:");
        let _ = writeln!(e.out, "  %pair = call {pair} @{overflow}({args})");
        let _ = writeln!(e.out, "  %value = extractvalue {pair} %pair, 0");
        let _ = writeln!(e.out, "  %overflow = extractvalue {pair} %pair, 1");
        let _ = writeln!(e.out, "  br i1 %overflow, label %trap, label %ok");
        let _ = writeln!(e.out, "trap:");
        let _ = writeln!(e.out, "  call void @{trap}()");
        let _ = writeln!(e.out, "  unreachable");
        let _ = writeln!(e.out, "ok:");
        let _ = writeln!(e.out, "  ret {it} %value");
        let _ = writeln!(e.out, "}}\n");
    }
}

/// Emit a whole program.
pub fn emit_module(program: &LirProgram, opts: &EmitOptions) -> Result<String, Diagnostic> {
    let internal_returns = program
        .functions
        .iter()
        .flat_map(|f| {
            [
                (f.name.clone(), f.rets.clone()),
                (format!("#{}", f.core_hash.hex), f.rets.clone()),
                (format!("#{}", f.hash.hex), f.rets.clone()),
            ]
        })
        .collect();
    let mut e = Emitter {
        out: String::new(),
        error: None,
        declared: Vec::new(),
        trap_helpers: std::collections::BTreeMap::new(),
        types: std::collections::BTreeMap::new(),
        next_value: Some(0),
        next_temp: 0,
        export_symbols: program
            .exports
            .entries
            .iter()
            .map(|entry| (entry.name.clone(), entry.symbol.clone()))
            .collect(),
        export_hashes: program
            .exports
            .entries
            .iter()
            .flat_map(|entry| {
                program
                    .functions
                    .iter()
                    .filter(move |f| f.name == entry.name)
                    .flat_map(move |f| [f.core_hash.hex.clone(), f.hash.hex.clone()])
                    .map(move |hash| (hash, entry.name.clone()))
            })
            .collect(),
        export_structs: program.exports.structs.clone(),
        binds: program.binds.clone(),
        symbols: std::collections::BTreeMap::new(),
        internal_returns,
        strings: std::collections::BTreeMap::new(),
        spills: String::new(),
        spill_mark: None,
        escaping: std::collections::BTreeSet::new(),
    };
    let _ = writeln!(e.out, "; generated by lat: LIR -> LLVM IR");
    let _ = writeln!(e.out, "; lir_hash: {}", program.hash().hex);
    if let Some(t) = &opts.triple {
        let _ = writeln!(e.out, "target triple = \"{t}\"");
    }
    if opts.strict_fp {
        let _ = writeln!(e.out, "; fp-mode strict: no fast-math, fp-contract=off");
    }
    for c in program.exports.structs.values() {
        let _ = writeln!(
            e.out,
            "{} = type {}",
            llvm_struct_name(&c.name),
            llvm_struct_body(c)
        );
    }
    if !program.exports.structs.is_empty() {
        let _ = writeln!(e.out);
    }
    let _ = writeln!(e.out);
    for f in &program.functions {
        emit_fn(&mut e, f, opts);
        if let Some(error) = e.error.take() {
            return Err(error);
        }
        let _ = writeln!(e.out);
    }
    let entry_has_result = program
        .functions
        .iter()
        .find(|function| function.name == "main")
        .or_else(|| {
            program.exports.entries.first().and_then(|export| {
                program.functions.iter().find(|function| {
                    function.name == export.name || mangle(&function.name) == export.symbol
                })
            })
        })
        .or_else(|| program.functions.first())
        .is_some_and(|function| opts.native_results.contains_key(&function.name));
    let result_tags = if opts.emit_main && entry_has_result {
        Some(e.symbol_pointer("Ok"))
    } else {
        None
    };
    let symbols = e
        .symbols
        .iter()
        .map(|(name, id)| (name.clone(), *id))
        .collect::<Vec<_>>();
    let has_symbols = !symbols.is_empty();
    for (symbol, id) in symbols {
        let len = symbol.len().max(1);
        let literal = if symbol.is_empty() {
            "\\00".to_string()
        } else {
            llvm_symbol_literal(&symbol)
        };
        let _ = writeln!(
            e.out,
            "@lat_symbol_{id} = private unnamed_addr constant [{len} x i8] c\"{literal}\", align 1"
        );
    }
    if has_symbols {
        let _ = writeln!(e.out);
    }
    // Literal objects: a 64-byte header (`len`, magic, padding) followed by the
    // payload and a NUL terminator, exactly the shape `lat_alloc` produces. The
    // pointer the program sees is the payload, so `lat_alloc_len` reads the same
    // header for a literal as for an allocation.
    let literals = e
        .strings
        .iter()
        .map(|(bytes, id)| (bytes.clone(), *id))
        .collect::<Vec<_>>();
    for (bytes, id) in &literals {
        let len = bytes.len();
        let mut payload = llvm_byte_literal(bytes);
        payload.push_str("\\00");
        let _ = writeln!(
            e.out,
            "@lat_str_{id} = private unnamed_addr constant <{{ i64, i64, [48 x i8], [{} x i8] }}> <{{ i64 {len}, i64 {LIT_STATIC_MAGIC}, [48 x i8] zeroinitializer, [{} x i8] c\"{payload}\" }}>, align 64",
            len + 1,
            len + 1
        );
    }
    if !literals.is_empty() {
        let _ = writeln!(e.out);
    }
    emit_trap_helpers(&mut e);
    // Declarations are module-level even when first encountered in a function.
    for (_, declaration) in &e.declared {
        let _ = writeln!(e.out, "{declaration}");
    }
    if !opts.strict_fp && !program.functions.is_empty() {
        let _ = writeln!(
            e.out,
            "attributes #0 = {{ \"fp-contract\"=\"fast\" \"reassoc\"=\"nsz\" }}"
        );
    }
    if opts.emit_main {
        if let Some(shim) = main_shim(program, "main", &opts.native_results, &result_tags)? {
            let _ = write!(e.out, "{shim}");
        }
    }
    Ok(e.out)
}

/// The values of `f` whose storage must outlive `f`'s frame.
///
/// A `Construct` block is stack storage in the constructing frame. The
/// moment a pointer to it is stored into another aggregate or enum, passed
/// to a callee, captured by a closure, or written into memory, the holder
/// can outlive the frame — and the pointer dangles: `-O2` folded an
/// `Option[P]` payload load to poison while `-O0` happened to keep the
/// dead frame's bytes intact, so the VM and the native leg disagreed on a
/// program the checker accepts (found via `std::time`'s `Option[Duration]`
/// returns). Such a value is direct escape; escape then propagates
/// backwards through the pass-through definitions (`Copy`,
/// `Update`/`FieldStore` of a base) to a fixpoint.
///
/// The rule covers storage this function constructs. A value that arrives
/// as a parameter or a call result and is stored onward keeps the previous
/// discipline (the caller's ret-slot alloca) — narrowing that is a
/// whole-program provenance question this per-function scan does not ask.
///
/// Exported functions are exempt (`emit_fn`): their results cross to C by
/// field-wise copy into caller-owned structs, never as a pointer to local
/// storage — and a static archive does not link the hosted runtime, so a
/// `lat_alloc` reference there is an undefined symbol at the C caller's
/// link, where the alloca version linked and read correctly.
fn escaping_values(f: &LirFn) -> std::collections::BTreeSet<u32> {
    let mut escaping: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    for r in &f.regions {
        for ins in &r.instrs {
            match ins {
                LirInstr::Construct { args, .. } => escaping.extend(args.iter().copied()),
                LirInstr::MakeClosure { captures, .. } => {
                    escaping.extend(captures.iter().map(|(v, _)| *v))
                }
                LirInstr::Call { args, .. } | LirInstr::CallIndirect { args, .. } => {
                    escaping.extend(args.iter().map(|(v, _)| *v))
                }
                LirInstr::Store { value, .. }
                | LirInstr::FieldStore { value, .. }
                | LirInstr::Update { value, .. } => {
                    escaping.insert(*value);
                }
                LirInstr::Runtime { args, .. } | LirInstr::Reduce { args, .. } => {
                    escaping.extend(args.iter().copied())
                }
                _ => {}
            }
        }
    }
    loop {
        let mut grown = false;
        for r in &f.regions {
            for (ins, dst) in r.instrs.iter().zip(r.results.iter()) {
                let Some(dst) = dst else { continue };
                if !escaping.contains(dst) {
                    continue;
                }
                let srcs: &[u32] = match ins {
                    LirInstr::Copy(src) => std::slice::from_ref(src),
                    LirInstr::FieldStore { base, .. } => std::slice::from_ref(base),
                    LirInstr::Update { ptr, .. } => std::slice::from_ref(ptr),
                    _ => &[],
                };
                for s in srcs {
                    grown |= escaping.insert(*s);
                }
            }
        }
        if !grown {
            break;
        }
    }
    escaping
}

fn emit_fn(e: &mut Emitter, f: &LirFn, opts: &EmitOptions) {
    let name = e.symbol(&f.name);
    e.types.clear();
    e.spills.clear();
    e.spill_mark = None;
    e.escaping = if e.export_symbols.contains_key(&f.name) {
        std::collections::BTreeSet::new()
    } else {
        escaping_values(f)
    };
    // Every SSA operand is defined by a function parameter, region parameter,
    // or instruction result. Allocate reduction temporaries above all of them;
    // this avoids colliding with a sparse but valid LIR value numbering.
    let mut max_defined = f.params.iter().map(|(v, _)| *v).max();
    for r in &f.regions {
        for (v, _) in &r.params {
            max_defined = max_defined.max(Some(*v));
        }
        for v in r.results.iter().flatten() {
            max_defined = max_defined.max(Some(*v));
        }
    }
    e.next_value = max_defined.and_then(|v| v.checked_add(1));
    e.next_temp = 0;
    for (v, t) in &f.params {
        e.types.insert(*v, t.clone());
    }
    let export_struct = if e.export_symbols.contains_key(&f.name) {
        match f.rets.as_slice() {
            [LirTy::Struct { name, .. }] => {
                let Some(c) = e.export_structs.get(name) else {
                    e.fail(format!(
                        "export `{}` has no C layout for aggregate `{name}`",
                        f.name
                    ));
                    return;
                };
                Some(c.clone())
            }
            _ => None,
        }
    } else {
        None
    };
    let export_params = e.export_symbols.contains_key(&f.name);
    let internal_aggregate = !export_params && matches!(f.rets.as_slice(), [LirTy::Struct { .. }]);
    let result_slots = if f.rets.len() > 1 || internal_aggregate {
        let Some(layout) = multi_return_layout(&f.rets) else {
            e.fail(format!(
                "aggregate return `{}` has no computable layout",
                f.name
            ));
            return;
        };
        Some(layout)
    } else {
        None
    };
    let ret = match f.rets.len() {
        0 => "void".to_string(),
        1 if export_struct.is_some() => {
            let LirTy::Struct { name, .. } = &f.rets[0] else {
                unreachable!()
            };
            llvm_struct_name(name)
        }
        1 if internal_aggregate => "void".to_string(),
        1 => ir_ty(&f.rets[0]),
        _ => "void".to_string(),
    };
    let mut params = Vec::new();
    if result_slots.is_some() && !export_params {
        // Internal aggregate/multi-return ABI: the caller owns the storage.
        // Returning a pointer to a callee-local alloca would dangle.
        params.push("ptr %lat.ret".to_string());
    }
    for (v, t) in &f.params {
        if export_params {
            if let LirTy::Struct { name, .. } = t {
                params.push(format!("{} %lat.arg{v}", llvm_struct_name(name)));
                continue;
            }
        }
        params.push(format!("{} %v{v}", ir_ty(t)));
    }
    if result_slots.is_some() && export_params {
        // C exports keep source parameters in their declared order and append
        // the caller-owned result pointer as the final argument.
        params.push("ptr %lat.ret".to_string());
    }
    let _ = writeln!(e.out, "; {} (lir {})", f.name, f.hash.hex);
    let _ = writeln!(
        e.out,
        "define {} @{}({}){} {{",
        ret,
        name,
        params.join(", "),
        if opts.strict_fp { "" } else { " #0" }
    );

    let mut c_param_prologue = false;
    if export_params {
        for (v, t) in &f.params {
            let LirTy::Struct { name, .. } = t else {
                continue;
            };
            let Some(c) = e.export_structs.get(name).cloned() else {
                e.fail(format!(
                    "export `{}` has no C layout for aggregate parameter `{name}`",
                    f.name
                ));
                return;
            };
            let ty = llvm_struct_name(name);
            c_param_prologue = true;
            let _ = writeln!(
                e.out,
                "  %v{v} = alloca i8, i64 {}, align 64 ; C aggregate parameter",
                c.size
            );
            let _ = writeln!(
                e.out,
                "  store {ty} %lat.arg{v}, ptr %v{v}, align {}",
                c.align
            );
        }
    }
    if c_param_prologue {
        let _ = writeln!(e.out, "  br label %R{}", f.entry);
    }

    // Which values each region receives, per parameter index, and from where.
    // `%vN = phi i64 [ 0, %RN ]` — a phi that names its own block as predecessor
    // and a literal that is not an incoming value — was emitted before this: it
    // verified as text and produced wrong code. §5 block parameters are the
    // arguments of the incoming edges, so that is what the phi has to say.
    let mut incoming: std::collections::BTreeMap<u32, Vec<Vec<(u32, u32)>>> =
        std::collections::BTreeMap::new();
    for p in &f.regions {
        for (target, args) in edges(&p.term) {
            let slot = incoming.entry(target).or_default();
            for (k, arg) in args.iter().enumerate() {
                while slot.len() <= k {
                    slot.push(Vec::new());
                }
                slot[k].push((*arg, p.id));
            }
        }
    }

    let mut regions = f.regions.clone();
    regions.sort_by_key(|r| r.id);
    for r in &regions {
        let _ = writeln!(e.out, "R{}:", r.id);
        let empty: Vec<Vec<(u32, u32)>> = Vec::new();
        let ins_for = incoming.get(&r.id).unwrap_or(&empty);
        for (k, (v, t)) in r.params.iter().enumerate() {
            e.types.insert(*v, t.clone());
            let it = ir_ty(t);
            match ins_for.get(k) {
                Some(list) if !list.is_empty() => {
                    // One entry per predecessor *block*: an `if` whose arms both
                    // jump to the same join reaches it twice with the same label,
                    // and LLVM rejects a repeated predecessor.
                    let mut seen: Vec<u32> = Vec::new();
                    let mut parts: Vec<String> = Vec::new();
                    for (arg, pred) in list {
                        if seen.contains(pred) {
                            continue;
                        }
                        seen.push(*pred);
                        parts.push(format!("[ %v{arg}, %R{pred} ]"));
                    }
                    let _ = writeln!(e.out, "  %v{v} = phi {} {}", it, parts.join(", "));
                }
                // A parameter no edge supplies belongs to a region nothing
                // reaches: `else if` chains leave those behind. A `phi` needs a
                // predecessor, so the value is defined as a zero instead — it is
                // never observed, and the block still verifies.
                _ => {
                    let _ = writeln!(e.out, "  %v{v} = add {} 0, 0", it);
                }
            }
        }
        if r.id == f.entry {
            // The entry block's `phi`s are done; the function's stack slots go
            // here, before any instruction that addresses one of them.
            e.spill_mark = Some(e.out.len());
        }
        for (i, ins) in r.instrs.iter().enumerate() {
            let dst = r.result_of(i);
            emit_instr(e, ins, dst);
        }
        emit_term(
            e,
            &r.term,
            r.id,
            &f.rets,
            result_slots.as_ref().map(|(_, slots)| slots.as_slice()),
            export_struct.as_ref(),
        );
    }
    let spills = std::mem::take(&mut e.spills);
    if !spills.is_empty() {
        match e.spill_mark {
            Some(mark) => e.out.insert_str(mark, &spills),
            None => e.fail(format!(
                "`{}` needs a stack slot but has no entry block",
                f.name
            )),
        }
    }
    let _ = writeln!(e.out, "}}");
}

/// Emit a call into the hosted owned-vector runtime (§12.2 `Vec[T]`).
///
/// The object is the same shape as a `String` plus the element size, so the
/// element block can be reallocated while the vector keeps its address. The
/// runtime copies `elem_size` bytes per element: a scalar is spilled to a stack
/// slot first (a `Call` operand of integer type is a value, not an address),
/// while an aggregate operand is already the pointer to its memory.
/// The address the vector runtime copies an element from (or to).
///
/// An aggregate's LIR value *is* its address, so it is already the source. A
/// pointer or a scalar is a *value* (the handle of a `String`, a nested `Vec`, or
/// a number), so it is spilled to a slot first — reading the bytes at the handle
/// would store the object's first field instead of the handle.
fn element_address(e: &mut Emitter, value: u32, ty: &LirTy, size: u32) -> Option<String> {
    match ty {
        LirTy::Struct { .. } => Some(format!("ptr %v{value}")),
        LirTy::Ptr { .. } | LirTy::Int { .. } | LirTy::Bool | LirTy::Float { .. } => {
            let slot = e.fresh_value()?;
            e.spill(format!(
                "%v{slot} = alloca i8, i64 {size}, align 8 ; element address"
            ));
            let _ = writeln!(
                e.out,
                "  store {} %v{value}, ptr %v{slot}, align {size}",
                ir_ty(ty)
            );
            Some(format!("ptr %v{slot}"))
        }
        other => {
            e.fail(format!("cannot store a `{other:?}` element in a vector"));
            None
        }
    }
}

fn emit_vector_runtime(
    e: &mut Emitter,
    operation: &str,
    args: &[(u32, LirTy)],
    rets: &[LirTy],
    dst: Option<u32>,
) {
    let arg = |index: usize| -> Option<(u32, LirTy)> { args.get(index).cloned() };
    let (symbol, ret, arguments): (String, &str, Vec<String>) = match operation {
        "new" => (e.need_intrinsic("lat_vec_new", "ptr", &[]), "ptr", vec![]),
        "push" => match (arg(0), arg(1)) {
            (Some((vector, _)), Some((element, ty))) => {
                let size = ty.size().unwrap_or(8).max(1);
                let Some(pointer) = element_address(e, element, &ty, size) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_vec_push", "void", &["ptr", "ptr", "i64"]),
                    "void",
                    vec![format!("ptr %v{vector}"), pointer, format!("i64 {size}")],
                )
            }
            _ => {
                e.fail("`Vec::push` needs the vector and one element");
                return;
            }
        },
        // `insert(i, v)` — the front half of `VecDeque` (§12.2, D-01.3): the same
        // bytes `push` writes, with the tail moved up by one element first. The
        // runtime copies the element out of the way before it moves anything, so
        // the element may come from the same block.
        "insert" => match (arg(0), arg(1), arg(2)) {
            (Some((vector, _)), Some((index, _)), Some((element, ty))) => {
                let size = ty.size().unwrap_or(8).max(1);
                let Some(pointer) = element_address(e, element, &ty, size) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_vec_insert", "void", &["ptr", "i64", "ptr", "i64"]),
                    "void",
                    vec![
                        format!("ptr %v{vector}"),
                        format!("i64 %v{index}"),
                        pointer,
                        format!("i64 {size}"),
                    ],
                )
            }
            _ => {
                e.fail("`Vec::insert` needs the vector, an index and one element");
                return;
            }
        },
        // `set(i, v)` — the element write (`xs[i] = e`, DEVIATIONS D-98). The
        // runtime checks the bound and copies the element in, so the value may be
        // a stack slot or a field; nothing here has to know the element's shape
        // beyond its width.
        "set" => match (arg(0), arg(1), arg(2)) {
            (Some((vector, _)), Some((index, _)), Some((element, ty))) => {
                let size = ty.size().unwrap_or(8).max(1);
                let Some(pointer) = element_address(e, element, &ty, size) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_vec_set", "void", &["ptr", "i64", "ptr", "i64"]),
                    "void",
                    vec![
                        format!("ptr %v{vector}"),
                        format!("i64 %v{index}"),
                        pointer,
                        format!("i64 {size}"),
                    ],
                )
            }
            _ => {
                e.fail("`Vec::set` needs the vector, an index and one element");
                return;
            }
        },
        // `__lat_vec_data(v)`: the element block field (+16) as a pointer —
        // the base a slice view is then taken over (D-123). The `at` arm
        // below opens with the same field load and adds the index offset;
        // here the loaded pointer is the whole answer.
        "data" => match arg(0) {
            Some((vector, _)) => {
                let declared = rets.first().cloned().unwrap_or_else(|| LirTy::Ptr {
                    to: Box::new(LirTy::u64()),
                    mutable: false,
                });
                let Some(out) = dst.or_else(|| e.fresh_value()) else {
                    e.fail("no fresh SSA id for a vector data block");
                    return;
                };
                let Some(field) = e.fresh_value() else {
                    e.fail("no fresh SSA id for the element block field");
                    return;
                };
                let Some(base) = e.fresh_value() else {
                    e.fail("no fresh SSA id for the element block");
                    return;
                };
                let _ = writeln!(
                    e.out,
                    "  %v{field} = getelementptr inbounds i8, ptr %v{vector}, i64 16"
                );
                let _ = writeln!(e.out, "  %v{base} = load i64, ptr %v{field}, align 8");
                let _ = writeln!(e.out, "  %v{out} = inttoptr i64 %v{base} to ptr");
                e.types.insert(out, declared);
                return;
            }
            _ => {
                e.fail("`__lat_vec_data` needs a vector");
                return;
            }
        },
        // Element access is emitted inline: the object carries the element
        // block, so element `i` lives at `data + i * elem_size`. A scalar is
        // loaded at its own width; an aggregate's LIR value *is* its address, so
        // the address is the result. No runtime function is involved and the
        // SSA type is exactly what the element type erased to.
        "at" | "at_last" => match arg(0) {
            Some((vector, _)) => {
                let declared = rets.first().cloned().unwrap_or_else(LirTy::u64);
                // What is *stored* per element, which is not always what the call
                // answers. `Vec::get`/`pop` hand out the element, so the declared
                // type is the element and its size is the stride. `Box::get` hands
                // out a borrow of it, so the declared type is `&T`, the pointee is
                // the element, and the answer is the element's address — which is
                // what a `&T` *is* in LIR. Reading the declared `Ptr` as the element
                // (stride 8, `load ptr`) read the first eight bytes of a `Pair` as
                // an address and segfaulted native while the VM answered 5
                // (DEVIATIONS D-01.3).
                let (element, borrowed) = match &declared {
                    LirTy::Ptr { to, .. } => match **to {
                        LirTy::Struct { .. } | LirTy::Arr { .. } => ((**to).clone(), true),
                        _ => (declared.clone(), false),
                    },
                    _ => (declared.clone(), false),
                };
                let size = element.size().unwrap_or(8).max(1);
                let Some(out) = dst.or_else(|| e.fresh_value()) else {
                    e.fail("no fresh SSA id for a vector element");
                    return;
                };
                let Some(field) = e.fresh_value() else {
                    e.fail("no fresh SSA id for the element block field");
                    return;
                };
                let Some(base) = e.fresh_value() else {
                    e.fail("no fresh SSA id for the element block");
                    return;
                };
                let Some(offset) = e.fresh_value() else {
                    e.fail("no fresh SSA id for the element offset");
                    return;
                };
                let index = if operation == "at_last" {
                    let Some(last) = e.fresh_value() else {
                        e.fail("no fresh SSA id for the last index");
                        return;
                    };
                    let _ = writeln!(e.out, "  %v{last} = load i64, ptr %v{vector}, align 8");
                    let Some(decremented) = e.fresh_value() else {
                        e.fail("no fresh SSA id for the decremented index");
                        return;
                    };
                    let _ = writeln!(e.out, "  %v{decremented} = sub i64 %v{last}, 1");
                    decremented
                } else {
                    match arg(1) {
                        Some((index, _)) => index,
                        None => {
                            e.fail("`Vec::get` needs an index");
                            return;
                        }
                    }
                };
                let _ = writeln!(
                    e.out,
                    "  %v{field} = getelementptr inbounds i8, ptr %v{vector}, i64 16"
                );
                let _ = writeln!(e.out, "  %v{base} = load i64, ptr %v{field}, align 8");
                let _ = writeln!(e.out, "  %v{offset} = mul i64 %v{index}, {size}");
                let Some(pointer) = e.fresh_value() else {
                    e.fail("no fresh SSA id for the element block pointer");
                    return;
                };
                let _ = writeln!(e.out, "  %v{pointer} = inttoptr i64 %v{base} to ptr");
                match &element {
                    // An aggregate's LIR value *is* its address, borrowed or not, so
                    // the element's address is the whole answer.
                    LirTy::Struct { .. } | LirTy::Arr { .. } => {
                        let _ = writeln!(
                            e.out,
                            "  %v{out} = getelementptr inbounds i8, ptr %v{pointer}, i64 %v{offset}"
                        );
                    }
                    // A borrow of a scalar would have to answer the value while its
                    // declared type says pointer: that is a shape this backend has
                    // no representation for, so it is refused rather than guessed.
                    _ if borrowed => {
                        e.fail(format!(
                            "a borrow of a scalar vector element (`{element:?}`) has no value \
                             in the native backend: read the element (`get`) instead of \
                             borrowing it"
                        ));
                        return;
                    }
                    scalar => {
                        let Some(address) = e.fresh_value() else {
                            e.fail("no fresh SSA id for the element address");
                            return;
                        };
                        let _ = writeln!(
                            e.out,
                            "  %v{address} = getelementptr inbounds i8, ptr %v{pointer}, i64 %v{offset}"
                        );
                        let _ = writeln!(
                            e.out,
                            "  %v{out} = load {}, ptr %v{address}, align {size}",
                            ir_ty(scalar)
                        );
                    }
                }
                e.types.insert(out, element);
                return;
            }
            _ => {
                e.fail("element access needs a vector (and an index for `get`)");
                return;
            }
        },
        // `remove(i)` copies the element into a stack slot and then shifts the
        // tail down, so the value cannot alias the bytes being moved. The slot is
        // the result for an aggregate (an aggregate LIR value *is* its address)
        // and is loaded at its own width for a scalar, like `push` does in the
        // other direction.
        "remove" => match (arg(0), arg(1)) {
            (Some((vector, _)), Some((index, _))) => {
                let element = rets.first().cloned().unwrap_or_else(LirTy::u64);
                let size = element.size().unwrap_or(8).max(1);
                let Some(out) = dst.or_else(|| e.fresh_value()) else {
                    e.fail("no fresh SSA id for a removed vector element");
                    return;
                };
                let Some(slot) = e.fresh_value() else {
                    e.fail("no fresh SSA id for the removed element slot");
                    return;
                };
                e.spill(format!(
                    "%v{slot} = alloca i8, i64 {size}, align 8 ; removed element"
                ));
                let symbol = e.need_intrinsic("lat_vec_remove", "void", &["ptr", "i64", "ptr"]);
                let _ = writeln!(
                    e.out,
                    "  call void @{symbol}(ptr %v{vector}, i64 %v{index}, ptr %v{slot})"
                );
                match &element {
                    LirTy::Struct { .. } => {
                        let _ = writeln!(
                            e.out,
                            "  %v{out} = getelementptr inbounds i8, ptr %v{slot}, i64 0"
                        );
                    }
                    scalar => {
                        let _ = writeln!(
                            e.out,
                            "  %v{out} = load {}, ptr %v{slot}, align {size}",
                            ir_ty(scalar)
                        );
                    }
                }
                e.types.insert(out, element);
                return;
            }
            _ => {
                e.fail("`Vec::remove` needs the vector and an index");
                return;
            }
        },
        // The element width of a packed vector (`u64` lanes today), written once,
        // right after `new`. Native already carries the width on every element
        // call (`lat_vec_push(v, &e, elem_size)`), so this is a checked no-op
        // there: it records the width the way the first `push` would, and aborts
        // if a later call disagrees — the same fail-stop the C runtime keeps.
        "lane" => match (arg(0), arg(1)) {
            (Some((vector, _)), Some((width, _))) => (
                e.need_intrinsic("lat_vec_lane", "void", &["ptr", "i64"]),
                "void",
                vec![format!("ptr %v{vector}"), format!("i64 %v{width}")],
            ),
            _ => {
                e.fail("`Vec::lane` needs the vector and the element width");
                return;
            }
        },
        // What the elements own, from the static element type (`0` `Copy`, `1`
        // owned `String`, `2` owned `Vec`): written once, right after `new`.
        "kind" => match (arg(0), arg(1)) {
            (Some((vector, _)), Some((kind, _))) => (
                e.need_intrinsic("lat_vec_kind", "void", &["ptr", "i64"]),
                "void",
                vec![format!("ptr %v{vector}"), format!("i64 %v{kind}")],
            ),
            _ => {
                e.fail("`Vec::kind` needs the vector and the element kind");
                return;
            }
        },
        "clone" => match arg(0) {
            Some((vector, _)) => (
                e.need_intrinsic("lat_vec_clone", "ptr", &["ptr"]),
                "ptr",
                vec![format!("ptr %v{vector}")],
            ),
            None => {
                e.fail("`Vec::clone` needs a receiver");
                return;
            }
        },
        "len" => match arg(0) {
            Some((vector, _)) => (
                e.need_intrinsic("lat_vec_len", "i64", &["ptr"]),
                "i64",
                vec![format!("ptr %v{vector}")],
            ),
            None => {
                e.fail("`Vec::len` needs a receiver");
                return;
            }
        },
        "shrink" => match arg(0) {
            Some((vector, _)) => (
                e.need_intrinsic("lat_vec_shrink", "void", &["ptr"]),
                "void",
                vec![format!("ptr %v{vector}")],
            ),
            None => {
                e.fail("`Vec::pop` needs a receiver");
                return;
            }
        },
        "clear" => match arg(0) {
            Some((vector, _)) => (
                e.need_intrinsic("lat_vec_clear", "void", &["ptr"]),
                "void",
                vec![format!("ptr %v{vector}")],
            ),
            None => {
                e.fail("`Vec::clear` needs a receiver");
                return;
            }
        },
        "free" => match arg(0) {
            Some((vector, _)) => (
                e.need_intrinsic("lat_vec_free", "void", &["ptr"]),
                "void",
                vec![format!("ptr %v{vector}")],
            ),
            None => {
                e.fail("`Vec::free` needs a receiver");
                return;
            }
        },
        other => {
            e.fail(format!("unknown vector runtime operation `{other}`"));
            return;
        }
    };
    let call = format!("@{symbol}({})", arguments.join(", "));
    match (dst, ret) {
        (Some(dst), "void") => {
            let _ = writeln!(e.out, "  call void {call}");
            let _ = writeln!(e.out, "  %v{dst} = add i64 0, 0 ; unit");
            e.types.insert(dst, LirTy::u64());
        }
        (Some(dst), "i64") => {
            let _ = writeln!(e.out, "  %v{dst} = call i64 {call}");
            e.types.insert(dst, LirTy::u64());
        }
        (Some(dst), _) => {
            let _ = writeln!(e.out, "  %v{dst} = call ptr {call}");
            e.types.insert(
                dst,
                LirTy::Ptr {
                    to: Box::new(LirTy::u64()),
                    mutable: true,
                },
            );
        }
        (None, "void") => {
            let _ = writeln!(e.out, "  call void {call}");
        }
        (None, _) => {
            let _ = writeln!(e.out, "  %lat_vec.tmp = call {ret} {call}");
        }
    }
}

/// Emit a call into the hosted owned-string runtime (§12.2 `String`).
///
/// The layout is the C runtime's: a 64-byte object holding `{len, cap, data}`
/// with the bytes in a separate allocation. `lat_str_push` mutates that object
/// in place, so the operand the caller holds keeps pointing at the same string.
fn emit_string_runtime(e: &mut Emitter, operation: &str, args: &[(u32, LirTy)], dst: Option<u32>) {
    let arg = |index: usize| -> Option<String> {
        args.get(index).map(|(value, _)| format!("ptr %v{value}"))
    };
    // A scalar operand keeps its own width: the runtime signature says which,
    // and truncating or widening here would change the numbers being printed.
    let num = |index: usize| -> Option<String> {
        args.get(index).map(|(value, ty)| match ty {
            LirTy::Int { bits, .. } => format!("i{bits} %v{value}"),
            LirTy::Bool => format!("i1 %v{value}"),
            _ => format!("i64 %v{value}"),
        })
    };
    // A float operand keeps its IR width too (`float` for `f32`, `double` for
    // the wider ones): the runtime's declaration says which, and the number
    // being printed decides the digits.
    let float = |index: usize| -> Option<String> {
        args.get(index).map(|(value, ty)| match ty {
            LirTy::Float { bits: 32 } => format!("float %v{value}"),
            _ => format!("double %v{value}"),
        })
    };
    let (symbol, ret, arguments): (String, &str, Vec<String>) = match operation {
        "new" => (e.need_intrinsic("lat_str_new", "ptr", &[]), "ptr", vec![]),
        "clone" => match arg(0) {
            Some(src) => (
                e.need_intrinsic("lat_str_clone", "ptr", &["ptr"]),
                "ptr",
                vec![src],
            ),
            None => {
                e.fail("`String::clone` needs a receiver");
                return;
            }
        },
        "from_u32" => match num(0) {
            Some(a) => (
                e.need_intrinsic("lat_char_from_u32", "i32", &["i32"]),
                "i32",
                vec![a],
            ),
            None => {
                e.fail("`char::from_u32` needs a code point");
                return;
            }
        },
        "push_buf" => match (arg(0), arg(1), num(2), num(3)) {
            (Some(acc), Some(base), Some(shift), Some(len)) => (
                e.need_intrinsic("lat_str_push_buf", "ptr", &["ptr", "ptr", "i64", "i64"]),
                "ptr",
                vec![acc, base, shift, len],
            ),
            _ => {
                e.fail("`Display` of a buffer needs the accumulator, the buffer and its extent");
                return;
            }
        },
        "buf_from_str" => match (arg(0), num(1), num(2), args.get(3)) {
            (Some(base), Some(shift), Some(cap), Some((value, ty))) => {
                let Some((p, n)) = text_parts(e, *value, ty) else {
                    return;
                };
                (
                    e.need_intrinsic(
                        "lat_buf_from_str",
                        "i64",
                        &["ptr", "i64", "i64", "ptr", "i64"],
                    ),
                    "i64",
                    vec![base, shift, cap, p, n],
                )
            }
            _ => {
                e.fail("`from_str` needs a destination, a shift, a capacity and a source");
                return;
            }
        },
        "from_str" => match args.first() {
            Some((value, ty)) => {
                let Some((p, n)) = text_parts(e, *value, ty) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_str_from_str", "ptr", &["ptr", "i64"]),
                    "ptr",
                    vec![p, n],
                )
            }
            None => {
                e.fail("`String::from_str` needs a `&str` operand");
                return;
            }
        },
        "from_utf8" => match args.first() {
            Some((value, ty)) => {
                let Some((p, n)) = text_parts(e, *value, ty) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_str_from_utf8", "i64", &["ptr", "i64"]),
                    "i64",
                    vec![p, n],
                )
            }
            None => {
                e.fail("`str::from_utf8` needs a `&[u8]` operand");
                return;
            }
        },
        "len" => match arg(0) {
            Some(a) => (
                e.need_intrinsic("lat_str_len", "i64", &["ptr"]),
                "i64",
                vec![a],
            ),
            None => {
                e.fail("`String::len` needs a receiver");
                return;
            }
        },
        "as_str" => match arg(0) {
            Some(a) => (
                e.need_intrinsic("lat_str_as_str", "{ ptr, i64 }", &["ptr"]),
                "{ ptr, i64 }",
                vec![a],
            ),
            None => {
                e.fail("`String::as_str` needs a receiver");
                return;
            }
        },
        "push" => match (arg(0), args.get(1)) {
            (Some(a), Some((value, ty))) => {
                let Some((p, n)) = text_parts(e, *value, ty) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_str_push", "void", &["ptr", "ptr", "i64"]),
                    "void",
                    vec![a, p, n],
                )
            }
            _ => {
                e.fail("`String::push_str` needs the string and a `&str`");
                return;
            }
        },
        // §12.2 formatting: the hole's rendered text is produced by the runtime
        // and appended, so `format!` needs no `Formatter` object. The third
        // operand is the debug flag (`{}` vs `{:?}` for `bool`/`char`/integers).
        "push_u64" | "push_i64" => {
            let w = if operation == "push_u64" { "u" } else { "i" };
            match (arg(0), num(1), num(2)) {
                (Some(s), Some(v), Some(flag)) => (
                    e.need_intrinsic(
                        &format!("lat_str_push_{w}64"),
                        "void",
                        &["ptr", "i64", "i64"],
                    ),
                    "void",
                    vec![s, v, flag],
                ),
                _ => {
                    e.fail(format!(
                        "`{operation}` needs the string, a value and a flag"
                    ));
                    return;
                }
            }
        }
        "push_bool" => match (arg(0), num(1), num(2)) {
            (Some(s), Some(v), Some(flag)) => (
                // `bool` erases to `i1`, and the runtime's own declaration says
                // so: a C `_Bool` parameter is the same machine-level contract.
                e.need_intrinsic("lat_str_push_bool", "void", &["ptr", "i1", "i64"]),
                "void",
                vec![s, v, flag],
            ),
            _ => {
                e.fail("`push_bool` needs the string, a value and a flag");
                return;
            }
        },
        "push_char" => match (arg(0), num(1), num(2)) {
            (Some(s), Some(v), Some(flag)) => (
                e.need_intrinsic("lat_str_push_char", "void", &["ptr", "i32", "i64"]),
                "void",
                vec![s, v, flag],
            ),
            _ => {
                e.fail("`push_char` needs the string, a code point and a flag");
                return;
            }
        },
        // §12.2 float rendering: the digits of the shortest round-tripping
        // decimal are found by the runtime, which follows the same precision
        // ladder the VM follows (`strbuf.rs`), so both executors agree.
        "push_f64" | "push_f32" => {
            let (symbol, ty) = if operation == "push_f32" {
                ("lat_str_push_f32", "float")
            } else {
                ("lat_str_push_f64", "double")
            };
            match (arg(0), float(1), num(2)) {
                (Some(s), Some(v), Some(flag)) => (
                    e.need_intrinsic(symbol, "void", &["ptr", ty, "i64"]),
                    "void",
                    vec![s, v, flag],
                ),
                _ => {
                    e.fail(format!(
                        "`{operation}` needs the string, a float and a flag"
                    ));
                    return;
                }
            }
        }
        "push_debug" => match args.get(1) {
            Some((value, ty)) => {
                let Some((p, n)) = text_parts(e, *value, ty) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_str_push_debug", "void", &["ptr", "ptr", "i64"]),
                    "void",
                    vec![arg(0).unwrap_or_default(), p, n],
                )
            }
            None => {
                e.fail("`push_debug` needs the string and a `&str`");
                return;
            }
        },
        "clear" => match arg(0) {
            Some(a) => (
                e.need_intrinsic("lat_str_clear", "void", &["ptr"]),
                "void",
                vec![a],
            ),
            None => {
                e.fail("`String::clear` needs a receiver");
                return;
            }
        },
        "free" => match arg(0) {
            Some(a) => (
                e.need_intrinsic("lat_str_free", "void", &["ptr"]),
                "void",
                vec![a],
            ),
            None => {
                e.fail("`String::free` needs a receiver");
                return;
            }
        },
        other => {
            e.fail(format!("unknown string runtime operation `{other}`"));
            return;
        }
    };
    let call = format!("@{symbol}({})", arguments.join(", "));
    match (dst, ret) {
        (Some(dst), "void") => {
            let _ = writeln!(e.out, "  call void {call}");
            // A unit value has no IR representation of its own; give the SSA
            // name a defined one so a later use cannot read garbage.
            let _ = writeln!(e.out, "  %v{dst} = add i64 0, 0 ; unit");
            e.types.insert(dst, LirTy::u64());
        }
        (Some(dst), "i64") => {
            let _ = writeln!(e.out, "  %v{dst} = call i64 {call}");
            e.types.insert(dst, LirTy::u64());
        }
        (Some(dst), "i32") => {
            let _ = writeln!(e.out, "  %v{dst} = call i32 {call}");
            e.types.insert(dst, LirTy::int(32, false));
        }
        (Some(dst), "{ ptr, i64 }") => {
            let _ = writeln!(e.out, "  %v{dst} = call {{ ptr, i64 }} {call}");
            e.types.insert(
                dst,
                LirTy::Slice {
                    elem: Box::new(LirTy::int(8, false)),
                    mutable: false,
                    text: true,
                },
            );
        }
        (Some(dst), _) => {
            let _ = writeln!(e.out, "  %v{dst} = call ptr {call}");
            e.types.insert(
                dst,
                LirTy::Ptr {
                    to: Box::new(LirTy::u64()),
                    mutable: true,
                },
            );
        }
        (None, "void") => {
            let _ = writeln!(e.out, "  call void {call}");
        }
        (None, _) => {
            let _ = writeln!(e.out, "  %lat_str.tmp = call {ret} {call}");
        }
    }
}

/// Emit the single write a `print!`/`println!` expansion ends in (§12.2).
///
/// The expansion builds the whole line in an `own String` and writes it once,
/// so this is one call: the runtime takes the finished object and the
/// descriptor (`1` stdout, `2` stderr). The capability is not an operand — it is
/// the compile-time `eff(stdio)` certificate with a reachable `&Cap[stdio]`
/// (E3005) plus the runtime grant (`--caps`, E8002).
fn emit_io_write(e: &mut Emitter, args: &[(u32, LirTy)], dst: Option<u32>) {
    let Some((string, _)) = args.first() else {
        e.fail("`print!` write has no string operand");
        return;
    };
    let descriptor = match args.get(1) {
        Some((value, ty)) => match ty {
            LirTy::Int { bits, .. } => format!("i{bits} %v{value}"),
            _ => format!("i64 %v{value}"),
        },
        None => "i64 2".to_string(),
    };
    let symbol = e.need_intrinsic("lat_io_write", "void", &["ptr", "i64"]);
    let _ = writeln!(e.out, "  call void @{symbol}(ptr %v{string}, {descriptor})");
    if let Some(dst) = dst {
        // A unit value has no IR representation of its own.
        let _ = writeln!(e.out, "  %v{dst} = add i64 0, 0 ; unit");
        e.types.insert(dst, LirTy::u64());
    }
}

/// The address an operand denotes. A slice is a `{ ptr, i64 }` value whose
/// first field is the address, so every consumer of the address extracts it —
/// the length rides in the value instead of beside it (DEVIATIONS D-01.4).
fn operand_ptr(e: &mut Emitter, value: u32, tag: &str) -> String {
    if matches!(e.types.get(&value), Some(LirTy::Slice { .. })) {
        let _ = writeln!(
            e.out,
            "  %slice_ptr{tag} = extractvalue {{ ptr, i64 }} %v{value}, 0"
        );
        format!("%slice_ptr{tag}")
    } else {
        format!("%v{value}")
    }
}

/// `(address, length)` of a `&str` operand as two C arguments. A text view is a
/// slice value, so the runtime reads the bytes it is told about and never a
/// header the producer happens not to have (DEVIATIONS D-01.5).
fn text_parts(e: &mut Emitter, value: u32, ty: &LirTy) -> Option<(String, String)> {
    if !matches!(ty, LirTy::Slice { .. }) {
        e.fail(format!(
            "a `&str` operand is not a view ({ty:?}): its length has no representation"
        ));
        return None;
    }
    let tag = e.fresh_temp()?;
    let _ = writeln!(
        e.out,
        "  %txt_ptr{tag} = extractvalue {{ ptr, i64 }} %v{value}, 0"
    );
    let _ = writeln!(
        e.out,
        "  %txt_len{tag} = extractvalue {{ ptr, i64 }} %v{value}, 1"
    );
    Some((format!("ptr %txt_ptr{tag}"), format!("i64 %txt_len{tag}")))
}

fn emit_instr(e: &mut Emitter, ins: &LirInstr, dst: Option<u32>) {
    // A void instruction still needs distinct temporary names. In particular,
    // `par_map` emits one store per element and all of those stores have no LIR
    // result; using `dst.unwrap_or(0)` made every one of them `%soff0`.
    let Some(temporary) = e.fresh_temp() else {
        e.fail("no fresh temporary name for LLVM instruction");
        return;
    };
    // Keep the established result-based spelling for valued instructions;
    // only void instructions need the independent temporary counter — and that
    // counter must not be spelled like a value id. It used to be: `%saddr34`
    // named both a valued `MakeSlice` whose result is value 34 and a void
    // `SliceAt` whose temporary happened to be 34, and clang answered with
    // "multiple definition of local value". Two namespaces, two spellings.
    let tag = match dst {
        Some(v) => v.to_string(),
        None => format!("t{temporary}"),
    };
    let d = |n: &str| match dst {
        Some(v) => format!("%v{v}"),
        None => format!("%{n}_tmp{temporary}"),
    };
    match ins {
        LirInstr::Const(lit, ty) => {
            let v = d("const");
            if let Some(dst) = dst {
                e.types.insert(dst, ty.clone());
            }
            if let lattice_ast::core::LitVal::Sym(name) = lit {
                if matches!(
                    ty,
                    LirTy::Ptr { .. } | LirTy::Arr { .. } | LirTy::Struct { .. } | LirTy::Fn { .. }
                ) {
                    let global = e.symbol_pointer(name);
                    let _ = writeln!(
                        e.out,
                        "  {v} = getelementptr inbounds i8, ptr {global}, i64 0"
                    );
                    return;
                }
            }
            // A literal is a real object with the allocation header the hosted
            // runtime reads, so `len` works and the value is a pointer —
            // `add ptr 0, 0` is not IR, which is why every native program with a
            // string literal failed in clang (D-65).
            let literal_bytes = match lit {
                lattice_ast::core::LitVal::Str(text) => Some(text.as_bytes().to_vec()),
                lattice_ast::core::LitVal::Bytes(raw) => Some(raw.clone()),
                _ => None,
            };
            if let Some(bytes) = literal_bytes {
                let global = e.string_pointer(&bytes);
                let data = format!("%litdata{tag}");
                let _ = writeln!(
                    e.out,
                    "  {data} = getelementptr inbounds i8, ptr {global}, i64 {LIT_HEADER_BYTES}"
                );
                if matches!(ty, LirTy::Slice { .. }) {
                    // Text and bytes are views: the literal's data and how many
                    // bytes it has, as one value (D-01.4/D-01.5).
                    let n = bytes.len();
                    let _ = writeln!(
                        e.out,
                        "  %litpair{tag} = insertvalue {{ ptr, i64 }} undef, ptr {data}, 0"
                    );
                    let _ = writeln!(
                        e.out,
                        "  {v} = insertvalue {{ ptr, i64 }} %litpair{tag}, i64 {n}, 1"
                    );
                } else {
                    let _ = writeln!(
                        e.out,
                        "  {v} = getelementptr inbounds i8, ptr {data}, i64 0"
                    );
                }
                return;
            }
            let text = match (lit, ty) {
                (lattice_ast::core::LitVal::Int(i), LirTy::Int { bits, .. }) => {
                    int_literal(*i, *bits)
                }
                (lattice_ast::core::LitVal::Bool(b), _) => format!("{}", *b as u8),
                (lattice_ast::core::LitVal::Char(c), LirTy::Int { bits, .. }) => {
                    int_literal(*c as i128, *bits)
                }
                (lattice_ast::core::LitVal::Unit, _) => "0".to_string(),
                _ => "0".to_string(),
            };
            // A bitcast preserves signed zero and NaN payloads; `fadd … 0.0`
            // would turn -0 into +0 and could quiet a signalling NaN.
            match (lit, ty) {
                (lattice_ast::core::LitVal::Float(f), LirTy::Float { bits: 16 }) => {
                    let _ = writeln!(
                        e.out,
                        "  {v}_wide = bitcast i64 {} to double",
                        f.to_bits() as i64
                    );
                    let _ = writeln!(e.out, "  {v} = fptrunc double {v}_wide to half");
                }
                (lattice_ast::core::LitVal::Float(f), LirTy::Float { bits: 32 }) => {
                    let _ = writeln!(
                        e.out,
                        "  {v} = bitcast i32 {} to float",
                        (*f as f32).to_bits() as i32
                    );
                }
                (lattice_ast::core::LitVal::Float(f), LirTy::Float { .. }) => {
                    let _ = writeln!(
                        e.out,
                        "  {v} = bitcast i64 {} to double",
                        f.to_bits() as i64
                    );
                }
                _ => {
                    let _ = writeln!(e.out, "  {v} = add {} {}, 0", ir_ty(ty), text);
                }
            }
        }
        LirInstr::Copy(v) => {
            let t = e.ty_of(v);
            if let Some(dst) = dst {
                e.types.insert(dst, t.clone());
            }
            let body = match &t {
                // `add double %v, 0` is not IR: the integer literal is not a
                // floating-point constant. A float copy needs a float zero.
                LirTy::Float { .. } => format!("fadd {} %v{v}, 0.0", ir_ty(&t)),
                _ if ir_ty(&t) == "ptr" => {
                    format!("getelementptr inbounds i8, ptr %v{v}, i64 0")
                }
                _ => format!("add {} %v{v}, 0", ir_ty(&t)),
            };
            let _ = writeln!(e.out, "  {} = {body}", d("copy"));
        }
        // A literal erasure folded into its operation (S1). The lowering is the
        // one for the pair it replaces — materialise the constant, then run the
        // ordinary binary emitter — so neither the emitted code nor the native
        // answer can depend on whether the fold happened, and there is no second
        // implementation of `add`/`cmp`/trap helpers to keep in step. LLVM folds
        // an immediate back into the instruction by itself.
        LirInstr::BinK {
            op,
            lhs,
            k,
            lit_ty,
            ty,
        } => {
            let Some(literal) = e.fresh_value() else {
                e.fail("no fresh SSA id for a folded literal");
                return;
            };
            emit_instr(
                e,
                &LirInstr::Const(k.clone(), lit_ty.clone()),
                Some(literal),
            );
            let pair = LirInstr::Bin {
                op: op.clone(),
                lhs: *lhs,
                rhs: literal,
                ty: ty.clone(),
            };
            emit_instr(e, &pair, dst);
        }
        LirInstr::Bin { op, lhs, rhs, ty } => {
            let v = d("bin");
            if let Some(dst) = dst {
                let result = if op.starts_with("cmp:") || op.starts_with("fcmp:") {
                    LirTy::Bool
                } else {
                    ty.clone()
                };
                e.types.insert(dst, result);
            }
            // Two views compare by their bytes (D-01.5): `icmp` has no ordering
            // on a pair, so the runtime compares and the answer is a predicate
            // against its result.
            if op.starts_with("cmp:") && matches!(e.ty_of(lhs), LirTy::Slice { .. }) {
                let lhs_ty = e.ty_of(lhs);
                let rhs_ty = e.ty_of(rhs);
                // `text_parts` reports a non-view operand itself; a failed
                // comparison emits nothing rather than a malformed call.
                let (Some((lp, ln)), Some((rp, rn))) =
                    (text_parts(e, *lhs, &lhs_ty), text_parts(e, *rhs, &rhs_ty))
                else {
                    return;
                };
                let cmp = e.need_intrinsic("lat_view_cmp", "i64", &["ptr", "i64", "ptr", "i64"]);
                let _ = writeln!(
                    e.out,
                    "  %viewcmp{tag} = call i64 @{cmp}({lp}, {ln}, {rp}, {rn})"
                );
                let pred = match op.trim_start_matches("cmp:") {
                    "Eq" => "eq",
                    "Ne" => "ne",
                    "Lt" => "slt",
                    "Le" => "sle",
                    "Gt" => "sgt",
                    "Ge" => "sge",
                    other => {
                        e.fail(format!("unknown comparison `cmp:{other}` on a view"));
                        return;
                    }
                };
                let _ = writeln!(e.out, "  {v} = icmp {pred} i64 %viewcmp{tag}, 0");
                return;
            }
            // A comparison yields `bool`, so its operands' type is the operand's
            // own, not the result's.
            let it = if op.starts_with("cmp:") || op.starts_with("fcmp:") {
                ir_ty(&e.ty_of(lhs))
            } else {
                ir_ty(ty)
            };
            if let Some(helper_op) = trap_binary_op(op) {
                let helper = e.trap_helper(helper_op, ty);
                let _ = writeln!(
                    e.out,
                    "  {v} = call {it} @{helper}({it} %v{lhs}, {it} %v{rhs})"
                );
                return;
            }
            if let Some(pred) = op.strip_prefix("cmp:") {
                // An ordering on an unsigned integer is unsigned. `slt` reads a
                // `u64` above `2^63` (or a `u8` above `127`) as negative, which
                // reverses the whole ordering and, worse, silently passes a
                // bounds guard: `Vec::get` with `2^63` took the `Some` edge and
                // read an element. Equality is sign-agnostic, and a value whose
                // type the emitter does not know keeps the signed predicate it
                // had before (`ty_of` answers `i64`), so nothing that used to be
                // emitted changes by accident. Same rule as `min`/`max` below.
                let unsigned = matches!(e.ty_of(lhs), LirTy::Int { signed: false, .. });
                let p = match (pred, unsigned) {
                    ("Eq", _) => "eq",
                    ("Ne", _) => "ne",
                    ("Lt", false) => "slt",
                    ("Le", false) => "sle",
                    ("Gt", false) => "sgt",
                    ("Ge", false) => "sge",
                    ("Lt", true) => "ult",
                    ("Le", true) => "ule",
                    ("Gt", true) => "ugt",
                    ("Ge", true) => "uge",
                    (other, _) => {
                        e.fail(format!("unsupported comparison `{other}`"));
                        return;
                    }
                };
                let line = format!("{v} = icmp {p} {it} %v{lhs}, %v{rhs}");
                // The oracle reads the *operand's type*, not the `unsigned` flag the
                // decision above used: a wrong flag is exactly the defect that has
                // to be caught, so it cannot also be its own referee (D-71).
                let operand_signed = matches!(e.ty_of(lhs), LirTy::Int { signed: true, .. });
                let expected = crate::translate::integer_compare(pred, operand_signed)
                    .map(|expected| expected.with_ty(it.clone()));
                e.emit_translated(line, expected);
                return;
            }
            if let Some(rest) = op.strip_prefix("fcmp:") {
                let p = match rest {
                    "Eq" => "oeq",
                    "Ne" => "une",
                    "Lt" => "olt",
                    "Le" => "ole",
                    "Gt" => "ogt",
                    "Ge" => "oge",
                    other => {
                        e.fail(format!("unsupported float comparison `{other}`"));
                        return;
                    }
                };
                let line = format!("{v} = fcmp {p} {it} %v{lhs}, %v{rhs}");
                let expected = crate::translate::float_compare(rest)
                    .map(|expected| expected.with_ty(it.clone()));
                e.emit_translated(line, expected);
                return;
            }
            if op.starts_with('f') && !op.starts_with("fcmp") {
                // Unary rounding operations have their own `Un` representation;
                // accepting them here would require a fictitious `rhs`.
                let instr = match op.as_str() {
                    "fAdd" | "fadd" => "fadd",
                    "fSub" | "fsub" => "fsub",
                    "fMul" | "fmul" => "fmul",
                    "fDiv" | "fdiv" => "fdiv",
                    "fmin" => {
                        let f = e.need_intrinsic(
                            &format!("llvm.minimum.{}", suffix(ty)),
                            &it.clone(),
                            &[&it, &it],
                        );
                        let _ = writeln!(
                            e.out,
                            "  {v} = call {} @{f}({it} %v{lhs}, {it} %v{rhs})",
                            it
                        );
                        return;
                    }
                    "fmax" => {
                        let f = e.need_intrinsic(
                            &format!("llvm.maximum.{}", suffix(ty)),
                            &it.clone(),
                            &[&it, &it],
                        );
                        let _ = writeln!(
                            e.out,
                            "  {v} = call {} @{f}({it} %v{lhs}, {it} %v{rhs})",
                            it
                        );
                        return;
                    }
                    _ => {
                        e.fail(format!("unsupported float op `{op}`"));
                        return;
                    }
                };
                let line = format!("{v} = {instr} {it} %v{lhs}, %v{rhs}");
                e.emit_translated(
                    line,
                    Some(crate::translate::Expected::new(instr).with_ty(it.clone())),
                );
                return;
            }
            // Integer arithmetic. Note the `checked` modes: they lower to the plain
            // operation, because the overflow case is excluded by a discharged
            // certificate, not by a runtime branch (§11.2).
            let instr = if matches!(op.as_str(), "add" | "addChecked" | "addWrap" | "addNocheck") {
                "add"
            } else if matches!(op.as_str(), "sub" | "subChecked" | "subWrap" | "subNocheck") {
                "sub"
            } else if matches!(op.as_str(), "mul" | "mulChecked" | "mulWrap" | "mulNocheck") {
                "mul"
            } else if op == "div" {
                if matches!(ty, LirTy::Int { signed: false, .. }) {
                    "udiv"
                } else {
                    "sdiv"
                }
            } else if op == "mod" {
                if matches!(ty, LirTy::Int { signed: false, .. }) {
                    "urem"
                } else {
                    // LLVM srem is poison for MIN % -1, but the VM defines the
                    // remainder as zero. Use a safe denominator before srem so
                    // even an unoptimised backend never executes the trap.
                    let _ = writeln!(e.out, "  {v}_neg1 = icmp eq {it} %v{rhs}, -1");
                    let _ = writeln!(
                        e.out,
                        "  {v}_den = select i1 {v}_neg1, {it} 1, {it} %v{rhs}"
                    );
                    let line = format!("{v} = srem {it} %v{lhs}, {v}_den");
                    let expected = crate::translate::integer_binop(op, true)
                        .map(|expected| expected.with_ty(it.clone()));
                    e.emit_translated(line, expected);
                    return;
                }
            } else if let Some(kind) = op.strip_prefix("bit:") {
                match kind {
                    "And" => "and",
                    "Or" => "or",
                    "Xor" => "xor",
                    "Shl" => "shl",
                    // A logical shift right only exists for an unsigned value:
                    // shifting in a sign bit changes the magnitude of a number
                    // whose top bit is a magnitude bit. This is the shift half of
                    // the D-69 family, and the translation check refuses the other
                    // answer before it can be written (D-71).
                    "Shr" => {
                        if matches!(ty, LirTy::Int { signed: true, .. }) {
                            "ashr"
                        } else {
                            "lshr"
                        }
                    }
                    other => {
                        e.fail(format!("unsupported bit op `{other}`"));
                        return;
                    }
                }
            } else if op == "mid" {
                // `(a & b) + ((a ^ b) >> 1)` is overflow-free at the source
                // width. Use an arithmetic shift for signed values and a
                // logical shift for unsigned values; `min(a, b)` is a different
                // operation and must never be used as a midpoint fallback.
                let shift = if matches!(ty, LirTy::Int { signed: true, .. }) {
                    "ashr"
                } else {
                    "lshr"
                };
                let _ = writeln!(e.out, "  {v}_and = and {it} %v{lhs}, %v{rhs}");
                let _ = writeln!(e.out, "  {v}_xor = xor {it} %v{lhs}, %v{rhs}");
                let line = format!("{v}_half = {shift} {it} {v}_xor, 1");
                let mid_signed = matches!(ty, LirTy::Int { signed: true, .. });
                let expected = crate::translate::integer_binop("bit:Shr", mid_signed)
                    .map(|expected| expected.with_ty(it.clone()));
                e.emit_translated(line, expected);
                let _ = writeln!(e.out, "  {v} = add {it} {v}_and, {v}_half");
                return;
            } else if op == "min" || op == "max" {
                let signed = matches!(ty, LirTy::Int { signed: true, .. });
                let predicate = match (op.as_str(), signed) {
                    ("min", true) => "slt",
                    ("min", false) => "ult",
                    ("max", true) => "sgt",
                    ("max", false) => "ugt",
                    _ => unreachable!(),
                };
                let line = format!("{v}_cmp = icmp {predicate} {it} %v{lhs}, %v{rhs}");
                let predicate_name = if op == "min" { "Lt" } else { "Gt" };
                let expected = crate::translate::integer_compare(predicate_name, signed)
                    .map(|expected| expected.with_ty(it.clone()));
                e.emit_translated(line, expected);
                let _ = writeln!(
                    e.out,
                    "  {v} = select i1 {v}_cmp, {it} %v{lhs}, {it} %v{rhs}"
                );
                return;
            } else {
                e.fail(format!("unsupported bin op `{op}`"));
                return;
            };
            if !instr.is_empty() {
                let line = format!("{v} = {instr} {it} %v{lhs}, %v{rhs}");
                let signed = matches!(ty, LirTy::Int { signed: true, .. });
                let expected = crate::translate::integer_binop(op, signed)
                    .map(|expected| expected.with_ty(it.clone()));
                e.emit_translated(line, expected);
            }
        }
        LirInstr::Tern {
            op,
            lhs,
            rhs,
            addend,
            ty,
        } => {
            let v = d("tern");
            if let Some(dst) = dst {
                e.types.insert(dst, ty.clone());
            }
            if op == "ffma" {
                let it = ir_ty(ty);
                let f = e.need_intrinsic(
                    &format!("llvm.fma.{}", suffix(ty)),
                    &it.clone(),
                    &[&it, &it, &it],
                );
                let _ = writeln!(
                    e.out,
                    "  {v} = call {it} @{f}({it} %v{lhs}, {it} %v{rhs}, {it} %v{addend})"
                );
            } else {
                e.fail(format!("unsupported tern op `{op}`"));
            }
        }
        LirInstr::Un { op, operand, ty } => {
            if let Some(dst) = dst {
                let result = if matches!(op.as_str(), "isnan" | "isfinite") {
                    LirTy::Bool
                } else {
                    ty.clone()
                };
                e.types.insert(dst, result);
            }
            let v = d("un");
            let it = ir_ty(ty);
            if op == "negTrap" {
                let helper = e.trap_helper(TrapHelperOp::Neg, ty);
                let _ = writeln!(e.out, "  {v} = call {it} @{helper}({it} %v{operand})");
                return;
            }
            match op.as_str() {
                // `negNocheck` is the certified negation (P3): the receipt
                // excluded the overflow, so the plain instruction is the answer.
                "neg" | "negNocheck" => {
                    // `0 - x` is the negation for both signednesses; the operand
                    // order is reversed, which the validator does not care about,
                    // but the instruction and its type are checked.
                    let line = format!("{v} = sub {it} 0, %v{operand}");
                    e.emit_translated(
                        line,
                        Some(crate::translate::Expected::new("sub").with_ty(it.clone())),
                    );
                }
                "not" => {
                    let line = format!("{v} = xor {it} %v{operand}, -1");
                    e.emit_translated(
                        line,
                        Some(crate::translate::Expected::new("xor").with_ty(it.clone())),
                    );
                }
                "fneg" => {
                    let line = format!("{v} = fneg {it} %v{operand}");
                    e.emit_translated(
                        line,
                        Some(crate::translate::Expected::new("fneg").with_ty(it.clone())),
                    );
                }
                "fabs" => {
                    let f =
                        e.need_intrinsic(&format!("llvm.fabs.{}", suffix(ty)), &it.clone(), &[&it]);
                    let _ = writeln!(e.out, "  {v} = call {} @{f}({it} %v{operand})", it);
                }
                "fsqrt" => {
                    let f =
                        e.need_intrinsic(&format!("llvm.sqrt.{}", suffix(ty)), &it.clone(), &[&it]);
                    let _ = writeln!(e.out, "  {v} = call {} @{f}({it} %v{operand})", it);
                }
                "ffloor" | "fceil" | "ftrunc" => {
                    let name = match op.as_str() {
                        "ffloor" => "llvm.floor",
                        "fceil" => "llvm.ceil",
                        _ => "llvm.trunc",
                    };
                    let f =
                        e.need_intrinsic(&format!("{name}.{}", suffix(ty)), &it.clone(), &[&it]);
                    let _ = writeln!(e.out, "  {v} = call {} @{f}({it} %v{operand})", it);
                }
                "isnan" => {
                    let _ = writeln!(e.out, "  {v} = fcmp uno {it} %v{operand}, %v{operand}");
                }
                "isfinite" => {
                    let _ = writeln!(e.out, "  {v} = fcmp ord {it} %v{operand}, %v{operand}");
                }
                o if o.starts_with("cnt:") => {
                    let (name, extra) = match &o[4..] {
                        "Clz" => ("llvm.ctlz", true),
                        "Ctz" => ("llvm.cttz", true),
                        "Popcnt" => ("llvm.ctpop", false),
                        "Bswap" => ("llvm.bswap", false),
                        other => {
                            e.fail(format!("unsupported count op `{other}`"));
                            return;
                        }
                    };
                    let params_vec: Vec<&str> = if extra { vec![&it, "i1"] } else { vec![&it] };
                    let f = e.need_intrinsic(
                        &format!("{name}.{}", suffix(ty)),
                        &it.clone(),
                        &params_vec,
                    );
                    if extra {
                        let _ = writeln!(
                            e.out,
                            "  {v} = call {} @{f}({it} %v{operand}, i1 false)",
                            it
                        );
                    } else {
                        let _ = writeln!(e.out, "  {v} = call {} @{f}({it} %v{operand})", it);
                    }
                }
                // A slice view is its base pointer: erasure keeps the value
                // identity (`SliceView | CopySlice`), so both backends return
                // the operand itself (DEVIATIONS D-82).
                "slice_view" => {
                    let v = d("slice_view");
                    let _ = writeln!(
                        e.out,
                        "  {v} = getelementptr inbounds i8, ptr %v{operand}, i64 0"
                    );
                }
                other => {
                    e.fail(format!("unsupported un op `{other}`"));
                }
            }
        }
        LirInstr::Cast { from, to, value } => {
            let v = d("cast");
            // The result has the target type; comparisons look operand types up
            // here, and an unrecorded cast made `fcmp olt i64` for two doubles.
            if let Some(dst) = dst {
                e.types.insert(dst, to.clone());
            }
            let (fi, ti) = (ir_ty(from), ir_ty(to));
            let body = match (from, to) {
                // Widening vs narrowing is decided by width and signedness: every
                // cast used to be emitted as `trunc`, so `u32 -> u64` produced
                // `trunc i32 %v0 to i64`, which is not a cast opcode at all.
                (LirTy::Int { bits: fb, signed }, LirTy::Int { bits: tb, .. }) => {
                    if tb < fb {
                        format!("trunc {fi} %v{value} to {ti}")
                    } else if tb > fb {
                        let op = if *signed { "sext" } else { "zext" };
                        format!("{op} {fi} %v{value} to {ti}")
                    } else {
                        // Same width, different signedness: no-op conversion.
                        format!("add {ti} %v{value}, 0")
                    }
                }
                (LirTy::Float { bits: fb }, LirTy::Float { bits: tb }) => {
                    if tb < fb {
                        format!("fptrunc {fi} %v{value} to {ti}")
                    } else if tb > fb {
                        format!("fpext {fi} %v{value} to {ti}")
                    } else {
                        format!("bitcast {fi} %v{value} to {ti}")
                    }
                }
                (LirTy::Float { .. }, LirTy::Int { signed, .. }) => {
                    // Saturating, as §11.2 requires.
                    let op = if *signed { "fptosi" } else { "fptoui" };
                    let f = e.need_intrinsic(
                        &format!("llvm.{op}.sat.{ti}.{}", suffix(from)),
                        &ti,
                        &[&fi],
                    );
                    let _ = writeln!(e.out, "  {v} = call {ti} @{f}({fi} %v{value})");
                    return;
                }
                (LirTy::Int { signed, .. }, LirTy::Float { .. }) => {
                    let op = if *signed { "sitofp" } else { "uitofp" };
                    format!("{op} {fi} %v{value} to {ti}")
                }
                // `bool as u8..u64` is a widen from the one-bit value: `true` is
                // 1, `false` is 0, and the interpreter answers the same. The table
                // used to stop at integers of the same family, so a legal program
                // (`true as u64`) was refused by the native backend alone with
                // `E5006/UNSUPPORTED_OP` while the VM answered 1.
                (LirTy::Bool, LirTy::Int { bits, .. }) => {
                    format!("zext i1 %v{value} to i{bits}")
                }
                // The other direction is `!= 0`, which is what the interpreter
                // does (2 → true), not a truncation to the low bit.
                (LirTy::Int { .. }, LirTy::Bool) => {
                    format!("icmp ne {fi} %v{value}, 0")
                }
                (LirTy::Ptr { .. }, LirTy::Int { .. }) => {
                    format!("ptrtoint {fi} %v{value} to {ti}")
                }
                (LirTy::Int { .. }, LirTy::Ptr { .. }) => {
                    format!("inttoptr {fi} %v{value} to {ti}")
                }
                _ => {
                    e.fail(format!("unsupported cast from {from:?} to {to:?}"));
                    return;
                }
            };
            let expected = match (from, to) {
                (LirTy::Int { bits: fb, signed }, LirTy::Int { bits: tb, .. }) => {
                    // The table is given both type spellings, because the shape of a
                    // cast depends on them: `trunc i32 %v to i8` carries a `to`, the
                    // same-width `add i64 %v, 0` does not (D-71).
                    let ir = crate::translate::Cast { from: &fi, to: &ti };
                    crate::translate::integer_cast(*fb, *signed, *tb, ir)
                }
                (LirTy::Float { bits: fb }, LirTy::Float { bits: tb }) => {
                    let ir = crate::translate::Cast { from: &fi, to: &ti };
                    crate::translate::float_cast(*fb, *tb, ir)
                }
                (LirTy::Int { signed, .. }, LirTy::Float { .. }) => Some(
                    crate::translate::Expected::new(if *signed { "sitofp" } else { "uitofp" })
                        .with_ty(fi.clone())
                        .with_to(ti.clone()),
                ),
                (LirTy::Ptr { .. }, LirTy::Int { .. }) => {
                    Some(crate::translate::Expected::new("ptrtoint").with_to(ti.clone()))
                }
                (LirTy::Int { .. }, LirTy::Ptr { .. }) => {
                    Some(crate::translate::Expected::new("inttoptr").with_to(ti.clone()))
                }
                (LirTy::Bool, LirTy::Int { .. }) => Some(
                    crate::translate::Expected::new("zext")
                        .with_ty("i1")
                        .with_to(ti.clone()),
                ),
                (LirTy::Int { .. }, LirTy::Bool) => Some(
                    crate::translate::Expected::new("icmp")
                        .with_predicate("ne")
                        .with_ty(fi.clone()),
                ),
                // Float→int is a saturating intrinsic call, and the cast table
                // describes instructions, not calls: `None` refuses it here.
                _ => None,
            };
            let line = format!("{v} = {body}");
            e.emit_translated(line, expected);
        }
        LirInstr::Alloca { ty, align } => {
            let v = d("alloca");
            if let Some(dst) = dst {
                e.types.insert(
                    dst,
                    LirTy::Ptr {
                        to: Box::new(ty.clone()),
                        mutable: true,
                    },
                );
            }
            let size = ty.size().unwrap_or(0).max(1);
            e.spill(format!(
                "{v} = alloca i8, i64 {size}, align {}",
                (*align).max(1)
            ));
        }
        LirInstr::Alloc { ty, count } => {
            let v = d("alloc");
            if let Some(dst) = dst {
                e.types.insert(
                    dst,
                    LirTy::Ptr {
                        to: Box::new(ty.clone()),
                        mutable: true,
                    },
                );
            }
            let size = ty.size().unwrap_or(1).max(1) * (*count).max(1);
            let f = e.need_intrinsic("lat_alloc", "ptr", &["i64"]);
            let _ = writeln!(e.out, "  {v} = call ptr @{f}(i64 {size})");
        }
        LirInstr::Free(v0) => {
            // A view borrows the bytes it points into; releasing it would free
            // a block the view does not own (the VM's `free_value` says the
            // same).  Only an owning pointer reaches `lat_free`.
            if matches!(e.types.get(v0), Some(LirTy::Slice { .. })) {
                let _ = writeln!(e.out, "  ; free of a view: nothing to release");
                return;
            }
            let f = e.need_intrinsic("lat_free", "void", &["ptr"]);
            let _ = writeln!(e.out, "  call void @{f}(ptr %v{v0})");
        }
        LirInstr::Load { ptr, index, ty } => {
            let v = d("load");
            if let Some(dst) = dst {
                e.types.insert(dst, ty.clone());
            }
            let size = ty.size().unwrap_or(1).max(1);
            let base = operand_ptr(e, *ptr, &tag);
            let _ = writeln!(e.out, "  %off{d} = mul i64 %v{index}, {size}", d = tag);
            let _ = writeln!(
                e.out,
                "  %addr{d} = getelementptr inbounds i8, ptr {base}, i64 %off{d}",
                d = tag
            );
            let _ = writeln!(
                e.out,
                "  {v} = load {}, ptr %addr{d}, align {size}",
                ir_ty(ty),
                d = tag
            );
        }
        LirInstr::Store {
            ptr,
            index,
            value,
            ty,
        } => {
            let size = ty.size().unwrap_or(1).max(1);
            let base = operand_ptr(e, *ptr, &tag);
            let _ = writeln!(e.out, "  %soff{tag} = mul i64 %v{index}, {size}");
            let _ = writeln!(
                e.out,
                "  %saddr{tag} = getelementptr inbounds i8, ptr {base}, i64 %soff{tag}"
            );
            let _ = writeln!(
                e.out,
                "  store {} %v{value}, ptr %saddr{tag}, align {size}",
                ir_ty(ty)
            );
        }
        LirInstr::Len(v0) => {
            let v = d("len");
            if let Some(dst) = dst {
                e.types.insert(dst, LirTy::u64());
            }
            if matches!(e.types.get(v0), Some(LirTy::Slice { .. })) {
                // The slice carries its own live count; the allocation behind it
                // may be longer (D-01.4).
                let _ = writeln!(e.out, "  {v} = extractvalue {{ ptr, i64 }} %v{v0}, 1");
            } else {
                let f = e.need_intrinsic("lat_alloc_len", "i64", &["ptr"]);
                let _ = writeln!(e.out, "  {v} = call i64 @{f}(ptr %v{v0})");
            }
        }
        LirInstr::Construct {
            ty,
            nargs,
            args,
            fields,
            ..
        } => {
            // An aggregate is a memory object. Constructor fields, when present,
            // are initialized at their declared offsets; no opaque `i64` value is
            // used as an aggregate SSA value.
            let v = d("agg");
            if let Some(dst) = dst {
                e.types.insert(dst, ty.clone());
            }
            // The block *is* the aggregate's storage, so it has to cover the
            // fields that are about to be stored into it. `ty` is normally the
            // aggregate, but when the constructor's result is taken by
            // reference the erasure keeps the reference type here, whose
            // `size()` is one word — and the fields were then written past the
            // end of the block. That is UB, and the optimiser acted on it: at
            // `-O2` the derived-`cmp` fixture folded to `poison` and answered
            // 96 where the VM answers 15 (`scripts/native-check.sh`, "vm ==
            // llvm (derive)"), while `-O0` — everything this backend used to
            // emit — happened to keep the extra word on the stack. The storage
            // is the larger of the declared type and the end of the last field;
            // a block that is too large is harmless, one that is too small is
            // not.
            let fields_end = args
                .iter()
                .zip(fields.iter())
                .map(|(_, field)| u64::from(field.offset) + u64::from(field.ty.size().unwrap_or(8)))
                .max()
                .unwrap_or(0);
            let size = u64::from(ty.size().unwrap_or(8)).max(1).max(fields_end);
            if matches!(dst, Some(id) if e.escaping.contains(&id)) {
                // Escaping storage (see `escaping_values`): heap, so the
                // block outlives this frame. `lat_alloc` returns the same
                // 64-byte alignment and zeroes the block — a superset of
                // what the alloca promised. Erasure's `Free` ops release
                // these at the same points they release `Alloc` blocks;
                // the rest leak exactly as `Alloc` blocks already do on
                // this backend.
                let f = e.need_intrinsic("lat_alloc", "ptr", &["i64"]);
                let _ = writeln!(e.out, "  {v} = call ptr @{f}(i64 {size})");
            } else {
                e.spill(format!(
                    "{v} = alloca i8, i64 {size}, align 64 ; nargs {nargs}"
                ));
            }
            for (field_index, (value, field)) in args.iter().zip(fields.iter()).enumerate() {
                let field_ty = &field.ty;
                let _ = writeln!(
                    e.out,
                    "  %aggfield{tag}_{field_index} = getelementptr inbounds i8, ptr {v}, i64 {}",
                    field.offset
                );
                let _ = writeln!(
                    e.out,
                    "  store {} %v{value}, ptr %aggfield{tag}_{field_index}, align {}",
                    ir_ty(field_ty),
                    field_ty.align().unwrap_or(1).max(1)
                );
            }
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
            // A slice value is `{ ptr, i64 }`: the address of the first live
            // element and the count. `MakeSlice` counts `end - begin`;
            // `SliceAt` is handed the count directly.
            let v = d("slice");
            if let Some(dst) = dst {
                e.types.insert(
                    dst,
                    LirTy::Slice {
                        elem: Box::new(elem.clone()),
                        mutable: true,
                        text: *text,
                    },
                );
            }
            let size = elem.size().unwrap_or(1).max(1);
            let from = operand_ptr(e, *base, &tag);
            let _ = writeln!(e.out, "  %sbeg{tag} = mul i64 %v{begin}, {size}");
            let _ = writeln!(
                e.out,
                "  %saddr{tag} = getelementptr inbounds i8, ptr {from}, i64 %sbeg{tag}"
            );
            let _ = writeln!(e.out, "  %slen{tag} = sub i64 %v{end}, %v{begin} ; count");
            let count = match ins {
                LirInstr::MakeSlice { .. } => format!("%slen{tag}"),
                _ => format!("%v{end}"),
            };
            let _ = writeln!(
                e.out,
                "  %spair{tag} = insertvalue {{ ptr, i64 }} undef, ptr %saddr{tag}, 0"
            );
            let _ = writeln!(
                e.out,
                "  {v} = insertvalue {{ ptr, i64 }} %spair{tag}, i64 {count}, 1"
            );
        }
        LirInstr::Offset { base, index, ty } => {
            let v = d("offset");
            if let Some(dst) = dst {
                e.types.insert(
                    dst,
                    LirTy::Ptr {
                        to: Box::new(ty.clone()),
                        mutable: false,
                    },
                );
            }
            // A typed `gep` scales the index by the element size exactly as the
            // VM's `Offset` does.
            let from = operand_ptr(e, *base, &tag);
            let _ = writeln!(
                e.out,
                "  {v} = getelementptr inbounds {}, ptr {from}, i64 %v{index}",
                ir_ty(ty)
            );
        }
        LirInstr::Field {
            base,
            index,
            ty,
            offset,
        } => {
            let v = d("field");
            if let Some(dst) = dst {
                e.types.insert(dst, ty.clone());
            }
            let _ = writeln!(
                e.out,
                "  %foff{tag} = getelementptr inbounds i8, ptr %v{base}, i64 {off}",
                tag = tag,
                off = offset
            );
            let _ = writeln!(
                e.out,
                "  {v} = load {}, ptr %foff{tag}, align {}",
                ir_ty(ty),
                ty.align().unwrap_or(1).max(1),
                tag = tag
            );
            let _ = index; // the source index is retained for the VM's Agg view
        }
        LirInstr::FieldStore {
            base,
            index,
            ty,
            offset,
            value,
        } => {
            // The mirror of `Field`: one byte-addressed store at the same L4
            // offset, then the base again as the result. Producing the base
            // keeps `p.f = e` a place *update* in the lowering rather than a
            // rebinding of the field: a borrowed place writes through the same
            // pointer, and a value aggregate is rebuilt by the VM.
            let v = d("fieldset");
            if let Some(dst) = dst {
                e.types
                    .insert(dst, e.types.get(base).cloned().unwrap_or(LirTy::Unit));
            }
            let _ = writeln!(
                e.out,
                "  %fsoff{tag} = getelementptr inbounds i8, ptr %v{base}, i64 {offset}"
            );
            let _ = writeln!(
                e.out,
                "  store {} %v{value}, ptr %fsoff{tag}, align {}",
                ir_ty(ty),
                ty.align().unwrap_or(1).max(1)
            );
            let _ = index; // the source index is retained for the VM's Agg view
            let _ = writeln!(
                e.out,
                "  {v} = getelementptr inbounds i8, ptr %v{base}, i64 0"
            );
        }
        LirInstr::Update {
            ptr,
            index,
            value,
            ty,
            result,
        } => {
            let v = d("update");
            if let Some(dst) = dst {
                e.types.insert(dst, result.clone());
            }
            let size = ty.size().unwrap_or(1).max(1);
            let from = operand_ptr(e, *ptr, &tag);
            let _ = writeln!(e.out, "  %usoff{tag} = mul i64 %v{index}, {size}");
            let _ = writeln!(
                e.out,
                "  %uaddr{tag} = getelementptr inbounds i8, ptr {from}, i64 %usoff{tag}"
            );
            let _ = writeln!(
                e.out,
                "  store {} %v{value}, ptr %uaddr{tag}, align {}",
                ir_ty(ty),
                ty.align().unwrap_or(1).max(1)
            );
            if matches!(e.types.get(ptr), Some(LirTy::Slice { .. })) {
                // Writing through a view leaves the view itself unchanged, count
                // and address alike (D-01.4).
                let _ = writeln!(
                    e.out,
                    "  %uaddr0{tag} = extractvalue {{ ptr, i64 }} %v{ptr}, 0"
                );
                let _ = writeln!(
                    e.out,
                    "  {v} = insertvalue {{ ptr, i64 }} %v{ptr}, ptr %uaddr0{tag}, 0"
                );
            } else if ir_ty(result) == "ptr" {
                let _ = writeln!(
                    e.out,
                    "  {v} = getelementptr inbounds i8, ptr %v{ptr}, i64 0"
                );
            } else {
                let _ = writeln!(e.out, "  {v} = add {} %v{ptr}, 0", ir_ty(result));
            }
        }
        LirInstr::MakeClosure {
            trampoline,
            sig_rets,
            captures,
            ..
        } => {
            // The environment block mirrors the VM's (D-93): a heap block
            // whose word 0 is the trampoline's code pointer and whose
            // captures sit at `closure_env_layout` offsets. It goes through
            // `lat_alloc`, so a program that builds a closure takes the
            // hosted runtime like every other heap block in the program.
            let v = d("closure");
            if let Some(dst) = dst {
                e.types.insert(
                    dst,
                    LirTy::Fn {
                        sig: fn_sig_id(sig_rets),
                    },
                );
            }
            let capture_tys: Vec<LirTy> = captures.iter().map(|(_, t)| t.clone()).collect();
            let Some((size, offsets)) = closure_env_layout(&capture_tys) else {
                e.fail("closure capture has no stored layout for an environment block");
                return;
            };
            let f = e.need_intrinsic("lat_alloc", "ptr", &["i64"]);
            let _ = writeln!(e.out, "  {v} = call ptr @{f}(i64 {size})");
            let sym = e.symbol(trampoline);
            let _ = writeln!(e.out, "  store ptr @{sym}, ptr {v}, align 8");
            for (i, ((value, ty), offset)) in captures.iter().zip(offsets.iter()).enumerate() {
                let _ = writeln!(
                    e.out,
                    "  %envcap{tag}_{i} = getelementptr inbounds i8, ptr {v}, i64 {offset}"
                );
                let _ = writeln!(
                    e.out,
                    "  store {} %v{value}, ptr %envcap{tag}_{i}, align {}",
                    ir_ty(ty),
                    ty.align().unwrap_or(1).max(1)
                );
            }
        }
        LirInstr::CallIndirect {
            callee,
            sig_rets,
            args,
            aggregate,
            ..
        } => {
            // The code pointer is word 0 of the environment block, and the
            // block itself is the trampoline's first argument: one uniform
            // `(env, visible…)` ABI for every closure value, captured or not
            // (D-93). The visible signature was checked by erasure against
            // the trampoline this callee was built with, so the call site
            // needs no further check of its own.
            let code = format!("%fncode{tag}");
            let _ = writeln!(e.out, "  {code} = load ptr, ptr %v{callee}, align 8");
            let mut a: Vec<String> = vec![format!("ptr %v{callee}")];
            for (x, ty) in args {
                a.push(format!("{} %v{x}", ir_ty(ty)));
            }
            let single_struct = matches!(sig_rets.as_slice(), [LirTy::Struct { .. }]);
            let multi = sig_rets.len() > 1;
            if multi || single_struct {
                // The trampoline's internal ABI: a leading caller-owned
                // result block, exactly as a direct call to a function with
                // these returns would be emitted.
                let Some((size, _slots)) = multi_return_layout(sig_rets) else {
                    e.fail("indirect call has no computable result layout");
                    return;
                };
                let slot = match dst {
                    Some(value) => value,
                    None => {
                        let Some(value) = e.fresh_value() else {
                            e.fail("no fresh SSA id for indirect call result");
                            return;
                        };
                        value
                    }
                };
                e.spill(format!(
                    "%v{slot} = alloca i8, i64 {size}, align 64 ; indirect multi-return"
                ));
                if let Some(dst) = dst {
                    if single_struct {
                        e.types.insert(dst, sig_rets[0].clone());
                    } else {
                        e.types.insert(
                            dst,
                            LirTy::Ptr {
                                to: Box::new(LirTy::int(8, false)),
                                mutable: false,
                            },
                        );
                    }
                }
                a.insert(0, format!("ptr %v{slot}"));
                let _ = writeln!(e.out, "  call void {code}({})", a.join(", "));
            } else if *aggregate && sig_rets.len() == 1 {
                // One surviving scalar of a flattened aggregate return: the
                // trampoline returns it normally, and the caller's aggregate
                // block boxes it at its single slot, as for a direct call.
                let Some((size, slots)) = multi_return_layout(sig_rets) else {
                    e.fail("indirect call has no computable result layout");
                    return;
                };
                let Some(temp) = e.fresh_value() else {
                    e.fail("no fresh SSA id for indirect call result");
                    return;
                };
                let slot = match dst {
                    Some(value) => value,
                    None => {
                        let Some(value) = e.fresh_value() else {
                            e.fail("no fresh SSA id for indirect call result");
                            return;
                        };
                        value
                    }
                };
                e.spill(format!(
                    "%v{slot} = alloca i8, i64 {size}, align 64 ; indirect aggregate"
                ));
                if let Some(dst) = dst {
                    e.types.insert(
                        dst,
                        LirTy::Ptr {
                            to: Box::new(LirTy::int(8, false)),
                            mutable: false,
                        },
                    );
                }
                let ret = ir_ty(&sig_rets[0]);
                let _ = writeln!(e.out, "  %v{temp} = call {ret} {code}({})", a.join(", "));
                let Some((offset, ty)) = slots.first() else {
                    e.fail("indirect aggregate call result has no return slot");
                    return;
                };
                let _ = writeln!(
                    e.out,
                    "  %fnslot{slot} = getelementptr inbounds i8, ptr %v{slot}, i64 {offset}"
                );
                let _ = writeln!(
                    e.out,
                    "  store {} %v{temp}, ptr %fnslot{slot}, align {}",
                    ir_ty(ty),
                    ty.align().unwrap_or(1).max(1)
                );
            } else if sig_rets.is_empty() {
                let _ = writeln!(e.out, "  call void {code}({})", a.join(", "));
            } else {
                let v = d("call");
                if let Some(dst) = dst {
                    e.types.insert(dst, sig_rets[0].clone());
                }
                let ret = ir_ty(&sig_rets[0]);
                let _ = writeln!(e.out, "  {v} = call {ret} {code}({})", a.join(", "));
            }
        }
        LirInstr::Call {
            target,
            args,
            rets,
            aggregate,
        } => {
            if let Some(operation) = target.strip_prefix("__lat_vec_") {
                emit_vector_runtime(e, operation, args, rets, dst);
                return;
            }
            if let Some(operation) = target.strip_prefix("__lat_str_") {
                emit_string_runtime(e, operation, args, dst);
                return;
            }
            if let Some(operation) = target.strip_prefix("__lat_char_") {
                emit_string_runtime(e, operation, args, dst);
                return;
            }
            if target == "__lat_io_write" {
                emit_io_write(e, args, dst);
                return;
            }
            if let Some(operation) = target.strip_prefix("__lat_derive_") {
                let operation = operation
                    .split_once(':')
                    .map_or(operation, |(operation, _)| operation)
                    .to_string();
                e.fail_derive(&operation);
                return;
            }
            // A bind call crosses to the C symbol (§7.2, D-105): declare it
            // once from the bind table and call it by its own name, not the
            // mangled internal one. A slice *parameter* crosses as its
            // address — the spelling carries the length as an explicit count
            // parameter, exactly as the C prototype does — while a slice
            // *result* or a multi-result bind has no such spelling and is
            // refused here rather than emitted as a plausible-looking wrong
            // call.
            let bind = e.binds.get(target).cloned();
            if let Some(bf) = &bind {
                let bad_shape =
                    bf.rets.len() > 1 || bf.rets.iter().any(|t| matches!(t, LirTy::Slice { .. }));
                if bad_shape {
                    e.fail(format!(
                        "bind `{}` has a slice-result/multi-result signature the native backend cannot spell yet",
                        bf.name
                    ));
                    return;
                }
                let ret = bf
                    .rets
                    .first()
                    .map(ir_ty)
                    .unwrap_or_else(|| "void".to_string());
                let params: Vec<String> = bf
                    .params
                    .iter()
                    .map(|t| {
                        if matches!(t, LirTy::Slice { .. }) {
                            "ptr".to_string()
                        } else {
                            ir_ty(t)
                        }
                    })
                    .collect();
                let refs: Vec<&str> = params.iter().map(|s| s.as_str()).collect();
                e.declare(&bf.symbol, &ret, &refs);
            }
            let export_name = e.export_call_name(target);
            let sym = if let Some(bf) = &bind {
                bf.symbol.clone()
            } else if let Some(name) = &export_name {
                e.symbol(name)
            } else if let Some(hex) = target.strip_prefix('#') {
                format!("lat_fn_{}", &hex[..hex.len().min(16)])
            } else {
                e.symbol(target)
            };
            let export_return = if export_name.is_some() {
                match rets.as_slice() {
                    [LirTy::Struct { name, .. }] => e.export_structs.get(name).cloned(),
                    _ => None,
                }
            } else {
                None
            };
            // A flattened Core call is an aggregate at its SSA result even
            // when erasure leaves only one (or zero) runtime returns. Ordinary
            // multi-return calls already use this path; the aggregate flag is
            // what makes the reduced case explicit instead of guessing from a
            // scalar LIR type.
            let sig_rets = e.internal_returns.get(target).cloned().unwrap_or_default();
            let internal_aggregate =
                export_name.is_none() && matches!(sig_rets.as_slice(), [LirTy::Struct { .. }]);
            // Erasure drops an aggregate return from the call's own `rets`
            // (it travels through the hidden result pointer), so a call to a
            // struct-returning generic instance — a constructor rewritten
            // at instantiation, whose call-site annotation still names the
            // template type — arrives with `rets` empty while the callee
            // signature is `[Struct]`. The signature is then the only place
            // the aggregate survives; use it for the result layout and the
            // slot typing below (which indexes the first return type).
            let effective_rets: &[LirTy] = if rets.is_empty() && internal_aggregate {
                &sig_rets
            } else {
                rets
            };
            let flattened_aggregate = export_return.is_none()
                && (internal_aggregate || *aggregate || effective_rets.len() > 1);
            let result_slots = if flattened_aggregate {
                let Some(layout) = multi_return_layout(effective_rets) else {
                    e.fail("aggregate call has no computable result layout");
                    return;
                };
                Some(layout)
            } else {
                None
            };
            let ret = match rets.len() {
                0 => "void".to_string(),
                1 if export_return.is_some() => {
                    let LirTy::Struct { name, .. } = &rets[0] else {
                        unreachable!()
                    };
                    llvm_struct_name(name)
                }
                1 if internal_aggregate => "void".to_string(),
                1 => ir_ty(&rets[0]),
                _ => "void".to_string(),
            };
            let mut a: Vec<String> = Vec::new();
            // NUL-terminated copies made for `&str` bind arguments (see the
            // slice-argument branch below); freed once the call is emitted.
            let mut cstr_temps: Vec<String> = Vec::new();
            for (x, ty) in args {
                if export_name.is_some() {
                    if let LirTy::Struct { name, .. } = ty {
                        let Some(c) = e.export_structs.get(name).cloned() else {
                            e.fail(format!("call has no C layout for aggregate `{name}`"));
                            return;
                        };
                        let Some(temp) = e.fresh_value() else {
                            e.fail("no fresh SSA id for C aggregate argument");
                            return;
                        };
                        let _ = writeln!(
                            e.out,
                            "  %v{temp} = load {}, ptr %v{x}, align {}",
                            llvm_struct_name(name),
                            c.align
                        );
                        a.push(format!("{} %v{temp}", llvm_struct_name(name)));
                        continue;
                    }
                }
                if bind.is_some() && matches!(ty, LirTy::Slice { .. }) {
                    if let LirTy::Slice {
                        text: true,
                        mutable: false,
                        ..
                    } = ty
                    {
                        // A `&str` crossing: C wants a NUL-terminated
                        // `char*`, and a lattice text view carries no
                        // terminator (the byte past its end is the next
                        // character of the producer, or allocator slack
                        // past a block the length exactly fills). Copy it
                        // (`lat_cstr_copy`); the copy is freed right after
                        // the call below. Mutable views never take this
                        // path — a callee may write through them.
                        let Some((p_arg, l_arg)) = text_parts(e, *x, ty) else {
                            return;
                        };
                        let f = e.need_intrinsic("lat_cstr_copy", "ptr", &["ptr", "i64"]);
                        let Some(tag) = e.fresh_temp() else {
                            e.fail("no fresh temporary for a bind text argument");
                            return;
                        };
                        let _ = writeln!(e.out, "  %cstr{tag} = call ptr @{f}({p_arg}, {l_arg})");
                        cstr_temps.push(format!("%cstr{tag}"));
                        a.push(format!("ptr %cstr{tag}"));
                        continue;
                    }
                    // The declaration above spelled this parameter `ptr`;
                    // the slice value itself is a `{ptr, i64}` pair, so the
                    // call passes its address field (see `operand_ptr`).
                    let Some(tag) = e.fresh_temp() else {
                        e.fail("no fresh temporary for a bind slice argument");
                        return;
                    };
                    let p = operand_ptr(e, *x, &tag.to_string());
                    a.push(format!("ptr {p}"));
                    continue;
                }
                a.push(format!("{} %v{x}", ir_ty(ty)));
            }
            if let Some(c) = export_return {
                let Some(temp) = e.fresh_value() else {
                    e.fail("no fresh SSA id for C aggregate call result");
                    return;
                };
                if let Some(dst) = dst {
                    e.types.insert(dst, rets[0].clone());
                    e.spill(format!(
                        "%v{dst} = alloca i8, i64 {}, align 64 ; C aggregate call result",
                        c.size
                    ));
                }
                let _ = writeln!(e.out, "  %v{temp} = call {ret} @{sym}({})", a.join(", "));
                if let Some(dst) = dst {
                    let _ = writeln!(
                        e.out,
                        "  store {} %v{temp}, ptr %v{dst}, align {}",
                        ret, c.align
                    );
                }
            } else if let Some((size, slots)) = result_slots {
                let slot = match dst {
                    Some(value) => value,
                    None => {
                        let Some(value) = e.fresh_value() else {
                            e.fail("no fresh SSA id for multi-value call result");
                            return;
                        };
                        value
                    }
                };
                let ptr = format!("%v{slot}");
                e.spill(format!(
                    "{ptr} = alloca i8, i64 {size}, align 64 ; multi-return"
                ));
                if let Some(dst) = dst {
                    if internal_aggregate {
                        e.types.insert(dst, effective_rets[0].clone());
                    } else {
                        e.types.insert(
                            dst,
                            LirTy::Ptr {
                                to: Box::new(LirTy::int(8, false)),
                                mutable: false,
                            },
                        );
                    }
                }
                if internal_aggregate {
                    // A single aggregate has one memory object, not a tuple of
                    // independent return slots.  Copy it through the hidden
                    // caller-owned pointer just like a multi-value result.
                    a.insert(0, format!("ptr {ptr}"));
                    let _ = writeln!(e.out, "  call void @{sym}({})", a.join(", "));
                } else if rets.len() > 1 {
                    // Internal calls use a leading hidden result pointer;
                    // exported C functions append it after source parameters.
                    if export_name.is_some() {
                        a.push(format!("ptr {ptr}"));
                    } else {
                        a.insert(0, format!("ptr {ptr}"));
                    }
                    let _ = writeln!(e.out, "  call void @{sym}({})", a.join(", "));
                } else if rets.len() == 1 {
                    // The callee returns the one surviving scalar normally.
                    // Box it in the caller's compacted aggregate so a Core field
                    // projection still sees the original tuple shape.
                    let Some(temp) = e.fresh_value() else {
                        e.fail("no fresh SSA id for aggregate call result");
                        return;
                    };
                    let _ = writeln!(e.out, "  %v{temp} = call {ret} @{sym}({})", a.join(", "));
                    let Some((offset, ty)) = slots.first() else {
                        e.fail("aggregate call result has no return slot");
                        return;
                    };
                    let _ = writeln!(
                        e.out,
                        "  %lat.call.slot{slot} = getelementptr inbounds i8, ptr {ptr}, i64 {offset}"
                    );
                    let _ = writeln!(
                        e.out,
                        "  store {} %v{temp}, ptr %lat.call.slot{slot}, align {}",
                        ir_ty(ty),
                        ty.align().unwrap_or(1).max(1)
                    );
                } else {
                    let _ = writeln!(e.out, "  call void @{sym}({})", a.join(", "));
                }
            } else if ret == "void" {
                let _ = writeln!(e.out, "  call void @{sym}({})", a.join(", "));
            } else {
                let v = d("call");
                if let Some(dst) = dst {
                    e.types.insert(dst, rets[0].clone());
                }
                let _ = writeln!(e.out, "  {v} = call {ret} @{sym}({})", a.join(", "));
            }
            if !cstr_temps.is_empty() {
                let f = e.need_intrinsic("lat_free", "void", &["ptr"]);
                for t in &cstr_temps {
                    let _ = writeln!(e.out, "  call void @{f}(ptr {t})");
                }
            }
        }
        LirInstr::Zeroize(v0) => {
            // `ExplicitZeroize` is a real memset, not an optimisation hint.
            let f = e.need_intrinsic("llvm.memset.p0.i64", "void", &["ptr", "i8", "i64", "i1"]);
            let _ = writeln!(
                e.out,
                "  call void @{f}(ptr %v{v0}, i8 0, i64 64, i1 false)"
            );
        }
        LirInstr::Reduce {
            op,
            args,
            order,
            ty,
        } => {
            if args.is_empty() {
                e.fail("empty reduction has no result");
                return;
            }
            let Some(steps) = reduction_plan(args.len(), *order) else {
                e.fail("empty reduction has no result");
                return;
            };
            if steps.is_empty() {
                emit_instr(e, &LirInstr::Copy(args[0]), dst);
                return;
            }
            let mut values = args.clone();
            for (index, step) in steps.iter().enumerate() {
                let result = if index + 1 == steps.len() {
                    match dst {
                        Some(value) => value,
                        None => {
                            let Some(value) = e.fresh_value() else {
                                e.fail("no fresh SSA id for reduction result");
                                return;
                            };
                            value
                        }
                    }
                } else {
                    let Some(value) = e.fresh_value() else {
                        e.fail("no fresh SSA id for reduction intermediate");
                        return;
                    };
                    value
                };
                let instruction = LirInstr::Bin {
                    op: op.clone(),
                    lhs: values[step.lhs],
                    rhs: values[step.rhs],
                    ty: ty.clone(),
                };
                // Reuse the ordinary binary emitter: comparison, NaN,
                // rounding, integer and float dispatch stay identical to an
                // explicitly written reduction chain.
                emit_instr(e, &instruction, Some(result));
                values.push(result);
            }
        }
        LirInstr::Runtime { primitive, args } => {
            let sym = format!("lat_rt_{}", mangle(primitive.trim_start_matches("ffi:")));
            let v = d("rt");
            let a: Vec<String> = args.iter().map(|x| format!("i64 %v{x}")).collect();
            let _ = writeln!(e.out, "  {v} = call i64 @{sym}({})", a.join(", "));
        }
        LirInstr::FoldBegin { decay, state_slots } => {
            let _ = writeln!(e.out, "  ; fold begin decay={decay:?} slots={state_slots}");
        }
        LirInstr::FoldNext { state_slots } => {
            let _ = writeln!(e.out, "  ; fold next slots={state_slots}");
        }
        LirInstr::ValuedParJoin {
            lanes,
            args,
            ty,
            fields,
        } => {
            if *lanes == 1 {
                if let Some(value) = args.first() {
                    emit_instr(e, &LirInstr::Copy(*value), dst);
                }
            } else if let Some(ty) = ty {
                // Use the same aggregate layout and field stores as an
                // ordinary tuple constructor; only the scheduling marker is
                // different, and LLVM does not execute the recorder.
                emit_instr(
                    e,
                    &LirInstr::Construct {
                        ty: ty.clone(),
                        variant: None,
                        nargs: args.len() as u32,
                        args: args.clone(),
                        fields: fields.clone(),
                    },
                    dst,
                );
            } else {
                e.fail("valued multi-lane par join has no result layout");
            }
        }
        LirInstr::ParJoin { lanes } => {
            let _ = writeln!(e.out, "  ; par join lanes={lanes}");
        }
    }
}

fn suffix(t: &LirTy) -> String {
    match t {
        LirTy::Int { bits, .. } => format!("i{bits}"),
        LirTy::Float { bits: 16 } => "f16".into(),
        LirTy::Float { bits: 32 } => "f32".into(),
        LirTy::Float { .. } => "f64".into(),
        _ => "i64".into(),
    }
}

fn emit_term(
    e: &mut Emitter,
    t: &LirTerm,
    region: u32,
    rets: &[LirTy],
    result_slots: Option<&[(u32, LirTy)]>,
    export_struct: Option<&CStruct>,
) {
    let _ = Decay::Half;
    match t {
        LirTerm::Ret(vs, _) => match (vs.len(), rets.first(), result_slots) {
            (0, _, _) => {
                let _ = writeln!(e.out, "  ret void");
            }
            (1, Some(LirTy::Struct { .. }), None) if export_struct.is_some() => {
                let c = export_struct.expect("checked export struct");
                let ty = llvm_struct_name(&c.name);
                // The internal aggregate is memory-backed, but the C ABI
                // returns one struct value.  Load it before the local
                // constructor storage goes out of scope.
                let _ = writeln!(
                    e.out,
                    "  %lat.ret.value{region} = load {ty}, ptr %v{}, align {}",
                    vs[0], c.align
                );
                let _ = writeln!(e.out, "  ret {ty} %lat.ret.value{region}");
            }
            (1, Some(LirTy::Struct { size, .. }), Some(_)) => {
                // The source aggregate is function-local.  Copy it into the
                // caller-owned slot before returning; returning its pointer
                // would leave the caller with a dangling stack pointer.
                let memcpy = e.need_intrinsic(
                    "llvm.memcpy.p0.p0.i64",
                    "void",
                    &["ptr", "ptr", "i64", "i1"],
                );
                let _ = writeln!(
                    e.out,
                    "  call void @{memcpy}(ptr %lat.ret, ptr %v{}, i64 {size}, i1 false)",
                    vs[0]
                );
                let _ = writeln!(e.out, "  ret void");
            }
            (1, Some(ty), None) => {
                let _ = writeln!(e.out, "  ret {} %v{}", ir_ty(ty), vs[0]);
            }
            (len, _, Some(slots)) if len == slots.len() => {
                for (index, (value, (offset, ty))) in vs.iter().zip(slots).enumerate() {
                    let _ = writeln!(
                        e.out,
                        "  %lat.ret.slot{region}_{index} = getelementptr inbounds i8, ptr %lat.ret, i64 {offset}"
                    );
                    if matches!(ty, LirTy::Struct { .. } | LirTy::Arr { .. }) {
                        let memcpy = e.need_intrinsic(
                            "llvm.memcpy.p0.p0.i64",
                            "void",
                            &["ptr", "ptr", "i64", "i1"],
                        );
                        let _ = writeln!(
                            e.out,
                            "  call void @{memcpy}(ptr %lat.ret.slot{region}_{index}, ptr %v{value}, i64 {}, i1 false)",
                            ty.size().unwrap_or(1)
                        );
                    } else {
                        let _ = writeln!(
                            e.out,
                            "  store {} %v{value}, ptr %lat.ret.slot{region}_{index}, align {}",
                            ir_ty(ty),
                            ty.align().unwrap_or(1).max(1)
                        );
                    }
                }
                let _ = writeln!(e.out, "  ret void");
            }
            _ => {
                e.fail("return values do not match the function's result layout");
            }
        },
        LirTerm::Jmp { target, .. } => {
            let _ = writeln!(e.out, "  br label %R{target}");
        }
        LirTerm::Br {
            cond,
            then_region,
            else_region,
            ..
        } => {
            let _ = writeln!(
                e.out,
                "  br i1 %v{cond}, label %R{then_region}, label %R{else_region}"
            );
        }
        LirTerm::PollPending(state) => {
            let _ = writeln!(e.out, "  ret i32 {state} ; poll pending");
        }
        LirTerm::Unreachable => {
            let _ = writeln!(e.out, "  unreachable");
        }
    }
}

fn entry_error(message: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::Backend, Span::dummy(), message).with_subcode("ENTRY_ABI")
}

/// The `main` wrapper a native target needs (§11.2).
///
/// C process arguments are strings, so the shim converts them to the entry's
/// declared scalar types before calling it. Integer and float arguments are
/// supported; pointers, aggregates and wider-than-64-bit integer parameters
/// are rejected rather than being replaced with zero. The C return value is
/// the entry's integer/bool result (converted to `i32`), or zero for unit.
/// Bad argument counts, malformed strings and out-of-range integers return 2.
fn main_shim(
    program: &LirProgram,
    symbol: &str,
    native_results: &BTreeMap<String, NativeResult>,
    result_tags: &Option<String>,
) -> Result<Option<String>, Diagnostic> {
    let (f, entry_symbol) = if let Some(f) = program.functions.iter().find(|f| f.name == "main") {
        let symbol = program
            .exports
            .entries
            .iter()
            .find(|export| export.name == f.name)
            .map(|export| export.symbol.clone())
            .unwrap_or_else(|| mangle(&f.name));
        (f, symbol)
    } else if let Some(export) = program.exports.entries.first() {
        let f = program
            .functions
            .iter()
            .find(|f| f.name == export.name || mangle(&f.name) == export.symbol)
            .ok_or_else(|| entry_error(format!("export `{}` has no LIR function", export.name)))?;
        (f, export.symbol.clone())
    } else if let Some(f) = program.functions.first() {
        (f, mangle(&f.name))
    } else {
        return Err(entry_error("native executable has no entry function"));
    };

    for (_, ty) in &f.params {
        match ty {
            LirTy::Int { bits: 8 | 16 | 32 | 64, .. } => {}
            LirTy::Bool => {}
            LirTy::Float { bits: 32 | 64 } => {}
            _ => {
                return Err(entry_error(format!(
                    "native entry `{}` has unsupported parameter type {ty:?}; use c-lib/c-shared for this signature",
                    f.name
                )))
            }
        }
    }
    let native_result = native_results.get(&f.name);
    if f.rets.len() > 1 {
        return Err(entry_error(format!(
            "native entry `{}` returns {} values; only void, one scalar result, or one Result result is supported",
            f.name,
            f.rets.len()
        )));
    }
    if native_result.is_some() {
        if !matches!(
            f.rets.as_slice(),
            [LirTy::Struct { name, .. }] if name == "Result"
        ) {
            return Err(entry_error(format!(
                "native entry `{}` has Result metadata for a non-Result return",
                f.name
            )));
        }
    } else if let Some(ty) = f.rets.first() {
        match ty {
            LirTy::Bool => {}
            LirTy::Int { bits: 8 | 16 | 32 | 64 | 128, .. } => {}
            _ => {
                return Err(entry_error(format!(
                    "native entry `{}` has unsupported result type {ty:?}; only void, bool, an integer, or a typed Result result can be returned by main",
                    f.name
                )))
            }
        }
    }

    let mut out = String::new();
    if !f.params.is_empty() {
        // These are the C library conversion routines used by the shim.  Keep
        // them as declarations in the same module so `llvm-ir` remains
        // self-contained and clang/llc can link the executable normally.
        let _ = writeln!(out, "declare i64 @strtoll(ptr, ptr, i32)");
        let _ = writeln!(out, "declare i64 @strtoull(ptr, ptr, i32)");
        let _ = writeln!(out, "declare double @strtod(ptr, ptr)");
        let _ = writeln!(out);
    }
    let _ = writeln!(out, "define i32 @{symbol}(i32 %lat.argc, ptr %lat.argv) {{");
    let _ = writeln!(out, "entry:");
    let _ = writeln!(
        out,
        "  %lat.argc.ok = icmp eq i32 %lat.argc, {}",
        f.params.len() + 1
    );
    let _ = writeln!(
        out,
        "  br i1 %lat.argc.ok, label %lat.invoke, label %lat.bad_args"
    );
    let _ = writeln!(out, "lat.invoke:");

    let mut call_args = Vec::new();
    for (index, (_, ty)) in f.params.iter().enumerate() {
        let function = match ty {
            LirTy::Int { signed: true, .. } => "strtoll",
            LirTy::Int { signed: false, .. } | LirTy::Bool => "strtoull",
            LirTy::Float { .. } => "strtod",
            _ => unreachable!("parameter types were checked above"),
        };
        let _ = writeln!(
            out,
            "  %lat.argv{index}.slot = getelementptr inbounds ptr, ptr %lat.argv, i64 {}",
            index + 1
        );
        let _ = writeln!(
            out,
            "  %lat.argv{index} = load ptr, ptr %lat.argv{index}.slot"
        );
        let _ = writeln!(out, "  %lat.end{index}.slot = alloca ptr, align 8");
        let _ = writeln!(out, "  store ptr null, ptr %lat.end{index}.slot, align 8");
        if function == "strtod" {
            let _ = writeln!(
                out,
                "  %lat.raw{index} = call double @strtod(ptr %lat.argv{index}, ptr %lat.end{index}.slot)"
            );
        } else {
            let _ = writeln!(
                out,
                "  %lat.raw{index} = call i64 @{function}(ptr %lat.argv{index}, ptr %lat.end{index}.slot, i32 10)"
            );
        }
        let _ = writeln!(
            out,
            "  %lat.end{index} = load ptr, ptr %lat.end{index}.slot"
        );
        let _ = writeln!(
            out,
            "  %lat.nonempty{index} = icmp ne ptr %lat.end{index}, %lat.argv{index}"
        );
        let _ = writeln!(out, "  %lat.tail{index} = load i8, ptr %lat.end{index}");
        let _ = writeln!(
            out,
            "  %lat.complete{index} = icmp eq i8 %lat.tail{index}, 0"
        );
        let _ = writeln!(
            out,
            "  %lat.valid{index} = and i1 %lat.nonempty{index}, %lat.complete{index}"
        );
        let mut accept = format!("%lat.valid{index}");

        // strtoll/strtoull do not report range errors through their return
        // value. Check the declared narrower widths explicitly. For unsigned
        // values also reject a leading minus sign, which strtoull otherwise
        // accepts with modular conversion.
        match ty {
            LirTy::Int { bits, signed: true } if *bits < 64 => {
                let min = -(1i128 << (*bits - 1));
                let max = (1i128 << (*bits - 1)) - 1;
                let _ = writeln!(
                    out,
                    "  %lat.low{index} = icmp sge i64 %lat.raw{index}, {min}"
                );
                let _ = writeln!(
                    out,
                    "  %lat.high{index} = icmp sle i64 %lat.raw{index}, {max}"
                );
                let _ = writeln!(
                    out,
                    "  %lat.range{index} = and i1 %lat.low{index}, %lat.high{index}"
                );
                let _ = writeln!(
                    out,
                    "  %lat.accept{index} = and i1 {accept}, %lat.range{index}"
                );
                accept = format!("%lat.accept{index}");
            }
            LirTy::Int {
                bits,
                signed: false,
            } => {
                let _ = writeln!(out, "  %lat.first{index} = load i8, ptr %lat.argv{index}");
                let _ = writeln!(
                    out,
                    "  %lat.not_negative{index} = icmp ne i8 %lat.first{index}, 45"
                );
                let _ = writeln!(
                    out,
                    "  %lat.accept{index}.sign = and i1 {accept}, %lat.not_negative{index}"
                );
                accept = format!("%lat.accept{index}.sign");
                if *bits < 64 {
                    let max = (1u128 << bits) - 1;
                    let _ = writeln!(
                        out,
                        "  %lat.high{index} = icmp ule i64 %lat.raw{index}, {max}"
                    );
                    let _ = writeln!(
                        out,
                        "  %lat.accept{index}.range = and i1 {accept}, %lat.high{index}"
                    );
                    accept = format!("%lat.accept{index}.range");
                }
            }
            LirTy::Bool => {
                let _ = writeln!(out, "  %lat.first{index} = load i8, ptr %lat.argv{index}");
                let _ = writeln!(
                    out,
                    "  %lat.not_negative{index} = icmp ne i8 %lat.first{index}, 45"
                );
                let _ = writeln!(
                    out,
                    "  %lat.accept{index}.sign = and i1 {accept}, %lat.not_negative{index}"
                );
                accept = format!("%lat.accept{index}.sign");
                let _ = writeln!(out, "  %lat.high{index} = icmp ule i64 %lat.raw{index}, 1");
                let _ = writeln!(
                    out,
                    "  %lat.accept{index}.range = and i1 {accept}, %lat.high{index}"
                );
                accept = format!("%lat.accept{index}.range");
            }
            _ => {}
        }
        let _ = writeln!(
            out,
            "  br i1 {accept}, label %lat.arg{index}.ok, label %lat.bad_args"
        );
        let _ = writeln!(out, "lat.arg{index}.ok:");
        let argument = match ty {
            LirTy::Int { bits, .. } if *bits < 64 => {
                let _ = writeln!(
                    out,
                    "  %lat.arg{index} = trunc i64 %lat.raw{index} to i{bits}"
                );
                format!("%lat.arg{index}")
            }
            LirTy::Int { bits: 64, .. } => format!("%lat.raw{index}"),
            LirTy::Bool => {
                let _ = writeln!(out, "  %lat.arg{index} = icmp ne i64 %lat.raw{index}, 0");
                format!("%lat.arg{index}")
            }
            LirTy::Float { bits: 32 } => {
                let _ = writeln!(
                    out,
                    "  %lat.arg{index} = fptrunc double %lat.raw{index} to float"
                );
                format!("%lat.arg{index}")
            }
            LirTy::Float { bits: 64 } => format!("%lat.raw{index}"),
            _ => unreachable!("parameter types were checked above"),
        };
        call_args.push(format!("{} {argument}", ir_ty(ty)));
    }

    if let Some(native) = native_result {
        let ok_tag = result_tags
            .as_ref()
            .ok_or_else(|| entry_error("native Result entry has no interned success tag"))?;
        if program
            .exports
            .entries
            .iter()
            .any(|export| export.name == f.name)
        {
            return Err(entry_error(
                "native `main` with a Result return cannot also be a C export",
            ));
        }
        let _ = writeln!(
            out,
            "  %lat.result = alloca i8, i64 {}, align {}",
            native.size, native.align
        );
        let mut result_args = vec!["ptr %lat.result".to_string()];
        result_args.extend(call_args.iter().cloned());
        let _ = writeln!(
            out,
            "  call void @{entry_symbol}({}), !lat.entry !0",
            result_args.join(", ")
        );
        let _ = writeln!(
            out,
            "  %lat.result.tag.addr = getelementptr inbounds i8, ptr %lat.result, i64 0"
        );
        let _ = writeln!(
            out,
            "  %lat.result.tag = load ptr, ptr %lat.result.tag.addr, align 8"
        );
        let _ = writeln!(
            out,
            "  %lat.result.is_ok = icmp eq ptr %lat.result.tag, {ok_tag}"
        );
        let _ = writeln!(
            out,
            "  br i1 %lat.result.is_ok, label %lat.result.ok, label %lat.result.err"
        );
        let _ = writeln!(out, "lat.result.ok:");
        let _ = writeln!(out, "  ret i32 0");
        let _ = writeln!(out, "lat.result.err:");
        if let Some(error_ty) = &native.error_ty {
            let _ = writeln!(
                out,
                "  %lat.error.addr = getelementptr inbounds i8, ptr %lat.result, i64 {}",
                native.error_offset
            );
            let _ = writeln!(
                out,
                "  %lat.error = load {}, ptr %lat.error.addr, align {}",
                ir_ty(error_ty),
                error_ty.align().unwrap_or(1).max(1)
            );
            let conversion = match error_ty {
                LirTy::Int { bits: 32, .. } => None,
                LirTy::Int { bits, .. } if *bits > 32 => {
                    Some(format!("trunc {} %lat.error to i32", ir_ty(error_ty)))
                }
                LirTy::Int { bits, signed } => Some(format!(
                    "{} i{} %lat.error to i32",
                    if *signed { "sext" } else { "zext" },
                    bits
                )),
                LirTy::Bool => Some("zext i1 %lat.error to i32".to_string()),
                _ => unreachable!("Result metadata only contains scalar errors"),
            };
            if let Some(conversion) = conversion {
                let _ = writeln!(out, "  %lat.exit = {conversion}");
                let _ = writeln!(out, "  ret i32 %lat.exit");
            } else {
                let _ = writeln!(out, "  ret i32 %lat.error");
            }
        } else {
            let _ = writeln!(out, "  ret i32 1");
        }
    } else {
        let args = call_args.join(", ");
        let call = if f.rets.is_empty() {
            format!("call void @{entry_symbol}({args})")
        } else {
            format!(
                "%lat.ret = call {} @{entry_symbol}({args})",
                ir_ty(&f.rets[0])
            )
        };
        let _ = writeln!(out, "  {call}, !lat.entry !0");
        if f.rets.is_empty() {
            let _ = writeln!(out, "  ret i32 0");
        } else {
            let conversion = match &f.rets[0] {
                LirTy::Int { bits: 32, .. } => None,
                LirTy::Int { bits, .. } if *bits > 32 => {
                    Some(format!("trunc {} %lat.ret to i32", ir_ty(&f.rets[0])))
                }
                LirTy::Int { bits, signed } => Some(format!(
                    "{} i{} %lat.ret to i32",
                    if *signed { "sext" } else { "zext" },
                    bits
                )),
                LirTy::Bool => Some("zext i1 %lat.ret to i32".to_string()),
                _ => unreachable!("result types were checked above"),
            };
            if let Some(conversion) = conversion {
                let _ = writeln!(out, "  %lat.exit = {conversion}");
                let _ = writeln!(out, "  ret i32 %lat.exit");
            } else {
                let _ = writeln!(out, "  ret i32 %lat.ret");
            }
        }
    }
    let _ = writeln!(out, "lat.bad_args:");
    let _ = writeln!(out, "  ret i32 2");
    let _ = writeln!(out, "}}");
    let _ = writeln!(out);
    let _ = writeln!(out, "!0 = !{{!\"lat.entry: {entry_symbol}\"}}");
    Ok(Some(out))
}

/// The outgoing edges of a terminator: `(target, arguments)`.
fn edges(term: &LirTerm) -> Vec<(u32, Vec<u32>)> {
    match term {
        LirTerm::Br {
            then_region,
            then_args,
            else_region,
            else_args,
            ..
        } => vec![
            (*then_region, then_args.clone()),
            (*else_region, else_args.clone()),
        ],
        LirTerm::Jmp { target, args } => vec![(*target, args.clone())],
        _ => Vec::new(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::verify::verify_ir;
    use lattice_ast::Hash;
    use lattice_lir::lir::{LirField, LirRegion};

    fn emit_for_test(program: &LirProgram, opts: &EmitOptions) -> String {
        super::emit_module(program, opts).expect("test emission")
    }

    fn ty() -> LirTy {
        LirTy::int(64, true)
    }

    fn program(instrs: Vec<LirInstr>, results: Vec<Option<u32>>, term: LirTerm) -> LirProgram {
        LirProgram {
            binds: Default::default(),
            functions: vec![LirFn {
                name: "main".into(),
                core_hash: Hash::zero(),
                hash: Hash::zero(),
                params: vec![(0, ty())],
                rets: vec![ty()],
                entry: 0,
                regions: vec![LirRegion {
                    id: 0,
                    label: "entry".into(),
                    params: Vec::new(),
                    instrs,
                    results,
                    term,
                }],
                calls: Vec::new(),
            }],
            exports: Default::default(),
            layouts: Default::default(),
            aggregates: Default::default(),
        }
    }

    #[test]
    fn a_function_is_emitted_with_its_blocks() {
        let p = program(
            vec![LirInstr::Const(lattice_ast::core::LitVal::Int(1), ty())],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("define i64 @lat_main(i64 %v0)"));
        assert!(ir.contains("R0:"));
        assert!(ir.contains("ret i64 %v1"));
        assert!(ir.contains("lir_hash"));
    }

    #[test]
    fn checked_arithmetic_lowers_to_the_plain_operation() {
        let p = program(
            vec![LirInstr::Bin {
                op: "addChecked".into(),
                lhs: 0,
                rhs: 0,
                ty: ty(),
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("add i64 %v0, %v0"));
        assert!(!ir.contains("llvm.sadd.with.overflow"));
        assert!(!ir.contains("br i1"), "no overflow branch is generated");
    }

    #[test]
    fn undischarged_arithmetic_has_an_explicit_runtime_trap() {
        let p = program(
            vec![LirInstr::Bin {
                op: "addTrap".into(),
                lhs: 0,
                rhs: 0,
                ty: LirTy::u64(),
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("call i64 @lat_trap_add_64_u"), "{ir}");
        assert!(ir.contains("llvm.uadd.with.overflow.i64"), "{ir}");
        assert!(ir.contains("call void @llvm.trap()"), "{ir}");
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn sub_and_mul_trap_helpers_use_the_matching_intrinsics() {
        for (op, helper, intrinsic) in [
            (
                "subTrap",
                "lat_trap_sub_64_u",
                "llvm.usub.with.overflow.i64",
            ),
            (
                "mulTrap",
                "lat_trap_mul_64_u",
                "llvm.umul.with.overflow.i64",
            ),
        ] {
            let p = program(
                vec![LirInstr::Bin {
                    op: op.into(),
                    lhs: 0,
                    rhs: 0,
                    ty: LirTy::u64(),
                }],
                vec![Some(1)],
                LirTerm::Ret(vec![1], Vec::new()),
            );
            let ir = emit_for_test(&p, &EmitOptions::default());
            assert!(ir.contains(helper), "{ir}");
            assert!(ir.contains(intrinsic), "{ir}");
            assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
        }
    }

    #[test]
    fn negated_trap_computes_zero_minus_the_operand() {
        let p = program(
            vec![LirInstr::Un {
                op: "negTrap".into(),
                operand: 0,
                ty: ty(),
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(
            ir.contains("llvm.ssub.with.overflow.i64(i64 0, i64 %a)"),
            "{ir}"
        );
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn allocations_are_64_byte_aligned() {
        let p = program(
            vec![LirInstr::Alloca {
                ty: LirTy::Arr {
                    elem: Box::new(LirTy::int(8, false)),
                    len: 16,
                },
                align: 64,
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("alloca i8, i64 16, align 64"));
    }

    /// A constructor whose declared type is a *reference* to the aggregate —
    /// which is what erasure keeps when the temporary is taken by `&` — still
    /// stores its fields at their layout offsets, so its block has to be as
    /// large as the aggregate, not as large as a pointer. It was not: the second
    /// field was written one word past the end of an 8-byte block. That is UB,
    /// and `-O2` folded the answer of the derived-`cmp` fixture to `poison`
    /// (DEVIATIONS D-94); `-O0` only survived because the extra stack word
    /// happened to be there.
    #[test]
    fn an_aggregate_block_covers_every_field_it_stores() {
        let mut p = program(
            vec![
                LirInstr::Const(lattice_ast::core::LitVal::Int(1), ty()),
                LirInstr::Const(lattice_ast::core::LitVal::Int(2), ty()),
                LirInstr::Construct {
                    ty: LirTy::Ptr {
                        to: Box::new(ty()),
                        mutable: false,
                    },
                    variant: None,
                    nargs: 2,
                    args: vec![0, 1],
                    fields: vec![
                        LirField {
                            offset: 0,
                            ty: ty(),
                        },
                        LirField {
                            offset: 8,
                            ty: ty(),
                        },
                    ],
                },
            ],
            vec![None, None, Some(2)],
            LirTerm::Ret(vec![2], Vec::new()),
        );
        p.functions[0].regions[0].label = "construct".into();
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(
            ir.contains("alloca i8, i64 16, align 64 ; nargs 2"),
            "the block must cover the field at offset 8:\n{ir}"
        );
    }

    /// An aggregate stored into another aggregate (an enum payload is the
    /// shape that bit: `Some(P { … })` returned from a helper) escapes the
    /// constructing frame, so its block cannot be an alloca there — the
    /// pointer dangles after `ret`, and `-O2` folds the payload load to
    /// poison while `-O0` keeps the dead frame's bytes. The escaping block
    /// is heap-allocated; a purely local one stays on the stack.
    #[test]
    fn an_escaping_construct_is_heap_allocated_not_stack() {
        let field = |ty: LirTy| LirField { offset: 0, ty };
        let escaping = program(
            vec![
                LirInstr::Const(lattice_ast::core::LitVal::Int(7), ty()),
                LirInstr::Construct {
                    ty: ty(),
                    variant: None,
                    nargs: 1,
                    args: vec![1],
                    fields: vec![field(ty())],
                },
                LirInstr::Construct {
                    ty: ty(),
                    variant: None,
                    nargs: 1,
                    args: vec![2],
                    fields: vec![field(ty())],
                },
            ],
            vec![Some(1), Some(2), Some(3)],
            LirTerm::Ret(vec![0], Vec::new()),
        );
        let ir = emit_for_test(&escaping, &EmitOptions::default());
        assert!(
            ir.contains("call ptr @lat_alloc(i64 8)"),
            "the stored-inner aggregate must come from lat_alloc:\n{ir}"
        );
        assert!(
            ir.contains("alloca i8, i64 8, align 64 ; nargs 1"),
            "the outer aggregate stays a stack block:\n{ir}"
        );
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));

        // Control: the same inner construct, never stored anywhere, is a
        // frame-local temporary and stays stack-allocated.
        let local = program(
            vec![
                LirInstr::Const(lattice_ast::core::LitVal::Int(7), ty()),
                LirInstr::Construct {
                    ty: ty(),
                    variant: None,
                    nargs: 1,
                    args: vec![1],
                    fields: vec![field(ty())],
                },
                LirInstr::Construct {
                    ty: ty(),
                    variant: None,
                    nargs: 1,
                    args: vec![1],
                    fields: vec![field(ty())],
                },
            ],
            vec![Some(1), Some(2), Some(3)],
            LirTerm::Ret(vec![0], Vec::new()),
        );
        let ir = emit_for_test(&local, &EmitOptions::default());
        assert!(
            !ir.contains("lat_alloc(i64"),
            "a frame-local aggregate must not heap-allocate:\n{ir}"
        );
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn void_stores_have_distinct_temporary_names() {
        let mut p = program(
            vec![
                LirInstr::Const(lattice_ast::core::LitVal::Int(0), ty()),
                LirInstr::Const(lattice_ast::core::LitVal::Int(1), ty()),
                LirInstr::Store {
                    ptr: 0,
                    index: 1,
                    value: 2,
                    ty: ty(),
                },
                LirInstr::Store {
                    ptr: 0,
                    index: 1,
                    value: 2,
                    ty: ty(),
                },
            ],
            vec![Some(1), Some(2), None, None],
            LirTerm::Ret(Vec::new(), Vec::new()),
        );
        p.functions[0].params[0].1 = LirTy::Ptr {
            to: Box::new(ty()),
            mutable: true,
        };
        p.functions[0].rets.clear();
        let ir = emit_for_test(&p, &EmitOptions::default());
        let offsets: Vec<&str> = ir
            .lines()
            .filter(|line| line.contains("%soff") && line.contains(" = mul i64"))
            .collect();
        assert_eq!(offsets.len(), 2, "{ir}");
        assert_ne!(offsets[0], offsets[1], "{ir}");
        let addresses: Vec<&str> = ir
            .lines()
            .filter(|line| line.contains("%saddr") && line.contains("getelementptr"))
            .collect();
        assert_eq!(addresses.len(), 2, "{ir}");
        assert_ne!(addresses[0], addresses[1], "{ir}");
    }

    #[test]
    fn float_ops_use_intrinsics_with_nan_propagation() {
        let ft = LirTy::Float { bits: 64 };
        let p = program(
            vec![
                LirInstr::Bin {
                    op: "fmin".into(),
                    lhs: 0,
                    rhs: 0,
                    ty: ft.clone(),
                },
                LirInstr::Un {
                    op: "fsqrt".into(),
                    operand: 0,
                    ty: ft.clone(),
                },
            ],
            vec![Some(1), Some(2)],
            LirTerm::Ret(vec![2], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(
            ir.contains("llvm.minimum.f64"),
            "fallback to minnum would drop NaN"
        );
        assert!(ir.contains("declare double @llvm.minimum.f64(double, double)"));
        assert!(ir.contains("llvm.sqrt.f64"));
    }

    #[test]
    fn fma_and_rounding_ops_preserve_their_operand_arity() {
        let ft = LirTy::Float { bits: 64 };
        let mut p = program(
            vec![
                LirInstr::Tern {
                    op: "ffma".into(),
                    lhs: 0,
                    rhs: 1,
                    addend: 2,
                    ty: ft.clone(),
                },
                LirInstr::Un {
                    op: "ffloor".into(),
                    operand: 2,
                    ty: ft.clone(),
                },
                LirInstr::Un {
                    op: "fceil".into(),
                    operand: 2,
                    ty: ft.clone(),
                },
                LirInstr::Un {
                    op: "ftrunc".into(),
                    operand: 2,
                    ty: ft.clone(),
                },
            ],
            vec![Some(3), Some(4), Some(5), Some(6)],
            LirTerm::Ret(vec![6], Vec::new()),
        );
        p.functions[0].params = vec![(0, ft.clone()), (1, ft.clone()), (2, ft.clone())];
        p.functions[0].rets = vec![ft];
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(
            ir.contains("declare double @llvm.fma.f64(double, double, double)"),
            "{ir}"
        );
        assert!(
            ir.contains("@llvm.fma.f64(double %v0, double %v1, double %v2)"),
            "{ir}"
        );
        for intrinsic in ["llvm.floor", "llvm.ceil", "llvm.trunc"] {
            assert!(ir.contains(intrinsic), "missing {intrinsic}: {ir}");
        }
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));

        let mut invalid = p;
        invalid.functions[0].regions[0].instrs = vec![LirInstr::Bin {
            op: "ffloor".into(),
            lhs: 0,
            rhs: 1,
            ty: LirTy::Float { bits: 64 },
        }];
        invalid.functions[0].regions[0].results = vec![Some(3)];
        invalid.functions[0].regions[0].term = LirTerm::Ret(vec![3], Vec::new());
        let error = emit_module(&invalid, &EmitOptions::default())
            .expect_err("a unary rounding operation must not use Bin with a fictitious RHS");
        assert!(
            error.message.contains("unsupported float op `ffloor`"),
            "{error}"
        );
    }

    #[test]
    fn intrinsic_declarations_are_global_and_deduplicated() {
        let ft = LirTy::Float { bits: 64 };
        let mut p = program(
            vec![LirInstr::Un {
                op: "fsqrt".into(),
                operand: 0,
                ty: ft.clone(),
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        p.functions[0].params[0].1 = ft.clone();
        p.functions[0].rets = vec![ft];
        let mut second = p.functions[0].clone();
        second.name = "other".into();
        p.functions.push(second);
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert_eq!(
            ir.matches("declare double @llvm.sqrt.f64(double)").count(),
            1
        );
        assert!(ir.rfind("declare ").unwrap() > ir.rfind('}').unwrap());
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn unsigned_casts_and_division_use_unsigned_llvm_operations() {
        let unsigned = LirTy::int(64, false);
        let ft = LirTy::Float { bits: 64 };
        let p = program(
            vec![
                LirInstr::Cast {
                    from: unsigned.clone(),
                    to: ft.clone(),
                    value: 0,
                },
                LirInstr::Cast {
                    from: ft,
                    to: unsigned.clone(),
                    value: 1,
                },
                LirInstr::Bin {
                    op: "div".into(),
                    lhs: 0,
                    rhs: 0,
                    ty: unsigned.clone(),
                },
                LirInstr::Bin {
                    op: "mod".into(),
                    lhs: 0,
                    rhs: 0,
                    ty: unsigned.clone(),
                },
            ],
            vec![Some(1), Some(2), Some(3), Some(4)],
            LirTerm::Ret(vec![4], Vec::new()),
        );
        let mut p = p;
        p.functions[0].params[0].1 = unsigned.clone();
        p.functions[0].rets = vec![unsigned];
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("uitofp i64 %v0 to double"));
        assert!(ir.contains("llvm.fptoui.sat.i64.f64"));
        assert!(ir.contains("udiv i64 %v0, %v0"));
        assert!(ir.contains("urem i64 %v0, %v0"));
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn signed_remainder_is_defined_for_minus_one() {
        let p = program(
            vec![LirInstr::Bin {
                op: "mod".into(),
                lhs: 0,
                rhs: 0,
                ty: ty(),
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("srem i64 %v0, %v1_den"));
        assert!(ir.contains("select i1 %v1_neg1, i64 1, i64 %v0"));
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn literal_bits_preserve_signed_zero_and_integer_width() {
        let ft = LirTy::Float { bits: 64 };
        let p = program(
            vec![
                LirInstr::Const(lattice_ast::core::LitVal::Float(-0.0), ft.clone()),
                LirInstr::Const(lattice_ast::core::LitVal::Int(-1), LirTy::int(8, true)),
            ],
            vec![Some(1), Some(2)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let mut p = p;
        p.functions[0].rets = vec![ft];
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("bitcast i64 -9223372036854775808 to double"));
        assert!(ir.contains("add i8 -1, 0"));
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn float_to_int_casts_saturate() {
        let p = program(
            vec![LirInstr::Cast {
                from: LirTy::Float { bits: 64 },
                to: LirTy::int(32, true),
                value: 0,
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("llvm.fptosi.sat.i32.f64"));
    }

    #[test]
    fn zeroize_is_a_real_memset() {
        let p = program(
            vec![LirInstr::Zeroize(0)],
            vec![None],
            LirTerm::Ret(vec![], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("llvm.memset.p0.i64"));
        assert!(ir.contains(", i8 0,"));
    }

    #[test]
    fn fast_fp_mode_annotates_the_function() {
        let p = program(vec![], vec![], LirTerm::Ret(vec![0], Vec::new()));
        let strict = emit_for_test(&p, &EmitOptions::default());
        let fast = emit_for_test(
            &p,
            &EmitOptions {
                strict_fp: false,
                ..EmitOptions::default()
            },
        );
        assert!(!strict.contains("attributes #0"));
        assert!(fast.contains("\"fp-contract\"=\"fast\""));
        assert!(fast.contains("define i64 @lat_main(i64 %v0) #0"));
        assert!(!fast.contains("define fast "));
    }

    #[test]
    fn emission_is_deterministic() {
        let p = program(
            vec![LirInstr::Bin {
                op: "mulWrap".into(),
                lhs: 0,
                rhs: 0,
                ty: ty(),
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        assert_eq!(
            emit_for_test(&p, &EmitOptions::default()),
            emit_for_test(&p, &EmitOptions::default())
        );
    }
    #[test]
    fn native_main_passes_process_arguments_to_the_entry() {
        let p = program(
            vec![LirInstr::Const(lattice_ast::core::LitVal::Int(1), ty())],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let opts = EmitOptions {
            emit_main: true,
            ..EmitOptions::default()
        };
        let ir = emit_for_test(&p, &opts);
        assert!(
            ir.contains("define i32 @main(i32 %lat.argc, ptr %lat.argv)"),
            "{ir}"
        );
        assert!(ir.contains("call i64 @strtoll"), "{ir}");
        assert!(ir.contains("call i64 @lat_main(i64 %lat.raw0)"), "{ir}");
        assert!(
            ir.contains("ret i32 2"),
            "bad arguments must have a defined exit"
        );
        assert!(
            crate::verify::verify_ir(&ir).is_ok(),
            "{:?}",
            crate::verify::verify_ir(&ir)
        );
    }

    #[test]
    fn native_main_rejects_an_unsupported_parameter_type() {
        let mut p = program(Vec::new(), Vec::new(), LirTerm::Ret(Vec::new(), Vec::new()));
        p.functions[0].params = vec![(
            0,
            LirTy::Ptr {
                to: Box::new(ty()),
                mutable: false,
            },
        )];
        let opts = EmitOptions {
            emit_main: true,
            ..EmitOptions::default()
        };
        let error = super::emit_module(&p, &opts).expect_err("pointer native entry");
        assert_eq!(error.code.code(), "E5005");
        assert!(
            error.message.contains("unsupported parameter type"),
            "{error}"
        );
    }

    #[test]
    fn native_main_propagates_an_integer_result() {
        let mut p = program(
            vec![LirInstr::Const(lattice_ast::core::LitVal::Int(42), ty())],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        p.functions[0].params.clear();
        let opts = EmitOptions {
            emit_main: true,
            ..EmitOptions::default()
        };
        let ir = emit_for_test(&p, &opts);
        assert!(ir.contains("%lat.ret = call i64 @lat_main()"), "{ir}");
        assert!(ir.contains("trunc i64 %lat.ret to i32"), "{ir}");
        assert!(ir.contains("ret i32 %lat.exit"), "{ir}");
        assert!(ir.contains("!0 = !{!\"lat.entry: lat_main\"}"), "{ir}");
    }

    #[test]
    fn a_void_entry_is_still_called_as_void() {
        let mut p = program(Vec::new(), Vec::new(), LirTerm::Ret(Vec::new(), Vec::new()));
        p.functions[0].rets.clear();
        p.functions[0].params.clear();
        let opts = EmitOptions {
            emit_main: true,
            ..EmitOptions::default()
        };
        let ir = emit_for_test(&p, &opts);
        assert!(ir.contains("call void @lat_main()"), "{ir}");
        assert!(ir.contains("!0 = !{!\"lat.entry: lat_main\"}"), "{ir}");
    }

    #[test]
    fn midpoint_and_min_max_use_their_signedness_and_formula() {
        let signed = LirTy::int(8, true);
        let p = program(
            vec![LirInstr::Bin {
                op: "mid".into(),
                lhs: 0,
                rhs: 0,
                ty: signed.clone(),
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("ashr i8"), "{ir}");
        assert!(ir.contains(" xor i8 "), "{ir}");
        assert!(!ir.contains("llvm.smin"), "{ir}");

        let unsigned = LirTy::int(8, false);
        let mut p = program(
            vec![LirInstr::Bin {
                op: "min".into(),
                lhs: 0,
                rhs: 0,
                ty: unsigned,
            }],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        p.functions[0].params[0].1 = LirTy::int(8, false);
        p.functions[0].rets = vec![LirTy::int(8, false)];
        let ir = emit_for_test(&p, &EmitOptions::default());
        assert!(ir.contains("icmp ult i8"), "{ir}");
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }

    #[test]
    fn exports_change_the_definition_and_native_call_symbol() {
        let mut p = program(
            vec![LirInstr::Const(lattice_ast::core::LitVal::Int(42), ty())],
            vec![Some(1)],
            LirTerm::Ret(vec![1], Vec::new()),
        );
        p.exports.entries.push(lattice_lir::exports::ExportEntry {
            name: "main".into(),
            symbol: "answer".into(),
            params: vec![ty()],
            rets: vec![ty()],
            hash: Hash::zero().hex,
        });
        let ir = emit_for_test(
            &p,
            &EmitOptions {
                emit_main: true,
                ..EmitOptions::default()
            },
        );
        assert!(ir.contains("define i64 @answer("), "{ir}");
        assert!(ir.contains("call i64 @answer("), "{ir}");
        assert!(!ir.contains("define i64 @lat_main("), "{ir}");
        assert!(verify_ir(&ir).is_ok(), "{:?}", verify_ir(&ir));
    }
}
