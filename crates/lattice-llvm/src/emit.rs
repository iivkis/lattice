//! LIR → LLVM IR, opaque pointers (§11.2).
//!
//! Aggregates are memory objects behind `ptr`: the emitter never invents an
//! aggregate SSA type, so `repr("C")` layout is carried by the byte offsets in
//! `getelementptr`, exactly as the layout module computed them.

use lattice_ast::core::{Decay, FloatTy};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::Span;
use lattice_lir::exports::CStruct;
use lattice_lir::lir::{
    multi_return_layout, reduction_plan, FfiParamMode, LirFn, LirInstr, LirProgram, LirTerm, LirTy,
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
}

impl Default for EmitOptions {
    fn default() -> Self {
        EmitOptions {
            triple: None,
            strict_fp: true,
            emit_main: false,
            native_results: BTreeMap::new(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum TrapHelperOp {
    Add,
    Sub,
    Mul,
    Neg,
    Div,
}

impl TrapHelperOp {
    fn name(self) -> &'static str {
        match self {
            TrapHelperOp::Add => "add",
            TrapHelperOp::Sub => "sub",
            TrapHelperOp::Mul => "mul",
            TrapHelperOp::Neg => "neg",
            TrapHelperOp::Div => "div",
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
    /// Segmented (poll) functions and every spawnable target, keyed by name
    /// and `#hash` spellings (D-104 native poll protocol). A plain call to a
    /// poll function runs it through `lat_run_poll`; a nursery spawn hands
    /// its tick to the scheduler. Non-poll spawn targets are keyed too, with
    /// `is_poll = false` (their tick is a generated adapter).
    poll_sigs: std::collections::BTreeMap<String, PollSig>,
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
}

/// The hosted runtime's allocation header (`lat_alloc_len`) is 64 bytes and sits
/// immediately before the payload.  A literal gets the same header, with the
/// `LATS` magic instead of `LATT`, so `len` reads a static string exactly like
/// an allocated one and `lat_free` can tell that the object is not owned.
const LIT_HEADER_BYTES: usize = 64;
const LIT_STATIC_MAGIC: u64 = 0x4c41_5453;

/// The `float`/`double` → `bfloat` narrowing libcalls, defined in the module
/// (hidden linkage, kept by `llvm.used`) whenever the IR mentions `bfloat`.
/// Hidden rather than internal so that C compiled by clang in the same link
/// — the conformance harness, any runtime glue — can bind its own bf16
/// conversions to the same definition, while the symbol still never reaches
/// a shared object's dynamic table.
///
/// On a target without native bf16 (x86-64 without AVX512-BF16, RISC-V
/// without Zvfbfmin) LLVM legalises every bf16 operation to widen-to-`f32`,
/// operate, then call `__truncsfbf2` — a symbol several compiler-runtimes
/// simply do not ship yet, which turned a correct module into an
/// "undefined symbol" at link time (D-13). The narrowing itself is nine
/// integer instructions: add the round-to-nearest-even bias to the `f32`
/// bit pattern and take the top half, with NaNs canonicalised to a quiet
/// NaN of the same sign and infinities falling out of the carry into the
/// exponent. Defining it here makes the answer independent of which
/// compiler-rt the host happens to link; on a target with native bf16 the
/// backend never calls it and the body is dead weight of a few bytes.
const BF16_NARROWING_LIBCALLS: &str = r#"
define hidden bfloat @__truncsfbf2(float %f) {
entry:
  %bits = bitcast float %f to i32
  %exp = lshr i32 %bits, 23
  %exp8 = and i32 %exp, 255
  %frac = and i32 %bits, 8388607
  %hasfrac = icmp ne i32 %frac, 0
  %isnan = and i1 %hasfrac, true
  %expall = icmp eq i32 %exp8, 255
  %isnan2 = and i1 %expall, %hasfrac
  %sign16 = and i32 %bits, -2147483648
  %signshift = lshr i32 %sign16, 16
  %nan16 = or i32 %signshift, 32704
  %lsb = lshr i32 %bits, 16
  %lsb1 = and i32 %lsb, 1
  %bias = add i32 %lsb1, 32767
  %rounded = add i32 %bits, %bias
  %shifted = lshr i32 %rounded, 16
  %normal = and i32 %shifted, 65535
  %result = select i1 %isnan2, i32 %nan16, i32 %normal
  %r16 = trunc i32 %result to i16
  %rbf = bitcast i16 %r16 to bfloat
  ret bfloat %rbf
}

define hidden bfloat @__truncdfbf2(double %d) {
entry:
  %f = fptrunc double %d to float
  %r = call bfloat @__truncsfbf2(float %f)
  ret bfloat %r
}

@llvm.used = appending global [2 x ptr] [ptr @__truncsfbf2, ptr @__truncdfbf2], section "llvm.used"
"#;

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
        LirTy::Float { kind } => match kind {
            FloatTy::F16 => "half".into(),
            FloatTy::BF16 => "bfloat".into(),
            FloatTy::F32 => "float".into(),
            FloatTy::F64 => "double".into(),
        },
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
        LirTy::Float { kind } => match kind {
            FloatTy::F16 => "half".into(),
            FloatTy::BF16 => "bfloat".into(),
            FloatTy::F32 => "float".into(),
            FloatTy::F64 => "double".into(),
        },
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
        if op == TrapHelperOp::Div {
            // `MIN / -1` is the one overflowing signed division, and
            // there is no `sdiv.with.overflow` intrinsic: test for it
            // directly. A zero divisor never reaches here — DivZero
            // obligations are contractual and decided statically
            // (D-58 audit, 2026-12-30).
            let trap = e.need_intrinsic("llvm.trap", "void", &[]);
            let min = -(1i128 << (bits - 1));
            let _ = writeln!(e.out, "define {it} @{name}({it} %a, {it} %b) {{");
            let _ = writeln!(e.out, "entry:");
            let _ = writeln!(e.out, "  %neg1 = icmp eq {it} %b, -1");
            let _ = writeln!(e.out, "  %ismin = icmp eq {it} %a, {min}");
            let _ = writeln!(e.out, "  %ovf = and i1 %neg1, %ismin");
            let _ = writeln!(e.out, "  br i1 %ovf, label %trap, label %ok");
            let _ = writeln!(e.out, "trap:");
            let _ = writeln!(e.out, "  call void @{trap}()");
            let _ = writeln!(e.out, "  unreachable");
            let _ = writeln!(e.out, "ok:");
            let _ = writeln!(e.out, "  %q = sdiv {it} %a, %b");
            let _ = writeln!(e.out, "  ret {it} %q");
            let _ = writeln!(e.out, "}}\n");
            continue;
        }
        let prefix = if signed { "s" } else { "u" };
        let operation = match op {
            TrapHelperOp::Add => "add",
            TrapHelperOp::Sub | TrapHelperOp::Neg => "sub",
            TrapHelperOp::Mul => "mul",
            TrapHelperOp::Div => "div",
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
/// Whether a value of this type is one LLVM passes as a single first-class
/// value, so an indirect call can name its parameter list directly.
fn first_class(t: &LirTy) -> bool {
    matches!(
        t,
        LirTy::Bool
            | LirTy::Int { .. }
            | LirTy::Float { .. }
            | LirTy::Ptr { .. }
            | LirTy::Slice { .. }
    )
}

/// The native proof obligation of D-93 (b). A `FnPtr` type carries its result
/// type and nothing about its parameters, so an indirect call's signature is
/// not in the word. The native backend therefore takes it from the call sites
/// and demands that **every** function whose address is taken agrees with
/// **every** such call site (a word can flow anywhere, so agreement must be
/// global, not per use). A program that does not satisfy this is refused here,
/// before any IR is written, rather than compiled into an unchecked call.
fn check_fn_values(program: &LirProgram) -> Result<(), Diagnostic> {
    let refuse = |message: String| {
        Diagnostic::new(ErrorCode::Erasure, Span::dummy(), message).with_subcode("FNPTR_SIGNATURE")
    };
    let mut targets: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    let mut arg_sigs: Vec<(Vec<LirTy>, Vec<LirTy>)> = Vec::new();
    for f in &program.functions {
        for r in &f.regions {
            for ins in &r.instrs {
                match ins {
                    LirInstr::FnAddr { symbol, .. } => {
                        targets.insert(symbol.as_str());
                    }
                    LirInstr::CallValue { args, rets, .. } => {
                        let arg_tys: Vec<LirTy> = args.iter().map(|(_, t)| t.clone()).collect();
                        if !arg_sigs.iter().any(|(a, r)| *a == arg_tys && r == rets) {
                            arg_sigs.push((arg_tys, rets.clone()));
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    // No indirect call: a function whose address is taken is just a word, and
    // nothing can read it, so there is no signature to agree on.
    if arg_sigs.is_empty() {
        return Ok(());
    }
    if targets.is_empty() {
        return Err(refuse(
            "a call through a `FnPtr` value has no function whose address is taken in this \
             program, so the callee of the call cannot be determined (D-93)"
                .into(),
        ));
    }
    for (args, rets) in &arg_sigs {
        if !args.iter().all(first_class) || !rets.iter().all(first_class) || rets.len() > 1 {
            return Err(refuse(
                "a call through a `FnPtr` value passes or returns a value that is not a single \
                 machine value (aggregates and units have no native indirect form yet, D-93)"
                    .into(),
            ));
        }
    }
    for name in &targets {
        let Some(f) = program.functions.iter().find(|f| f.name == *name) else {
            return Err(refuse(format!(
                "the address of `{name}` is taken but no such function is compiled (D-93)"
            )));
        };
        if f.is_poll {
            return Err(refuse(format!(
                "`{name}` is a segmented function; its address cannot be called natively yet (D-93)"
            )));
        }
        let params: Vec<LirTy> = f.params.iter().map(|(_, t)| t.clone()).collect();
        for (args, rets) in &arg_sigs {
            if *args != params || *rets != f.rets {
                return Err(refuse(format!(
                    "`{name}` is passed as a value, but a call through a value in this program \
                     has the signature ({}) -> ({}), which it does not have; the native call \
                     would be undefined behaviour (D-93)",
                    args.iter().map(ir_ty).collect::<Vec<_>>().join(", "),
                    rets.iter().map(ir_ty).collect::<Vec<_>>().join(", "),
                )));
            }
        }
    }
    Ok(())
}

pub fn emit_module(program: &LirProgram, opts: &EmitOptions) -> Result<String, Diagnostic> {
    check_fn_values(program)?;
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
    let mut poll_sigs: std::collections::BTreeMap<String, PollSig> =
        std::collections::BTreeMap::new();
    for f in &program.functions {
        let sig = PollSig {
            tick: format!("latpoll_{}", mangle(&f.name)),
            is_poll: f.is_poll,
            state_size: poll_state_size(f),
            out_size: multi_return_layout(&f.rets).map_or(8, |(size, _)| size),
            yielded_size: poll_yielded_size(f).unwrap_or(8),
        };
        poll_sigs.insert(f.name.clone(), sig.clone());
        poll_sigs.insert(format!("#{}", f.core_hash.hex), sig.clone());
        poll_sigs.insert(format!("#{}", f.hash.hex), sig);
    }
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
        symbols: std::collections::BTreeMap::new(),
        internal_returns,
        poll_sigs,
        strings: std::collections::BTreeMap::new(),
        spills: String::new(),
        spill_mark: None,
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
    // Tick adapters for plain (non-poll) spawn targets: the scheduler drives
    // every strand through the uniform tick signature, so a task that runs
    // to completion in one segment still needs a tick-shaped wrapper.
    {
        let mut spawn_targets: std::collections::BTreeSet<String> =
            std::collections::BTreeSet::new();
        for f in &program.functions {
            for r in &f.regions {
                for ins in &r.instrs {
                    if let LirInstr::Call { target, .. } = ins {
                        if let Some(name) = target
                            .strip_prefix("nursery.spawn:")
                            .or_else(|| target.strip_prefix("nursery.pump:"))
                        {
                            spawn_targets.insert(name.to_string());
                        }
                    }
                }
            }
        }
        for f in &program.functions {
            if !f.is_poll && spawn_targets.contains(&f.name) {
                emit_adapter_tick(&mut e, f, opts);
                if let Some(error) = e.error.take() {
                    return Err(error);
                }
                let _ = writeln!(e.out);
            }
        }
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
        let declared_names: std::collections::BTreeSet<String> =
            e.declared.iter().map(|(name, _)| name.clone()).collect();
        if let Some(shim) = main_shim(
            program,
            "main",
            &opts.native_results,
            &result_tags,
            &declared_names,
        )? {
            let _ = write!(e.out, "{shim}");
        }
    }
    if e.out.contains("bfloat") {
        let _ = write!(e.out, "{BF16_NARROWING_LIBCALLS}");
    }
    Ok(e.out)
}

/// Per-region-parameter incoming edge values for poll phi construction:
/// target region → parameter index → `(value, predecessor region, block
/// label)` triples (the label differs from the region for slice guards).
type PollIncoming = std::collections::BTreeMap<u32, Vec<Vec<(u32, u32, String)>>>;

/// The native poll-protocol signature of one segmented (or spawnable)
/// function (D-104): buffer sizes the call sites and the scheduler need,
/// derived once per module so every site packs identically.
#[derive(Clone)]
struct PollSig {
    tick: String,
    is_poll: bool,
    state_size: u32,
    out_size: u32,
    yielded_size: u32,
}

/// Align `v` up to `a` (a power of two in every layout here).
fn align_up_u32(v: u32, a: u32) -> u32 {
    if a <= 1 {
        return v;
    }
    v.div_ceil(a).saturating_mul(a)
}

/// Resume slots of a poll function: `(region, param value, state offset, ty)`
/// for every parameter of every `Suspend`/`Yield` target, laid out after the
/// 8-byte state word (0 = fresh, else resume region + 1). This is the
/// emitter's own layout of the same slot set erasure records in
/// `state_slots`; the state image never leaves the native leg, so the two
/// need not share offsets — only the set.
fn poll_slots(f: &LirFn) -> Vec<(u32, u32, u32, LirTy)> {
    let targets = poll_resume_regions(f);
    let mut slots = Vec::new();
    let mut cursor = 8u32;
    for r in &f.regions {
        if !targets.contains(&r.id) {
            continue;
        }
        for (v, ty) in &r.params {
            let align = ty.align().unwrap_or(1).max(1);
            cursor = align_up_u32(cursor, align);
            slots.push((r.id, *v, cursor, ty.clone()));
            cursor = cursor.saturating_add(ty.size().unwrap_or(8));
        }
    }
    slots
}

/// The regions a tick can resume at: every `Suspend`/`Yield` target. A
/// target with no parameters has no slots but is still a resume point —
/// the dispatch switch needs it regardless.
fn poll_resume_regions(f: &LirFn) -> Vec<u32> {
    let mut targets: Vec<u32> = Vec::new();
    for r in &f.regions {
        let cut = match &r.term {
            LirTerm::Suspend { target, .. } | LirTerm::Yield { target, .. } => Some(*target),
            _ => None,
        };
        if let Some(t) = cut {
            if !targets.contains(&t) {
                targets.push(t);
            }
        }
    }
    for t in poll_slice_regions(f) {
        if !targets.contains(&t) {
            targets.push(t);
        }
    }
    targets
}

/// Regions a loop back-edge jumps to: the landing pads where a slice cut
/// may return control to the scheduler (REACTOR.md §5, native leg). A
/// back-edge is an edge R→T where T dominates R; dominators are the
/// standard iterative dataflow over the region graph. The entry region is
/// excluded — its dispatch word (0) is the fresh-entry sentinel.
fn poll_slice_regions(f: &LirFn) -> std::collections::BTreeSet<u32> {
    let mut slice = std::collections::BTreeSet::new();
    let entry = f.entry;
    let ids: std::collections::BTreeSet<u32> = f.regions.iter().map(|r| r.id).collect();
    if !ids.contains(&entry) {
        return slice;
    }
    let mut preds: std::collections::BTreeMap<u32, Vec<u32>> = std::collections::BTreeMap::new();
    let mut succs: std::collections::BTreeMap<u32, Vec<u32>> = std::collections::BTreeMap::new();
    for r in &f.regions {
        for (t, _) in edges(&r.term) {
            if ids.contains(&t) {
                preds.entry(t).or_default().push(r.id);
                succs.entry(r.id).or_default().push(t);
            }
        }
    }
    // Roots are the entry region plus every segment landing pad: a
    // Suspend/Yield target is entered from the dispatch switch, never by
    // an edge, so plain edge-reachability from the entry would stop at
    // the first cut. Dominators are computed over a virtual root above
    // all roots (sentinel id u32::MAX).
    let virt = u32::MAX;
    let mut roots: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    roots.insert(entry);
    for r in &f.regions {
        if let LirTerm::Suspend { target, .. } | LirTerm::Yield { target, .. } = &r.term {
            if ids.contains(target) {
                roots.insert(*target);
            }
        }
    }
    let mut reachable: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let mut work: Vec<u32> = roots.iter().copied().collect();
    while let Some(n) = work.pop() {
        if reachable.insert(n) {
            if let Some(ss) = succs.get(&n) {
                work.extend(ss.iter().copied());
            }
        }
    }
    let mut dom: std::collections::BTreeMap<u32, std::collections::BTreeSet<u32>> =
        std::collections::BTreeMap::new();
    dom.insert(virt, std::collections::BTreeSet::from([virt]));
    for id in &reachable {
        let mut init: std::collections::BTreeSet<u32> = reachable.clone();
        init.insert(virt);
        if roots.contains(id) {
            init = std::collections::BTreeSet::from([virt, *id]);
        }
        dom.insert(*id, init);
    }
    loop {
        let mut changed = false;
        for id in &reachable {
            if roots.contains(id) {
                continue;
            }
            let mut meet: Option<std::collections::BTreeSet<u32>> = None;
            if let Some(ps) = preds.get(id) {
                for p in ps {
                    if !reachable.contains(p) {
                        continue;
                    }
                    match &meet {
                        None => meet = Some(dom[p].clone()),
                        Some(m) => meet = Some(m.intersection(&dom[p]).copied().collect()),
                    }
                }
            }
            if let Some(mut m) = meet {
                m.insert(*id);
                if dom[id] != m {
                    dom.insert(*id, m);
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for r in &f.regions {
        if !reachable.contains(&r.id) {
            continue;
        }
        for (t, _) in edges(&r.term) {
            if t != entry && reachable.contains(&t) && dom[&r.id].contains(&t) {
                slice.insert(t);
            }
        }
    }
    slice
}

fn poll_state_size(f: &LirFn) -> u32 {
    let mut end = 8u32;
    for (_, _, offset, ty) in poll_slots(f) {
        end = end.max(offset.saturating_add(ty.size().unwrap_or(8)));
    }
    align_up_u32(end, 8).max(8)
}

/// Best-effort static types of a function's values, for sizing `yield`
/// images before any region is emitted. Mirrors the `ty` fields the emitter
/// itself records; a value whose type cannot be recovered aborts the size
/// computation (the caller then refuses the tick honestly rather than
/// guessing a buffer size).
fn scanned_value_types(f: &LirFn) -> std::collections::BTreeMap<u32, LirTy> {
    let mut tys: std::collections::BTreeMap<u32, LirTy> = std::collections::BTreeMap::new();
    for (v, t) in &f.params {
        tys.insert(*v, t.clone());
    }
    for r in &f.regions {
        for (v, t) in &r.params {
            tys.insert(*v, t.clone());
        }
    }
    for _ in 0..3 {
        let mut grew = false;
        for r in &f.regions {
            for (i, ins) in r.instrs.iter().enumerate() {
                let Some(dst) = r.result_of(i) else { continue };
                if tys.contains_key(&dst) {
                    continue;
                }
                let ty = match ins {
                    LirInstr::Const(_, ty)
                    | LirInstr::Bin { ty, .. }
                    | LirInstr::BinK { ty, .. }
                    | LirInstr::Tern { ty, .. }
                    | LirInstr::Un { ty, .. }
                    | LirInstr::Construct { ty, .. }
                    | LirInstr::Field { ty, .. }
                    | LirInstr::Load { ty, .. }
                    | LirInstr::Update { result: ty, .. } => Some(ty.clone()),
                    LirInstr::Cast { to, .. } => Some(to.clone()),
                    LirInstr::Call { rets, .. } => match rets.as_slice() {
                        [only] => Some(only.clone()),
                        [] => None,
                        _ => Some(LirTy::Ptr {
                            to: Box::new(LirTy::int(8, false)),
                            mutable: false,
                        }),
                    },
                    LirInstr::Copy(src) => tys.get(src).cloned(),
                    LirInstr::Len(_) => Some(LirTy::int(64, false)),
                    LirInstr::Alloca { ty, .. } | LirInstr::Alloc { ty, .. } => Some(LirTy::Ptr {
                        to: Box::new(ty.clone()),
                        mutable: true,
                    }),
                    LirInstr::MakeSlice { elem, text, .. }
                    | LirInstr::SliceAt { elem, text, .. } => Some(LirTy::Slice {
                        elem: Box::new(elem.clone()),
                        mutable: true,
                        text: *text,
                    }),
                    LirInstr::Offset { ty, .. } => Some(ty.clone()),
                    _ => None,
                };
                if let Some(ty) = ty {
                    tys.insert(dst, ty);
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }
    tys
}

/// Size of the yielded image buffer for a tick: an 8-byte length prefix plus
/// the largest packed `Yield` values image. `None` when some yielded value's
/// type is not statically recoverable.
fn poll_yielded_size(f: &LirFn) -> Option<u32> {
    let tys = scanned_value_types(f);
    let mut worst = 0u32;
    for r in &f.regions {
        if let LirTerm::Yield { values, .. } = &r.term {
            let mut vts = Vec::with_capacity(values.len());
            for v in values {
                vts.push(tys.get(v)?.clone());
            }
            let (size, _) = multi_return_layout(&vts)?;
            worst = worst.max(size);
        }
    }
    Some(worst.saturating_add(8).max(8))
}

/// A unique `%lat.g{n}` name for a GEP temporary in the current function.
fn gep_temp(e: &mut Emitter, base: &str, offset: u32) -> String {
    let n = e.fresh_temp().unwrap_or(0);
    let name = format!("%lat.g{n}");
    let _ = writeln!(
        e.out,
        "  {name} = getelementptr inbounds i8, ptr {base}, i64 {offset}"
    );
    name
}

/// Copy the bytes of `%v{value}` (of LIR type `ty`) into storage at `dst`
/// (a bare SSA pointer name). Aggregates are already pointers to their
/// block; a slice is stored as its `{ptr, i64}` pair; anything else is a
/// scalar SSA value and is spilled first so the copy has an address.
fn pack_into(e: &mut Emitter, dst: &str, value: u32, ty: &LirTy) {
    let size = u64::from(ty.size().unwrap_or(8).max(1));
    match ty {
        LirTy::Struct { .. } | LirTy::Arr { .. } => {
            emit_memcpy(e, dst, &format!("%v{value}"), size);
        }
        LirTy::Slice { .. } => {
            let _ = writeln!(
                e.out,
                "  store {{ ptr, i64 }} %v{value}, ptr {dst}, align 8"
            );
        }
        _ => {
            let Some(slot) = e.fresh_value() else {
                e.fail("no fresh SSA id for a poll pack slot");
                return;
            };
            e.spill(format!(
                "%v{slot} = alloca i8, i64 {size}, align 8 ; poll pack"
            ));
            let _ = writeln!(
                e.out,
                "  store {} %v{value}, ptr %v{slot}, align {}",
                ir_ty(ty),
                ty.align().unwrap_or(1).max(1)
            );
            emit_memcpy(e, dst, &format!("%v{slot}"), size);
        }
    }
}

/// Define SSA value `name` as the value of type `ty` stored at `src` (a bare
/// SSA pointer). The inverse of [`pack_into`]: aggregates get a fresh block
/// in the current frame (the state's bytes are copied, because the producing
/// tick's stack is gone); scalars load out of the image.
fn unpack_from(e: &mut Emitter, name: &str, src: &str, ty: &LirTy) {
    let size = ty.size().unwrap_or(8).max(1);
    match ty {
        LirTy::Struct { .. } | LirTy::Arr { .. } => {
            let _ = writeln!(e.out, "  {name} = alloca i8, i64 {size}, align 64");
            emit_memcpy(e, name, src, u64::from(size));
        }
        LirTy::Slice { .. } => {
            let _ = writeln!(e.out, "  {name} = load {{ ptr, i64 }}, ptr {src}, align 8");
        }
        _ => {
            let _ = writeln!(
                e.out,
                "  {name} = load {}, ptr {src}, align {}",
                ir_ty(ty),
                ty.align().unwrap_or(1).max(1)
            );
        }
    }
}

fn emit_fn(e: &mut Emitter, f: &LirFn, opts: &EmitOptions) {
    if f.is_poll {
        // Segmented functions are emitted as poll ticks (D-104 native poll
        // protocol): one uniform signature the scheduler drives segment by
        // segment. There is no plain-symbol definition to call.
        emit_poll_fn(e, f, opts);
        return;
    }
    let name = e.symbol(&f.name);
    e.types.clear();
    e.spills.clear();
    e.spill_mark = None;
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

/// Emit one poll function as a tick (D-104 native poll protocol):
/// `i32 @latpoll_<fn>(ptr %lat.state, ptr %lat.args, ptr %lat.out,
/// ptr %lat.yielded)`. The dispatch block loads the function parameters and
/// every resume slot, then switches on the state word: 0 unpacks into the
/// entry region, `region + 1` resumes there with slot values as the block
/// parameters (a phi predecessor beside the ordinary edges). Each tick
/// returns 0 (ready: results packed in `%lat.out`), 1 (pending cut) or 2
/// (stream yield: values packed after a length prefix in `%lat.yielded`).
fn emit_poll_fn(e: &mut Emitter, f: &LirFn, opts: &EmitOptions) {
    let tick = format!("latpoll_{}", mangle(&f.name));
    let exported = e.export_symbols.contains_key(&f.name);
    if let Some(entry) = f.region(f.entry) {
        if !entry.params.is_empty() {
            e.fail(format!(
                "poll function `{}` has parameters on its entry region, which the native dispatch cannot bind (D-104)",
                f.name
            ));
            return;
        }
    }
    let slots = poll_slots(f);
    let resume_regions: std::collections::BTreeSet<u32> =
        poll_resume_regions(f).into_iter().collect();
    e.types.clear();
    e.spills.clear();
    e.spill_mark = None;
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
    let param_tys: Vec<LirTy> = f.params.iter().map(|(_, t)| t.clone()).collect();
    let Some((_args_size, arg_slots)) = multi_return_layout(&param_tys) else {
        e.fail(format!(
            "poll function `{}` has a parameter with no computable layout",
            f.name
        ));
        return;
    };
    // Incoming values per region parameter over ordinary edges, and the
    // predecessor blocks. Computed before the dispatch block because the
    // zero values for parameters some predecessor does not supply (sew
    // threading around cuts leaves such edges; the VM traps on reading the
    // unbound slot, the native leg materialises a zero instead — a
    // documented trap-path divergence) must be defined there: the dispatch
    // block dominates every region a resume can enter.
    let slice_regions = poll_slice_regions(f);
    // Predecessors are keyed by (region, block label): a slice-guarded
    // conditional edge reaches its target through a guard block, and that
    // guard block — not the branching region — is the phi predecessor
    // LLVM sees. Unconditional jumps keep the region block as predecessor
    // (the guard is inline there).
    let mut incoming: PollIncoming = std::collections::BTreeMap::new();
    let mut preds_of: std::collections::BTreeMap<u32, Vec<(u32, String)>> =
        std::collections::BTreeMap::new();
    for p in &f.regions {
        let es: Vec<(u32, Vec<u32>, String)> = match &p.term {
            LirTerm::Jmp { target, args } => {
                vec![(*target, args.clone(), format!("R{}", p.id))]
            }
            LirTerm::Br {
                then_region,
                then_args,
                else_region,
                else_args,
                ..
            } => {
                let then_label = if slice_regions.contains(then_region) {
                    format!("lat.bt{}", p.id)
                } else {
                    format!("R{}", p.id)
                };
                let else_label = if slice_regions.contains(else_region) {
                    format!("lat.be{}", p.id)
                } else {
                    format!("R{}", p.id)
                };
                vec![
                    (*then_region, then_args.clone(), then_label),
                    (*else_region, else_args.clone(), else_label),
                ]
            }
            _ => Vec::new(),
        };
        for (target, args, label) in es {
            let preds = preds_of.entry(target).or_default();
            if !preds.iter().any(|(_, l)| *l == label) {
                preds.push((p.id, label.clone()));
            }
            let slot = incoming.entry(target).or_default();
            for (k, arg) in args.iter().enumerate() {
                while slot.len() <= k {
                    slot.push(Vec::new());
                }
                slot[k].push((*arg, p.id, label.clone()));
            }
        }
    }
    let mut missing_zero: Vec<(u32, LirTy)> = Vec::new();
    for r in &f.regions {
        let no_preds: Vec<(u32, String)> = Vec::new();
        let preds = preds_of.get(&r.id).unwrap_or(&no_preds);
        for (k, (v, t)) in r.params.iter().enumerate() {
            let list = incoming.get(&r.id).and_then(|l| l.get(k));
            let lacks = preds.iter().any(|(pred, label)| {
                list.is_none_or(|l| !l.iter().any(|(_, p, lb)| p == pred && lb == label))
            });
            if lacks {
                missing_zero.push((*v, t.clone()));
            }
        }
    }
    let _ = writeln!(e.out, "; {} (poll tick, lir {})", f.name, f.hash.hex);
    let _ = writeln!(
        e.out,
        "define i32 @{tick}(ptr %lat.state, ptr %lat.args, ptr %lat.out, ptr %lat.yielded){} {{",
        if opts.strict_fp { "" } else { " #0" }
    );
    let _ = writeln!(e.out, "Rlat.dispatch:");
    // Stack slots go in the dispatch block: it dominates every region a
    // resume can enter, which the entry block no longer does.
    e.spill_mark = Some(e.out.len());
    let _ = writeln!(e.out, "  %lat.word = load i64, ptr %lat.state, align 8");
    for (v, ty) in &missing_zero {
        let name = format!("%lat.zero{v}");
        match ty {
            LirTy::Slice { .. } => {
                let _ = writeln!(
                    e.out,
                    "  %lat.zsrc{v} = insertvalue {{ ptr, i64 }} undef, ptr null, 0"
                );
                let _ = writeln!(
                    e.out,
                    "  {name} = insertvalue {{ ptr, i64 }} %lat.zsrc{v}, i64 0, 1"
                );
            }
            LirTy::Float { .. } => {
                let bits = ty.size().unwrap_or(8) * 8;
                let _ = writeln!(e.out, "  {name} = bitcast i{bits} 0 to {}", ir_ty(ty));
            }
            LirTy::Ptr { .. } | LirTy::Struct { .. } | LirTy::Arr { .. } | LirTy::Fn { .. } => {
                let _ = writeln!(
                    e.out,
                    "  {name} = getelementptr inbounds i8, ptr null, i64 0"
                );
            }
            _ => {
                let _ = writeln!(e.out, "  {name} = add {} 0, 0", ir_ty(ty));
            }
        }
    }
    for ((v, ty), (offset, _)) in f.params.iter().zip(arg_slots.iter()) {
        let addr = gep_temp(e, "%lat.args", *offset);
        unpack_from(e, &format!("%v{v}"), &addr, ty);
    }
    for (region, value, offset, ty) in &slots {
        let addr = gep_temp(e, "%lat.state", *offset);
        let name = format!("%lat.slot{region}_{value}");
        unpack_from(e, &name, &addr, ty);
    }
    let _ = writeln!(e.out, "  switch i64 %lat.word, label %Rlat.fresh [");
    for region in &resume_regions {
        let _ = writeln!(e.out, "    i64 {}, label %R{region}", region + 1);
    }
    let _ = writeln!(e.out, "  ]");
    let _ = writeln!(e.out, "Rlat.fresh:");
    let _ = writeln!(e.out, "  br label %R{}", f.entry);
    let _ = writeln!(e.out, "Rlat.bad:");
    let _ = writeln!(e.out, "  unreachable");

    let mut regions = f.regions.clone();
    regions.sort_by_key(|r| r.id);
    for r in &regions {
        let _ = writeln!(e.out, "R{}:", r.id);
        let empty: Vec<Vec<(u32, u32, String)>> = Vec::new();
        let ins_for = incoming.get(&r.id).unwrap_or(&empty);
        let no_preds: Vec<(u32, String)> = Vec::new();
        let preds = preds_of.get(&r.id).unwrap_or(&no_preds);
        for (k, (v, t)) in r.params.iter().enumerate() {
            e.types.insert(*v, t.clone());
            let it = ir_ty(t);
            let mut parts: Vec<String> = Vec::new();
            if resume_regions.contains(&r.id) {
                parts.push(format!("[ %lat.slot{}_{v}, %Rlat.dispatch ]", r.id));
            }
            for (pred, label) in preds {
                let supplied = ins_for
                    .get(k)
                    .and_then(|list| list.iter().find(|(_, p, lb)| p == pred && lb == label))
                    .map(|(arg, _, _)| format!("%v{arg}"))
                    .unwrap_or_else(|| format!("%lat.zero{v}"));
                parts.push(format!("[ {supplied}, %{label} ]"));
            }
            if parts.is_empty() {
                let _ = writeln!(e.out, "  %v{v} = add {} 0, 0", it);
            } else {
                let _ = writeln!(e.out, "  %v{v} = phi {} {}", it, parts.join(", "));
            }
        }
        for (i, ins) in r.instrs.iter().enumerate() {
            let dst = r.result_of(i);
            emit_instr(e, ins, dst);
        }
        emit_term_poll(e, &r.term, r.id, f, &slots, &slice_regions);
    }
    let spills = std::mem::take(&mut e.spills);
    if !spills.is_empty() {
        match e.spill_mark {
            Some(mark) => e.out.insert_str(mark, &spills),
            None => e.fail(format!(
                "`{}` needs a stack slot but has no dispatch block",
                f.name
            )),
        }
    }
    let _ = writeln!(e.out, "}}");
    // The plain symbol always exists: a run-to-completion wrapper around
    // the tick, so C callers (the `lat test` batch driver, c-lib consumers)
    // and any holder of the function's address invoke the segmented
    // function exactly like a plain one while the scheduler drives its
    // segments. Internal call sites still route through the tick.
    emit_poll_wrapper(e, f, opts, &tick, exported);
}

/// The plain-symbol wrapper of an exported poll function: pack the C
/// arguments into the tick's argument image, run the tick to completion,
/// and unpack the result under the ordinary export ABI (aggregate by value,
/// multi-results through the trailing caller-owned pointer).
fn emit_poll_wrapper(e: &mut Emitter, f: &LirFn, opts: &EmitOptions, tick: &str, exported: bool) {
    let sym = e.symbol(&f.name);
    let export_struct = if exported {
        match f.rets.as_slice() {
            [LirTy::Struct { name, .. }] => e.export_structs.get(name).cloned(),
            _ => None,
        }
    } else {
        None
    };
    // Internal multi/aggregate results travel through a leading caller-owned
    // pointer (the ordinary internal ABI); exported multi-results append it.
    let internal_sret =
        !exported && (f.rets.len() > 1 || matches!(f.rets.as_slice(), [LirTy::Struct { .. }]));
    let sret_needed = internal_sret || (exported && f.rets.len() > 1);
    e.types.clear();
    e.spills.clear();
    e.spill_mark = None;
    let mut max_defined = f.params.iter().map(|(v, _)| *v).max();
    for r in &f.regions {
        for v in r.results.iter().flatten() {
            max_defined = max_defined.max(Some(*v));
        }
    }
    e.next_value = max_defined.and_then(|v| v.checked_add(1));
    e.next_temp = 0;
    for (v, t) in &f.params {
        e.types.insert(*v, t.clone());
    }
    let param_tys: Vec<LirTy> = f.params.iter().map(|(_, t)| t.clone()).collect();
    let Some((args_size, arg_slots)) = multi_return_layout(&param_tys) else {
        e.fail(format!(
            "exported poll function `{}` parameters have no layout",
            f.name
        ));
        return;
    };
    let ret_ty = match f.rets.len() {
        0 => "void".to_string(),
        _ if sret_needed => "void".to_string(),
        _ if export_struct.is_some() => {
            let LirTy::Struct { name, .. } = &f.rets[0] else {
                unreachable!()
            };
            llvm_struct_name(name)
        }
        _ => ir_ty(&f.rets[0]),
    };
    let mut params: Vec<String> = Vec::new();
    if internal_sret {
        params.push("ptr %lat.ret".to_string());
    }
    for (v, t) in &f.params {
        if exported {
            if let LirTy::Struct { name, .. } = t {
                params.push(format!("{} %lat.arg{v}", llvm_struct_name(name)));
                continue;
            }
        }
        params.push(format!("{} %v{v}", ir_ty(t)));
    }
    if exported && sret_needed {
        params.push("ptr %lat.ret".to_string());
    }
    let _ = writeln!(e.out, "; {} (poll wrapper, lir {})", f.name, f.hash.hex);
    let _ = writeln!(
        e.out,
        "define {} @{sym}({}){} {{",
        ret_ty,
        params.join(", "),
        if opts.strict_fp { "" } else { " #0" }
    );
    e.spill_mark = Some(e.out.len());
    let Some(buf) = e.fresh_value() else {
        e.fail("no fresh SSA id for wrapper arguments");
        return;
    };
    e.spill(format!(
        "%v{buf} = alloca i8, i64 {}, align 64 ; wrapper args",
        args_size.max(1)
    ));
    for ((v, ty), (offset, _)) in f.params.iter().zip(arg_slots.iter()) {
        let addr = gep_temp(e, &format!("%v{buf}"), *offset);
        if exported {
            if let LirTy::Struct { name, .. } = ty {
                let Some(c) = e.export_structs.get(name).cloned() else {
                    e.fail(format!(
                        "export `{}` has no C layout for aggregate `{name}`",
                        f.name
                    ));
                    return;
                };
                let Some(tmp) = e.fresh_value() else {
                    e.fail("no fresh SSA id for a wrapper parameter");
                    return;
                };
                e.spill(format!(
                    "%v{tmp} = alloca i8, i64 {}, align 64 ; wrapper param",
                    c.size
                ));
                let _ = writeln!(
                    e.out,
                    "  store {} %lat.arg{v}, ptr %v{tmp}, align {}",
                    llvm_struct_name(name),
                    c.align
                );
                let m = e.need_intrinsic(
                    "llvm.memcpy.p0.p0.i64",
                    "void",
                    &["ptr", "ptr", "i64", "i1"],
                );
                let _ = writeln!(
                    e.out,
                    "  call void @{m}(ptr {addr}, ptr %v{tmp}, i64 {}, i1 false)",
                    c.size
                );
                continue;
            }
        }
        pack_into(e, &addr, *v, ty);
    }
    let out_size = multi_return_layout(&f.rets)
        .map_or(8, |(size, _)| size)
        .max(1);
    let out_name: String = if sret_needed {
        "%lat.ret".to_string()
    } else {
        match e.fresh_value() {
            Some(slot) => {
                e.spill(format!(
                    "%v{slot} = alloca i8, i64 {out_size}, align 64 ; wrapper out"
                ));
                format!("%v{slot}")
            }
            None => {
                e.fail("no fresh SSA id for wrapper results");
                return;
            }
        }
    };
    let Some(state) = e.fresh_value() else {
        e.fail("no fresh SSA id for wrapper state");
        return;
    };
    let state_size = poll_state_size(f).max(8);
    e.spill(format!(
        "%v{state} = alloca i8, i64 {state_size}, align 8 ; wrapper state"
    ));
    let Some(yielded) = e.fresh_value() else {
        e.fail("no fresh SSA id for wrapper yields");
        return;
    };
    let yielded_size = poll_yielded_size(f).unwrap_or(8).max(8);
    e.spill(format!(
        "%v{yielded} = alloca i8, i64 {yielded_size}, align 8 ; wrapper yielded"
    ));
    let m = e.need_intrinsic("llvm.memset.p0.i64", "void", &["ptr", "i8", "i64", "i1"]);
    let _ = writeln!(
        e.out,
        "  call void @{m}(ptr %v{state}, i8 0, i64 {state_size}, i1 false)"
    );
    let run = e.need_intrinsic("lat_run_poll", "void", &["ptr", "ptr", "ptr", "ptr", "ptr"]);
    let _ = writeln!(
        e.out,
        "  call void @{run}(ptr @{tick}, ptr %v{state}, ptr %v{buf}, ptr {out_name}, ptr %v{yielded})"
    );
    match f.rets.len() {
        0 => {
            let _ = writeln!(e.out, "  ret void");
        }
        _ if sret_needed => {
            let _ = writeln!(e.out, "  ret void");
        }
        // Internal single aggregate: the tick already wrote the caller-owned
        // block through `%lat.ret` (the internal-aggregate ABI).
        1 if export_struct.is_some() => {
            let c = export_struct.expect("checked above");
            let ty = llvm_struct_name(&c.name);
            let Some(tmp) = e.fresh_value() else {
                e.fail("no fresh SSA id for a wrapper result");
                return;
            };
            let _ = writeln!(
                e.out,
                "  %v{tmp} = load {ty}, ptr {out_name}, align {}",
                c.align
            );
            let _ = writeln!(e.out, "  ret {ty} %v{tmp}");
        }
        1 => {
            let ty = &f.rets[0];
            let Some(tmp) = e.fresh_value() else {
                e.fail("no fresh SSA id for a wrapper result");
                return;
            };
            if matches!(ty, LirTy::Slice { .. }) {
                let _ = writeln!(
                    e.out,
                    "  %v{tmp} = load {{ ptr, i64 }}, ptr {out_name}, align 8"
                );
            } else {
                let _ = writeln!(
                    e.out,
                    "  %v{tmp} = load {}, ptr {out_name}, align {}",
                    ir_ty(ty),
                    ty.align().unwrap_or(1).max(1)
                );
            }
            let _ = writeln!(e.out, "  ret {} %v{tmp}", ir_ty(ty));
        }
        _ => {
            let _ = writeln!(e.out, "  ret void");
        }
    }
    let spills = std::mem::take(&mut e.spills);
    if !spills.is_empty() {
        if let Some(mark) = e.spill_mark {
            e.out.insert_str(mark, &spills);
        }
    }
    let _ = writeln!(e.out, "}}");
}

/// Pack `args` (the resume inputs of a cut) into the target region's state
/// slots, and stamp the state word with the resume region.
fn store_cut_args(
    e: &mut Emitter,
    f: &LirFn,
    slots: &[(u32, u32, u32, LirTy)],
    target: u32,
    args: &[u32],
) {
    let Some(region) = f.region(target) else {
        e.fail(format!(
            "cut in `{}` targets unknown region R{target}",
            f.name
        ));
        return;
    };
    if args.len() > region.params.len() {
        e.fail(format!(
            "cut in `{}` passes {} argument(s) to R{target}, which takes {}",
            f.name,
            args.len(),
            region.params.len()
        ));
        return;
    }
    for (index, (value, ty)) in region.params.iter().enumerate() {
        let Some((_, _, offset, _)) = slots.iter().find(|(r, v, _, _)| *r == target && v == value)
        else {
            e.fail(format!(
                "cut in `{}` has no state slot for R{target} parameter %{value}",
                f.name
            ));
            return;
        };
        let addr = gep_temp(e, "%lat.state", *offset);
        if let Some(arg) = args.get(index) {
            pack_into(e, &addr, *arg, ty);
        } else {
            // Sew threading around a cut can supply fewer arguments than
            // the region has parameters; the rest are unbound on the
            // resumed path until an edge supplies them (the VM traps if
            // read first). Zero the slot: same documented divergence as
            // the phi zero-fill.
            let m = e.need_intrinsic("llvm.memset.p0.i64", "void", &["ptr", "i8", "i64", "i1"]);
            let _ = writeln!(
                e.out,
                "  call void @{m}(ptr {addr}, i8 0, i64 {}, i1 false)",
                ty.size().unwrap_or(8).max(1)
            );
        }
    }
    let _ = writeln!(
        e.out,
        "  store i64 {}, ptr %lat.state, align 8",
        u64::from(target) + 1
    );
}

/// Terminators inside a poll tick. `Ret` packs the results image and returns
/// ready; `Suspend`/`Yield` store the resume image and return pending /
/// yielded; writebacks are dropped exactly as the plain emitter drops them
/// (mutations through `&mut` pointers still land, scalar writebacks are a
/// pre-existing leg-parity gap outside D-104).
fn emit_term_poll(
    e: &mut Emitter,
    t: &LirTerm,
    region: u32,
    f: &LirFn,
    slots: &[(u32, u32, u32, LirTy)],
    slice_regions: &std::collections::BTreeSet<u32>,
) {
    match t {
        LirTerm::Ret(vs, _) => {
            let rets = &f.rets;
            match (vs.len(), rets.first()) {
                (0, _) => {}
                (1, Some(LirTy::Struct { size, .. })) => {
                    emit_memcpy(e, "%lat.out", &format!("%v{}", vs[0]), u64::from(*size));
                }
                (1, Some(ty)) => {
                    let _ = writeln!(
                        e.out,
                        "  store {} %v{}, ptr %lat.out, align {}",
                        ir_ty(ty),
                        vs[0],
                        ty.align().unwrap_or(1).max(1)
                    );
                }
                (len, _) if len == rets.len() => {
                    let Some((_, layout)) = multi_return_layout(rets) else {
                        e.fail(format!("poll function `{}` results have no layout", f.name));
                        let _ = writeln!(e.out, "  ret i32 0");
                        return;
                    };
                    for (index, (value, (offset, ty))) in vs.iter().zip(layout.iter()).enumerate() {
                        let addr = gep_temp(e, "%lat.out", *offset);
                        if is_inline_aggregate(ty) {
                            emit_memcpy(
                                e,
                                &addr,
                                &format!("%v{value}"),
                                u64::from(ty.size().unwrap_or(8)),
                            );
                        } else if matches!(ty, LirTy::Slice { .. }) {
                            let _ = writeln!(
                                e.out,
                                "  store {{ ptr, i64 }} %v{value}, ptr {addr}, align 8"
                            );
                        } else {
                            let _ = writeln!(
                                e.out,
                                "  store {} %v{value}, ptr {addr}, align {}",
                                ir_ty(ty),
                                ty.align().unwrap_or(1).max(1)
                            );
                        }
                        let _ = index;
                    }
                }
                _ => {
                    e.fail(format!(
                        "return values in `{}` R{region} do not match the result layout",
                        f.name
                    ));
                }
            }
            let _ = writeln!(e.out, "  ret i32 0");
        }
        LirTerm::Suspend { target, args } => {
            store_cut_args(e, f, slots, *target, args);
            let _ = writeln!(e.out, "  ret i32 1");
        }
        LirTerm::Yield {
            values,
            target,
            args,
        } => {
            let mut tys: Vec<LirTy> = Vec::with_capacity(values.len());
            let mut missing = false;
            for v in values {
                match e.types.get(v) {
                    Some(ty) => tys.push(ty.clone()),
                    None => {
                        missing = true;
                        break;
                    }
                }
            }
            if missing {
                e.fail(format!(
                    "yield in `{}` R{region} carries a value with no recovered type; the native pump cannot size it (D-104)",
                    f.name
                ));
            } else if let Some((size, layout)) = multi_return_layout(&tys) {
                let base = gep_temp(e, "%lat.yielded", 8);
                for (value, (offset, ty)) in values.iter().zip(layout.iter()) {
                    let addr = if *offset == 0 {
                        base.clone()
                    } else {
                        gep_temp(e, &base, *offset)
                    };
                    pack_into(e, &addr, *value, ty);
                }
                let _ = writeln!(e.out, "  store i64 {size}, ptr %lat.yielded, align 8");
            } else {
                e.fail(format!(
                    "yield in `{}` R{region} has no computable layout",
                    f.name
                ));
            }
            store_cut_args(e, f, slots, *target, args);
            let _ = writeln!(e.out, "  ret i32 2");
        }
        LirTerm::PollPending(_) => {
            // Legacy §11.1 terminators are no longer produced by erasure;
            // refuse rather than guess a resume discipline for them.
            e.fail(
                "legacy PollPending terminators have no native leg (D-104): refuse instead of inventing a resume protocol"
                    .to_string(),
            );
            let _ = writeln!(e.out, "  ret i32 1");
        }
        LirTerm::Jmp { target, args } => {
            if slice_regions.contains(target) {
                // Loop back-edge: when the LAT_SLICE budget runs out, pack
                // the landing pad's parameters and return the slice code
                // so the scheduler offers the turn (REACTOR.md §5).
                let cut = e.need_intrinsic("lat_slice_cut", "i32", &[]);
                let _ = writeln!(e.out, "  %lat.sc{region} = call i32 @{cut}()");
                let _ = writeln!(e.out, "  %lat.scx{region} = icmp ne i32 %lat.sc{region}, 0");
                let _ = writeln!(
                    e.out,
                    "  br i1 %lat.scx{region}, label %lat.cut{region}, label %R{target}"
                );
                let _ = writeln!(e.out, "lat.cut{region}:");
                store_cut_args(e, f, slots, *target, args);
                let _ = writeln!(e.out, "  ret i32 3");
            } else {
                let _ = writeln!(e.out, "  br label %R{target}");
            }
        }
        LirTerm::Br {
            cond,
            then_region,
            then_args,
            else_region,
            else_args,
        } => {
            let then_slice = slice_regions.contains(then_region);
            let else_slice = slice_regions.contains(else_region);
            if !then_slice && !else_slice {
                let _ = writeln!(
                    e.out,
                    "  br i1 %v{cond}, label %R{then_region}, label %R{else_region}"
                );
            } else {
                // A taken slice arm detours through a guard block that
                // asks the runtime whether the budget is spent; the guard
                // block is the phi predecessor `emit_poll_fn` records.
                let then_dst = if then_slice {
                    format!("%lat.bt{region}")
                } else {
                    format!("%R{then_region}")
                };
                let else_dst = if else_slice {
                    format!("%lat.be{region}")
                } else {
                    format!("%R{else_region}")
                };
                let _ = writeln!(
                    e.out,
                    "  br i1 %v{cond}, label {then_dst}, label {else_dst}"
                );
                if then_slice {
                    let cut = e.need_intrinsic("lat_slice_cut", "i32", &[]);
                    let _ = writeln!(e.out, "lat.bt{region}:");
                    let _ = writeln!(e.out, "  %lat.sc{region}t = call i32 @{cut}()");
                    let _ = writeln!(
                        e.out,
                        "  %lat.scx{region}t = icmp ne i32 %lat.sc{region}t, 0"
                    );
                    let _ = writeln!(
                        e.out,
                        "  br i1 %lat.scx{region}t, label %lat.cut{region}t, label %R{then_region}"
                    );
                    let _ = writeln!(e.out, "lat.cut{region}t:");
                    store_cut_args(e, f, slots, *then_region, then_args);
                    let _ = writeln!(e.out, "  ret i32 3");
                }
                if else_slice {
                    let cut = e.need_intrinsic("lat_slice_cut", "i32", &[]);
                    let _ = writeln!(e.out, "lat.be{region}:");
                    let _ = writeln!(e.out, "  %lat.sc{region}e = call i32 @{cut}()");
                    let _ = writeln!(
                        e.out,
                        "  %lat.scx{region}e = icmp ne i32 %lat.sc{region}e, 0"
                    );
                    let _ = writeln!(
                        e.out,
                        "  br i1 %lat.scx{region}e, label %lat.cut{region}e, label %R{else_region}"
                    );
                    let _ = writeln!(e.out, "lat.cut{region}e:");
                    store_cut_args(e, f, slots, *else_region, else_args);
                    let _ = writeln!(e.out, "  ret i32 3");
                }
            }
        }
        LirTerm::Unreachable => {
            let _ = writeln!(e.out, "  unreachable");
        }
    }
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
        args.get(index).map(|(value, ty)| match ty.float_kind() {
            Some(FloatTy::F32) => format!("float %v{value}"),
            _ => format!("double %v{value}"),
        })
    };
    let (symbol, ret, arguments): (String, &str, Vec<String>) = match operation {
        "new" => (e.need_intrinsic("lat_str_new", "ptr", &[]), "ptr", vec![]),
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
        "char_count" => match args.first() {
            Some((value, ty)) => {
                let Some((p, n)) = text_parts(e, *value, ty) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_str_char_count", "i64", &["ptr", "i64"]),
                    "i64",
                    vec![p, n],
                )
            }
            None => {
                e.fail("a text iterate bound needs a `&str` operand");
                return;
            }
        },
        "decode_at" => match (args.first(), num(1)) {
            (Some((value, ty)), Some(off)) => {
                let Some((p, n)) = text_parts(e, *value, ty) else {
                    return;
                };
                (
                    e.need_intrinsic("lat_str_decode_at", "i64", &["ptr", "i64", "i64"]),
                    "i64",
                    vec![p, n, off],
                )
            }
            _ => {
                e.fail("a text iterate item needs a `&str` view and a byte offset");
                return;
            }
        },
        "as_str" | "as_bytes" => match arg(0) {
            Some(a) => (
                e.need_intrinsic(
                    if operation == "as_bytes" {
                        "lat_str_as_bytes"
                    } else {
                        "lat_str_as_str"
                    },
                    "{ ptr, i64 }",
                    &["ptr"],
                ),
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

/// Whether `ty` is stored inline inside its parent aggregate. A struct
/// field — and an array field too — lives in the parent's storage: a
/// read of such a field yields the subobject's address (GEP, no load)
/// and a write copies the bytes (memcpy), because loading or storing
/// the first word instead dereferences the subobject's first element
/// as an address (D-31). Standalone aggregates differ: a standalone
/// array value is the address of word slots whose elements are stored
/// as words (a pointer for an aggregate element), which is what
/// `Load`/`Store`/`Update` and element borrows already assume — an
/// aggregate element therefore reaches `Field` as an image pointer
/// already, and inline addressing applies from there. The C-export
/// prologue spells the same thing from the other side: a by-value
/// aggregate parameter is stored into an alloca whose address is the
/// value.
fn is_inline_aggregate(ty: &LirTy) -> bool {
    matches!(ty, LirTy::Struct { .. } | LirTy::Arr { .. })
}

fn emit_memcpy(e: &mut Emitter, dst: &str, src: &str, size: u64) {
    let f = e.need_intrinsic(
        "llvm.memcpy.p0.p0.i64",
        "void",
        &["ptr", "ptr", "i64", "i1"],
    );
    let _ = writeln!(
        e.out,
        "  call void @{f}(ptr {dst}, ptr {src}, i64 {size}, i1 false)"
    );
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

/// A tick adapter for a plain function spawned as a task (D-104): unpacks
/// the packed arguments, calls the function under its ordinary internal ABI,
/// packs the results, and reports ready. One segment, by construction.
fn emit_adapter_tick(e: &mut Emitter, f: &LirFn, opts: &EmitOptions) {
    let tick = format!("latpoll_{}", mangle(&f.name));
    if e.export_symbols.contains_key(&f.name) {
        e.fail(format!(
            "exported function `{}` cannot be a nursery task on the native leg yet (D-104)",
            f.name
        ));
        return;
    }
    e.types.clear();
    e.spills.clear();
    e.spill_mark = None;
    let mut max_defined = f.params.iter().map(|(v, _)| *v).max();
    for r in &f.regions {
        for v in r.results.iter().flatten() {
            max_defined = max_defined.max(Some(*v));
        }
    }
    e.next_value = max_defined.and_then(|v| v.checked_add(1));
    e.next_temp = 0;
    for (v, t) in &f.params {
        e.types.insert(*v, t.clone());
    }
    let param_tys: Vec<LirTy> = f.params.iter().map(|(_, t)| t.clone()).collect();
    let Some((_args_size, arg_slots)) = multi_return_layout(&param_tys) else {
        e.fail(format!(
            "task `{}` parameters have no computable layout",
            f.name
        ));
        return;
    };
    let sym = e.symbol(&f.name);
    let _ = writeln!(
        e.out,
        "; {} (task tick adapter, lir {})",
        f.name, f.hash.hex
    );
    let _ = writeln!(
        e.out,
        "define i32 @{tick}(ptr %lat.state, ptr %lat.args, ptr %lat.out, ptr %lat.yielded){} {{",
        if opts.strict_fp { "" } else { " #0" }
    );
    e.spill_mark = Some(e.out.len());
    for ((v, ty), (offset, _)) in f.params.iter().zip(arg_slots.iter()) {
        let addr = gep_temp(e, "%lat.args", *offset);
        unpack_from(e, &format!("%v{v}"), &addr, ty);
    }
    let mut call_args: Vec<String> = Vec::new();
    let internal_aggregate = matches!(f.rets.as_slice(), [LirTy::Struct { .. }]);
    if internal_aggregate || f.rets.len() > 1 {
        call_args.push("ptr %lat.out".to_string());
    }
    for (v, ty) in &f.params {
        call_args.push(format!("{} %v{v}", ir_ty(ty)));
    }
    let joined = call_args.join(", ");
    match f.rets.as_slice() {
        [] => {
            let _ = writeln!(e.out, "  call void @{sym}({joined})");
        }
        [only] if internal_aggregate || f.rets.len() > 1 => {
            let _ = writeln!(e.out, "  call void @{sym}({joined})");
            let _ = only;
        }
        [only] => {
            let Some(tmp) = e.fresh_value() else {
                e.fail("no fresh SSA id for a task tick result");
                return;
            };
            let _ = writeln!(e.out, "  %v{tmp} = call {} @{sym}({joined})", ir_ty(only));
            if matches!(only, LirTy::Slice { .. }) {
                let _ = writeln!(
                    e.out,
                    "  store {{ ptr, i64 }} %v{tmp}, ptr %lat.out, align 8"
                );
            } else {
                let _ = writeln!(
                    e.out,
                    "  store {} %v{tmp}, ptr %lat.out, align {}",
                    ir_ty(only),
                    only.align().unwrap_or(1).max(1)
                );
            }
        }
        _ => {
            let _ = writeln!(e.out, "  call void @{sym}({joined})");
        }
    }
    let _ = writeln!(e.out, "  ret i32 0");
    let spills = std::mem::take(&mut e.spills);
    if !spills.is_empty() {
        if let Some(mark) = e.spill_mark {
            e.out.insert_str(mark, &spills);
        }
    }
    let _ = writeln!(e.out, "}}");
}

/// The bare SSA address of a value's bytes, for the channel runtime:
/// aggregates already are their address; a slice is spilled as its pair;
/// scalars are spilled (the `element_address` rule, plus slices).
fn value_address(e: &mut Emitter, value: u32, ty: &LirTy) -> Option<String> {
    let size = ty.size().unwrap_or(8).max(1);
    match ty {
        LirTy::Struct { .. } | LirTy::Arr { .. } => Some(format!("%v{value}")),
        _ => {
            let slot = e.fresh_value()?;
            e.spill(format!(
                "%v{slot} = alloca i8, i64 {size}, align 8 ; chan value"
            ));
            if matches!(ty, LirTy::Slice { .. }) {
                let _ = writeln!(
                    e.out,
                    "  store {{ ptr, i64 }} %v{value}, ptr %v{slot}, align 8"
                );
            } else {
                let _ = writeln!(
                    e.out,
                    "  store {} %v{value}, ptr %v{slot}, align {}",
                    ir_ty(ty),
                    ty.align().unwrap_or(1).max(1)
                );
            }
            Some(format!("%v{slot}"))
        }
    }
}

/// Allocate the result block of a `chan.*`/`nursery.join` call and return its
/// bare SSA name. The block is a stack slot hoisted by `e.spill`, so it
/// dominates every use the way a constructor block does.
fn enum_result_block(e: &mut Emitter, rets: &[LirTy], dst: Option<u32>) -> Option<String> {
    let Some(ty) = rets.first() else {
        e.fail("channel operation has no result type");
        return None;
    };
    let size = ty.size().unwrap_or(16).max(8);
    if let Some(d) = dst {
        e.types.insert(d, ty.clone());
        e.spill(format!(
            "%v{d} = alloca i8, i64 {size}, align 64 ; chan result"
        ));
        Some(format!("%v{d}"))
    } else {
        let slot = e.fresh_value()?;
        e.spill(format!(
            "%v{slot} = alloca i8, i64 {size}, align 64 ; chan result"
        ));
        Some(format!("%v{slot}"))
    }
}

/// Store the enum tag pointer selected from a runtime status word: `status`
/// compared against each `(code, tag)` in turn. Tag 0 of the block is where
/// every enum representation keeps its variant pointer (the `Field` reads at
/// offset 0 in lowered matches agree).
fn store_status_tag(e: &mut Emitter, block: &str, status_name: &str, arms: &[(i32, &str)]) {
    let mut current: Option<String> = None;
    for (code, tag) in arms.iter().rev() {
        let t = e.fresh_temp().unwrap_or(0);
        let sym = e.symbol_pointer(tag);
        let cmp = format!("%lat.cmp{t}");
        let _ = writeln!(e.out, "  {cmp} = icmp eq i32 {status_name}, {code}");
        let sel = format!("%lat.tag{t}");
        match &current {
            None => {
                let _ = writeln!(e.out, "  {sel} = select i1 {cmp}, ptr {sym}, ptr null");
            }
            Some(prev) => {
                let _ = writeln!(e.out, "  {sel} = select i1 {cmp}, ptr {sym}, ptr {prev}");
            }
        }
        current = Some(sel);
    }
    let addr = gep_temp(e, block, 0);
    if let Some(tag_name) = current {
        let _ = writeln!(e.out, "  store ptr {tag_name}, ptr {addr}, align 8");
    }
}

/// `task.sleep(ns)`: register the wake on the virtual clock. The following
/// segment cut ends the tick; the scheduler reads the pend globals.
fn emit_sleep_call(e: &mut Emitter, args: &[(u32, LirTy)]) {
    let Some((ns, ty)) = args.first() else {
        e.fail("`task.sleep` needs one duration argument");
        return;
    };
    let f = e.need_intrinsic("lat_sleep_ns", "void", &["i64"]);
    let operand = match ty {
        LirTy::Int { bits: 64, .. } => format!("%v{ns}"),
        _ => {
            let Some(tmp) = e.fresh_value() else {
                e.fail("no fresh SSA id for a sleep duration");
                return;
            };
            let conv = match ty {
                LirTy::Int { signed: true, .. } => "sext",
                _ => "zext",
            };
            let _ = writeln!(e.out, "  %v{tmp} = {conv} {} %v{ns} to i64", ir_ty(ty));
            format!("%v{tmp}")
        }
    };
    let _ = writeln!(e.out, "  call void @{f}(i64 {operand})");
}

/// `chan.bounded(cap) -> (Sender, Receiver)`: one runtime id, stored twice.
fn emit_chan_call(
    e: &mut Emitter,
    op: &str,
    args: &[(u32, LirTy)],
    rets: &[LirTy],
    dst: Option<u32>,
) {
    let arg0 = |i: usize| -> Option<(u32, LirTy)> { args.get(i).cloned() };
    match op {
        "bounded" => {
            let Some((cap, _)) = arg0(0) else {
                e.fail("`chan.bounded` needs a capacity");
                return;
            };
            let Some(block) = enum_result_block(e, rets, dst) else {
                return;
            };
            let f = e.need_intrinsic("lat_chan_bounded", "i64", &["i64"]);
            let Some(id) = e.fresh_value() else {
                e.fail("no fresh SSA id for a channel id");
                return;
            };
            let _ = writeln!(e.out, "  %v{id} = call i64 @{f}(i64 %v{cap})");
            for offset in [0u32, 8] {
                let addr = gep_temp(e, &block, offset);
                let _ = writeln!(e.out, "  store i64 %v{id}, ptr {addr}, align 8");
            }
        }
        "send" | "try_send" => {
            let blocking = op == "send";
            let (Some((tx, _)), Some((value, ty))) = (arg0(0), arg0(1)) else {
                e.fail("`chan.send` needs a sender and a value");
                return;
            };
            let Some(block) = enum_result_block(e, rets, dst) else {
                return;
            };
            let len = ty.size().unwrap_or(8).max(1);
            let Some(src) = value_address(e, value, &ty) else {
                e.fail("no address for a channel value");
                return;
            };
            let f = e.need_intrinsic("lat_chan_send", "i32", &["i64", "ptr", "i64", "i1"]);
            let Some(status) = e.fresh_value() else {
                e.fail("no fresh SSA id for a send status");
                return;
            };
            let _ = writeln!(
                e.out,
                "  %v{status} = call i32 @{f}(i64 %v{tx}, ptr {src}, i64 {len}, i1 {})",
                blocking as i32
            );
            // Tag: 0 Ok, 1 Pending (the lowering branches on it), else Err.
            store_status_tag(
                e,
                &block,
                &format!("%v{status}"),
                &[(0, "Ok"), (1, "Pending"), (2, "Err")],
            );
            // The Err payload is `(value, ChanErr)`: value bytes at +8, the
            // `ChanErr` tag pointer after the value (aligned to 8, the tuple
            // rule the lowered `Field` offsets follow). Written
            // unconditionally; only the Err arm reads them.
            let vaddr = gep_temp(e, &block, 8);
            emit_memcpy(e, &vaddr, &src, u64::from(len));
            let kaddr = gep_temp(e, &block, 8 + align_up_u32(len, 8));
            let t = e.fresh_temp().unwrap_or(0);
            let closed = e.symbol_pointer("Closed");
            let full = e.symbol_pointer("Full");
            let _ = writeln!(e.out, "  %lat.err{t} = icmp eq i32 %v{status}, 2");
            let _ = writeln!(
                e.out,
                "  %lat.kind{t} = select i1 %lat.err{t}, ptr {closed}, ptr {full}"
            );
            let _ = writeln!(e.out, "  store ptr %lat.kind{t}, ptr {kaddr}, align 8");
        }
        "recv" | "try_recv" => {
            let blocking = op == "recv";
            let Some((rx, _)) = arg0(0) else {
                e.fail("`chan.recv` needs a receiver");
                return;
            };
            let Some(block) = enum_result_block(e, rets, dst) else {
                return;
            };
            let cap = rets
                .first()
                .and_then(|t| t.size())
                .unwrap_or(16)
                .saturating_sub(8);
            let paddr = gep_temp(e, &block, 8);
            let f = e.need_intrinsic("lat_chan_recv", "i32", &["i64", "ptr", "i64", "i1"]);
            let Some(status) = e.fresh_value() else {
                e.fail("no fresh SSA id for a recv status");
                return;
            };
            let _ = writeln!(
                e.out,
                "  %v{status} = call i32 @{f}(i64 %v{rx}, ptr {paddr}, i64 {cap}, i1 {})",
                blocking as i32
            );
            // Tag: 0 Some(payload already written at +8), 1 Pending, else None.
            store_status_tag(
                e,
                &block,
                &format!("%v{status}"),
                &[(0, "Some"), (1, "Pending"), (2, "None")],
            );
        }
        "clone_tx" => {
            let Some((tx, _)) = arg0(0) else {
                e.fail("`chan.clone_tx` needs a sender");
                return;
            };
            let f = e.need_intrinsic("lat_chan_clone_tx", "void", &["i64"]);
            let _ = writeln!(e.out, "  call void @{f}(i64 %v{tx})");
            if let Some(d) = dst {
                if let Some(ty) = rets.first() {
                    e.types.insert(d, ty.clone());
                }
                let _ = writeln!(e.out, "  %v{d} = add i64 %v{tx}, 0");
            }
        }
        "close_tx" | "close_rx" => {
            let Some((h, _)) = arg0(0) else {
                e.fail("channel close needs a handle");
                return;
            };
            let f = e.need_intrinsic(
                if op == "close_tx" {
                    "lat_chan_close_tx"
                } else {
                    "lat_chan_close_rx"
                },
                "void",
                &["i64"],
            );
            let _ = writeln!(e.out, "  call void @{f}(i64 %v{h})");
        }
        _ => {
            e.fail(format!("unknown channel primitive `chan.{op}`"));
        }
    }
}

/// Render reactor call argument `i` as an `i64` SSA operand,
/// widening narrow integers (the listen port is u16 — i16 in SSA,
/// i64 in the C ABI).
fn net_i64_arg(e: &mut Emitter, args: &[(u32, LirTy)], i: usize) -> Option<String> {
    let (v, ty) = args.get(i)?;
    match ty {
        LirTy::Int { bits, signed } if *bits < 64 => {
            let w = e.fresh_value()?;
            let op = if *signed { "sext" } else { "zext" };
            let _ = writeln!(e.out, "  %v{w} = {op} i{bits} %v{v} to i64");
            Some(format!("i64 %v{w}"))
        }
        _ => Some(format!("i64 %v{v}")),
    }
}

/// Reactor primitives (REACTOR.md §2/§3/§6): the R1 VM fake's native
/// twin is the R2 epoll backend in the hosted runtime. The C ABI
/// mirrors `lat_chan_*`: status 0 = Some (payload written at
/// block+8), 1 = Pending (the primitive set the LAT_PEND_NET
/// globals), 2 = None. `script_*`/`set_slow` script the fake only
/// and are refused here — the native leg talks to real sockets.
fn emit_net_call(
    e: &mut Emitter,
    op: &str,
    args: &[(u32, LirTy)],
    rets: &[LirTy],
    dst: Option<u32>,
) {
    let arg0 = |i: usize| -> Option<u32> { args.get(i).map(|(v, _)| *v) };
    match op {
        "setup" => {
            let rendered: Vec<String> = (0..5).filter_map(|i| net_i64_arg(e, args, i)).collect();
            if rendered.len() != 5 {
                e.fail("`net.setup` needs five sizes");
                return;
            }
            let f = e.need_intrinsic(
                "lat_net_setup",
                "void",
                &["i64", "i64", "i64", "i64", "i64"],
            );
            let joined = rendered.join(", ");
            let _ = writeln!(e.out, "  call void @{f}({joined})");
        }
        "listen" => {
            let Some(port) = net_i64_arg(e, args, 0) else {
                e.fail("`net.listen` needs a port");
                return;
            };
            let f = e.need_intrinsic("lat_net_listen", "i64", &["i64"]);
            let Some(d) = dst else { return };
            if let Some(ty) = rets.first() {
                e.types.insert(d, ty.clone());
            }
            let _ = writeln!(e.out, "  %v{d} = call i64 @{f}({port})");
        }
        "accept" | "try_accept" | "recv" | "try_recv" => {
            let blocking = !op.starts_with("try_");
            let Some(h) = arg0(0) else {
                e.fail("`net.accept`/`net.recv` need a handle");
                return;
            };
            let Some(block) = enum_result_block(e, rets, dst) else {
                return;
            };
            let paddr = gep_temp(e, &block, 8);
            let fname = if op.contains("accept") {
                "lat_net_accept"
            } else {
                "lat_net_recv"
            };
            let f = e.need_intrinsic(fname, "i32", &["i64", "ptr", "i1"]);
            let Some(status) = e.fresh_value() else {
                e.fail("no fresh SSA id for a reactor status");
                return;
            };
            let _ = writeln!(
                e.out,
                "  %v{status} = call i32 @{f}(i64 %v{h}, ptr {paddr}, i1 {})",
                blocking as i32
            );
            store_status_tag(
                e,
                &block,
                &format!("%v{status}"),
                &[(0, "Some"), (1, "Pending"), (2, "None")],
            );
        }
        "send" | "try_send" => {
            let blocking = op == "send";
            let (Some(h), Some((data, ty))) = (arg0(0), args.get(1).cloned()) else {
                e.fail("`net.send` needs a connection and bytes");
                return;
            };
            let Some(block) = enum_result_block(e, rets, dst) else {
                return;
            };
            let Some((ptr_arg, len_arg)) = text_parts(e, data, &ty) else {
                return;
            };
            let paddr = gep_temp(e, &block, 8);
            let f = e.need_intrinsic("lat_net_send", "i32", &["i64", "ptr", "i64", "i1", "ptr"]);
            let Some(status) = e.fresh_value() else {
                e.fail("no fresh SSA id for a reactor status");
                return;
            };
            let _ = writeln!(
                e.out,
                "  %v{status} = call i32 @{f}(i64 %v{h}, {ptr_arg}, {len_arg}, i1 {}, ptr {paddr})",
                blocking as i32
            );
            store_status_tag(
                e,
                &block,
                &format!("%v{status}"),
                &[(0, "Some"), (1, "Pending"), (2, "None")],
            );
        }
        "slot_len" | "acc_len" | "acc_free" | "send_acc_len" | "pool_free" | "conn_generation" => {
            let fname = format!("lat_net_{op}");
            let arity = if op == "pool_free" { 0 } else { 1 };
            let params: &[&str] = if arity == 0 { &[] } else { &["i64"] };
            let f = e.need_intrinsic(&fname, "i64", params);
            let rendered: Vec<String> =
                (0..arity).filter_map(|i| net_i64_arg(e, args, i)).collect();
            if rendered.len() != arity {
                e.fail("reactor query is missing its argument");
                return;
            }
            let joined = rendered.join(", ");
            match dst {
                Some(d) => {
                    if let Some(ty) = rets.first() {
                        e.types.insert(d, ty.clone());
                    }
                    let _ = writeln!(e.out, "  %v{d} = call i64 @{f}({joined})");
                }
                None => {
                    let _ = writeln!(e.out, "  call i64 @{f}({joined})");
                }
            }
        }
        "evict" => {
            let (Some(h), Some(slot), Some(from), Some(to)) = (arg0(0), arg0(1), arg0(2), arg0(3))
            else {
                e.fail("`net.evict` needs (conn, slot, from, to)");
                return;
            };
            let f = e.need_intrinsic("lat_net_evict", "i64", &["i64", "i64", "i64", "i64"]);
            match dst {
                Some(d) => {
                    if let Some(ty) = rets.first() {
                        e.types.insert(d, ty.clone());
                    }
                    let _ = writeln!(
                        e.out,
                        "  %v{d} = call i64 @{f}(i64 %v{h}, i64 %v{slot}, i64 %v{from}, i64 %v{to})"
                    );
                }
                None => {
                    let _ = writeln!(
                        e.out,
                        "  call i64 @{f}(i64 %v{h}, i64 %v{slot}, i64 %v{from}, i64 %v{to})"
                    );
                }
            }
        }
        "slot_at" | "acc_at" => {
            let (Some(h), Some(off), Some(len)) = (arg0(0), arg0(1), arg0(2)) else {
                e.fail("`net.slot_at`/`net.acc_at` need (handle, off, len)");
                return;
            };
            let fname = if op == "slot_at" {
                "lat_net_slot_ptr"
            } else {
                "lat_net_acc_ptr"
            };
            let f = e.need_intrinsic(fname, "ptr", &["i64", "i64", "i64"]);
            let Some(pv) = e.fresh_value() else {
                e.fail("no fresh SSA id for a reactor slice pointer");
                return;
            };
            let _ = writeln!(
                e.out,
                "  %v{pv} = call ptr @{f}(i64 %v{h}, i64 %v{off}, i64 %v{len})"
            );
            let Some(d) = dst else { return };
            if let Some(ty) = rets.first() {
                e.types.insert(d, ty.clone());
            }
            let Some(tag) = e.fresh_temp() else {
                e.fail("no fresh temp for a reactor slice");
                return;
            };
            let _ = writeln!(
                e.out,
                "  %lat.np{tag} = insertvalue {{ ptr, i64 }} undef, ptr %v{pv}, 0"
            );
            let _ = writeln!(
                e.out,
                "  %v{d} = insertvalue {{ ptr, i64 }} %lat.np{tag}, i64 %v{len}, 1"
            );
        }
        "release" | "close" => {
            let Some(h) = arg0(0) else {
                e.fail("reactor release/close needs a handle");
                return;
            };
            let fname = if op == "release" {
                "lat_net_release"
            } else {
                "lat_net_close"
            };
            let f = e.need_intrinsic(fname, "void", &["i64"]);
            let _ = writeln!(e.out, "  call void @{f}(i64 %v{h})");
        }
        "acc_drop" => {
            let (Some(h), Some(n)) = (arg0(0), arg0(1)) else {
                e.fail("`net.acc_drop` needs (conn, n)");
                return;
            };
            let f = e.need_intrinsic("lat_net_acc_drop", "void", &["i64", "i64"]);
            let _ = writeln!(e.out, "  call void @{f}(i64 %v{h}, i64 %v{n})");
        }
        "script_accept" | "script_arrive" | "script_close" | "script_send_done" | "set_slow" => {
            e.fail(format!(
                "`net::{op}` scripts the R1 VM fake reactor; the native leg (R2) uses real sockets — remove the call or run under `lat run`"
            ));
        }
        _ => {
            e.fail(format!("unknown reactor primitive `net.{op}`"));
        }
    }
}

/// `nursery.enter`/`exit`/`join` and the spawn/pump registrations.
fn emit_nursery_call(
    e: &mut Emitter,
    target: &str,
    args: &[(u32, LirTy)],
    rets: &[LirTy],
    dst: Option<u32>,
) {
    match target {
        "nursery.enter" => {
            let f = e.need_intrinsic("lat_nursery_enter", "i64", &[]);
            if let Some(d) = dst {
                if let Some(ty) = rets.first() {
                    e.types.insert(d, ty.clone());
                }
                let _ = writeln!(e.out, "  %v{d} = call i64 @{f}()");
            } else {
                let _ = writeln!(e.out, "  call i64 @{f}()");
            }
        }
        "nursery.exit" => {
            let f = e.need_intrinsic("lat_nursery_exit", "void", &[]);
            let _ = writeln!(e.out, "  call void @{f}()");
        }
        "nursery.join" => {
            let Some((task, _)) = args.first().cloned() else {
                e.fail("`nursery.join` needs a task handle");
                return;
            };
            let Some(block) = enum_result_block(e, rets, dst) else {
                return;
            };
            let cap = rets
                .first()
                .and_then(|t| t.size())
                .unwrap_or(16)
                .saturating_sub(8);
            let paddr = gep_temp(e, &block, 8);
            let f = e.need_intrinsic("lat_nursery_join", "i32", &["i64", "ptr", "i64"]);
            let Some(status) = e.fresh_value() else {
                e.fail("no fresh SSA id for a join status");
                return;
            };
            let _ = writeln!(
                e.out,
                "  %v{status} = call i32 @{f}(i64 %v{task}, ptr {paddr}, i64 {cap})"
            );
            // Tag: 0 Ready(payload copied at +8), else Pending.
            store_status_tag(
                e,
                &block,
                &format!("%v{status}"),
                &[(0, "Ready"), (1, "Pending")],
            );
        }
        _ => {
            let (name, payload) = if let Some(n) = target.strip_prefix("nursery.spawn:") {
                (n, &args[1.min(args.len())..])
            } else if let Some(n) = target.strip_prefix("nursery.pump:") {
                (n, &args[2.min(args.len())..])
            } else {
                e.fail(format!("unknown nursery primitive `{target}`"));
                return;
            };
            let is_pump = target.starts_with("nursery.pump:");
            let Some(sig) = e.poll_sigs.get(name).cloned() else {
                e.fail(format!("nursery target `{name}` is not a known function"));
                return;
            };
            let arg_tys: Vec<LirTy> = payload.iter().map(|(_, t)| t.clone()).collect();
            let Some((args_size, layout)) = multi_return_layout(&arg_tys) else {
                e.fail(format!("nursery target `{name}` arguments have no layout"));
                return;
            };
            let Some(buf) = e.fresh_value() else {
                e.fail("no fresh SSA id for nursery arguments");
                return;
            };
            e.spill(format!(
                "%v{buf} = alloca i8, i64 {}, align 64 ; nursery args",
                args_size.max(1)
            ));
            for ((value, ty), (offset, _)) in payload.iter().zip(layout.iter()) {
                let addr = gep_temp(e, &format!("%v{buf}"), *offset);
                pack_into(e, &addr, *value, ty);
            }
            let f = e.need_intrinsic(
                "lat_nursery_spawn",
                "i64",
                &["ptr", "ptr", "i64", "i64", "i64", "i64", "i64"],
            );
            let pump_tx = if is_pump {
                match args.get(1) {
                    Some((tx, _)) => format!("%v{tx}"),
                    None => "-1".to_string(),
                }
            } else {
                "-1".to_string()
            };
            let id_name = match dst {
                Some(d) => {
                    if let Some(ty) = rets.first() {
                        e.types.insert(d, ty.clone());
                    }
                    format!("%v{d}")
                }
                None => match e.fresh_value() {
                    Some(v) => format!("%v{v}"),
                    None => {
                        e.fail("no fresh SSA id for a nursery handle");
                        return;
                    }
                },
            };
            let _ = writeln!(
                e.out,
                "  {id_name} = call i64 @{f}(ptr @{}, ptr %v{buf}, i64 {}, i64 {}, i64 {}, i64 {}, i64 {})",
                sig.tick, args_size, sig.out_size, sig.yielded_size, sig.state_size,
                pump_tx
            );
        }
    }
}

/// A plain call to a poll function: pack the argument image, allocate a
/// fresh (zeroed) state, and run the function to completion through the
/// scheduler — `Machine::call` on an `is_poll` target, mirrored. The result
/// image is then read back under the ordinary call-result rules.
fn emit_poll_call(
    e: &mut Emitter,
    sig: &PollSig,
    args: &[(u32, LirTy)],
    rets: &[LirTy],
    dst: Option<u32>,
) {
    let arg_tys: Vec<LirTy> = args.iter().map(|(_, t)| t.clone()).collect();
    let Some((args_size, layout)) = multi_return_layout(&arg_tys) else {
        e.fail("poll call arguments have no computable layout");
        return;
    };
    let memzero = |e: &mut Emitter, slot: u32, size: u32| {
        let m = e.need_intrinsic("llvm.memset.p0.i64", "void", &["ptr", "i8", "i64", "i1"]);
        let _ = writeln!(
            e.out,
            "  call void @{m}(ptr %v{slot}, i8 0, i64 {size}, i1 false)"
        );
    };
    let Some(buf) = e.fresh_value() else {
        e.fail("no fresh SSA id for poll arguments");
        return;
    };
    e.spill(format!(
        "%v{buf} = alloca i8, i64 {}, align 64 ; poll args",
        args_size.max(1)
    ));
    for ((value, ty), (offset, _)) in args.iter().zip(layout.iter()) {
        let addr = gep_temp(e, &format!("%v{buf}"), *offset);
        pack_into(e, &addr, *value, ty);
    }
    let Some(state) = e.fresh_value() else {
        e.fail("no fresh SSA id for poll state");
        return;
    };
    e.spill(format!(
        "%v{state} = alloca i8, i64 {}, align 8 ; poll state",
        sig.state_size.max(8)
    ));
    memzero(e, state, sig.state_size.max(8));
    // The results image: a single aggregate result *is* its block (the
    // internal-aggregate rule); multi-results likewise hand the caller the
    // image pointer; a single scalar is loaded back out below.
    let single_struct = matches!(rets, [LirTy::Struct { .. }]);
    let out_name: String = if single_struct {
        match dst {
            Some(d) => {
                e.types.insert(d, rets[0].clone());
                e.spill(format!(
                    "%v{d} = alloca i8, i64 {}, align 64 ; poll out",
                    sig.out_size.max(1)
                ));
                format!("%v{d}")
            }
            None => match e.fresh_value() {
                Some(slot) => {
                    e.spill(format!(
                        "%v{slot} = alloca i8, i64 {}, align 64 ; poll out",
                        sig.out_size.max(1)
                    ));
                    format!("%v{slot}")
                }
                None => {
                    e.fail("no fresh SSA id for poll results");
                    return;
                }
            },
        }
    } else {
        match e.fresh_value() {
            Some(slot) => {
                e.spill(format!(
                    "%v{slot} = alloca i8, i64 {}, align 64 ; poll out",
                    sig.out_size.max(1)
                ));
                if rets.len() > 1 {
                    if let Some(d) = dst {
                        e.types.insert(
                            d,
                            LirTy::Ptr {
                                to: Box::new(LirTy::int(8, false)),
                                mutable: false,
                            },
                        );
                    }
                }
                format!("%v{slot}")
            }
            None => {
                e.fail("no fresh SSA id for poll results");
                return;
            }
        }
    };
    let Some(yielded) = e.fresh_value() else {
        e.fail("no fresh SSA id for poll yields");
        return;
    };
    e.spill(format!(
        "%v{yielded} = alloca i8, i64 {}, align 8 ; poll yielded",
        sig.yielded_size.max(8)
    ));
    let run = e.need_intrinsic("lat_run_poll", "void", &["ptr", "ptr", "ptr", "ptr", "ptr"]);
    let _ = writeln!(
        e.out,
        "  call void @{run}(ptr @{}, ptr %v{state}, ptr %v{buf}, ptr {out_name}, ptr %v{yielded})",
        sig.tick
    );
    if !single_struct && rets.len() == 1 {
        let ty = &rets[0];
        if let Some(d) = dst {
            e.types.insert(d, ty.clone());
            if matches!(ty, LirTy::Slice { .. }) {
                let _ = writeln!(
                    e.out,
                    "  %v{d} = load {{ ptr, i64 }}, ptr {out_name}, align 8"
                );
            } else {
                let _ = writeln!(
                    e.out,
                    "  %v{d} = load {}, ptr {out_name}, align {}",
                    ir_ty(ty),
                    ty.align().unwrap_or(1).max(1)
                );
            }
        }
    } else if rets.len() > 1 {
        if let Some(d) = dst {
            // The caller reads the image through the pointer the ordinary
            // multi-return path would have produced: name the slot by `dst`
            // via a copy of the pointer value.
            let _ = writeln!(e.out, "  %v{d} = add ptr {out_name}, 0");
            e.types.insert(
                d,
                LirTy::Ptr {
                    to: Box::new(LirTy::int(8, false)),
                    mutable: false,
                },
            );
        }
    }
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
        // D-93 option (b), native leg. A `FnPtr` word is the function's address
        // (`ptrtoint`), and a call through it is an LLVM indirect call whose
        // type is the call site's own argument and result types. That type is
        // only sound because `check_fn_values` proved, for the whole program,
        // that every function whose address is taken has exactly this
        // signature; a mismatching program is refused before emission.
        LirInstr::FnAddr { symbol, ty } => {
            let v = d("fn_addr");
            let sym = e.symbol(symbol);
            let _ = writeln!(e.out, "  {v} = ptrtoint ptr @{sym} to {}", ir_ty(ty));
            if let Some(dst) = dst {
                e.types.insert(dst, ty.clone());
            }
        }
        LirInstr::CallValue { callee, args, rets } => {
            let fp = format!("%fp{tag}");
            let _ = writeln!(e.out, "  {fp} = inttoptr i64 %v{callee} to ptr");
            let a: Vec<String> = args
                .iter()
                .map(|(x, ty)| format!("{} %v{x}", ir_ty(ty)))
                .collect();
            match rets.as_slice() {
                [] => {
                    let _ = writeln!(e.out, "  call void {fp}({})", a.join(", "));
                }
                [ret] => {
                    let v = d("call_value");
                    if let Some(dst) = dst {
                        e.types.insert(dst, ret.clone());
                    }
                    let _ = writeln!(e.out, "  {v} = call {} {fp}({})", ir_ty(ret), a.join(", "));
                }
                _ => e.fail("an indirect call with several results has no native form yet"),
            }
        }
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
                (lattice_ast::core::LitVal::Float(f), LirTy::Float { kind: FloatTy::F16 }) => {
                    let _ = writeln!(
                        e.out,
                        "  {v}_wide = bitcast i64 {} to double",
                        f.to_bits() as i64
                    );
                    let _ = writeln!(e.out, "  {v} = fptrunc double {v}_wide to half");
                }
                (
                    lattice_ast::core::LitVal::Float(f),
                    LirTy::Float {
                        kind: FloatTy::BF16,
                    },
                ) => {
                    let _ = writeln!(
                        e.out,
                        "  {v}_wide = bitcast i64 {} to double",
                        f.to_bits() as i64
                    );
                    let _ = writeln!(e.out, "  {v} = fptrunc double {v}_wide to bfloat");
                }
                (lattice_ast::core::LitVal::Float(f), LirTy::Float { kind: FloatTy::F32 }) => {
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
                // A copy must not compute: `fadd %v, 0.0` turns -0 into +0 and
                // can quiet a signalling NaN, which the VM's plain value copy
                // preserves (VM != LLVM on both). An identity bitcast moves
                // the bits and nothing else — the same reason the constant
                // arm above materialises floats by bitcast.
                LirTy::Float { .. } => format!("bitcast {0} %v{v} to {0}", ir_ty(&t)),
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
                    // Signed division: `MIN / -1` overflows, and a plain
                    // `sdiv` is poison there while the VM traps (checked
                    // arithmetic, §11.2). There is no DivOverflow
                    // obligation to discharge — divisor-zero is
                    // contractual and fully static (D-58 audit) — so the
                    // check is operational and always on, in the trap
                    // helper the `*Trap` ops already use.
                    let helper = e.trap_helper(TrapHelperOp::Div, ty);
                    let _ = writeln!(
                        e.out,
                        "  {v} = call {it} @{helper}({it} %v{lhs}, {it} %v{rhs})"
                    );
                    return;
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
            // The emitted SSA type of the source is authoritative: erasure
            // occasionally declares a wider `from` than the value was emitted
            // with (a `chan.send` Err payload field read at its layout width,
            // then cast), and LLVM must convert from the type the value
            // actually has or the module does not assemble.
            let from_recorded = e.types.get(value).cloned();
            let from_holder;
            let from = match &from_recorded {
                // Only a same-family width correction: a recorded type from
                // another family (a synthetic fixture's parameter, say) must
                // not turn a float->int saturating cast into a trunc.
                Some(recorded)
                    if ir_ty(recorded) != ir_ty(from)
                        && matches!(
                            (recorded, from),
                            (LirTy::Int { .. }, LirTy::Int { .. })
                                | (LirTy::Float { .. }, LirTy::Float { .. })
                        ) =>
                {
                    from_holder = recorded.clone();
                    &from_holder
                }
                _ => from,
            };
            let (fi, ti) = (ir_ty(from), ir_ty(to));
            // `f16` and `bf16` are incomparable formats (D-13): neither holds
            // the other's values, and LLVM has no direct conversion between
            // them. Route through `f32`, which represents both exactly, so
            // the only rounding is the final narrowing.
            if let (
                LirTy::Float {
                    kind: from_kind @ (FloatTy::F16 | FloatTy::BF16),
                },
                LirTy::Float {
                    kind: to_kind @ (FloatTy::F16 | FloatTy::BF16),
                },
            ) = (from, to)
            {
                if from_kind != to_kind {
                    let Some(temp) = e.fresh_temp() else {
                        e.fail("no fresh temporary name for a float cast");
                        return;
                    };
                    let wide = format!("%cast_wide{temp}");
                    e.emit_translated(
                        format!("{wide} = fpext {fi} %v{value} to float"),
                        crate::translate::float_cast(
                            *from_kind,
                            FloatTy::F32,
                            crate::translate::Cast {
                                from: &fi,
                                to: "float",
                            },
                        ),
                    );
                    e.emit_translated(
                        format!("{v} = fptrunc float {wide} to {ti}"),
                        crate::translate::float_cast(
                            FloatTy::F32,
                            *to_kind,
                            crate::translate::Cast {
                                from: "float",
                                to: &ti,
                            },
                        ),
                    );
                    return;
                }
            }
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
                (LirTy::Float { kind: from_kind }, LirTy::Float { kind: to_kind }) => {
                    if from_kind == to_kind {
                        format!("bitcast {fi} %v{value} to {ti}")
                    } else if crate::translate::float_widens(*from_kind, *to_kind) {
                        format!("fpext {fi} %v{value} to {ti}")
                    } else {
                        format!("fptrunc {fi} %v{value} to {ti}")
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
                (LirTy::Float { kind: from_kind }, LirTy::Float { kind: to_kind }) => {
                    let ir = crate::translate::Cast { from: &fi, to: &ti };
                    crate::translate::float_cast(*from_kind, *to_kind, ir)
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
        LirInstr::CopyArr { src, ty } => {
            // A deep array copy (D-132): the length is closed in the type, so the
            // byte count is a constant here and the VM copies the same number.
            let v = d("copy_arr");
            if let Some(dst) = dst {
                e.types.insert(dst, ty.clone());
            }
            let size = u64::from(ty.size().unwrap_or(1).max(1));
            let f = e.need_intrinsic("lat_alloc", "ptr", &["i64"]);
            let _ = writeln!(e.out, "  {v} = call ptr @{f}(i64 {size})");
            let source = operand_ptr(e, *src, &tag);
            emit_memcpy(e, &v, &source, size);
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
            e.spill(format!(
                "{v} = alloca i8, i64 {size}, align 64 ; nargs {nargs}"
            ));
            for (field_index, (value, field)) in args.iter().zip(fields.iter()).enumerate() {
                let field_ty = &field.ty;
                let _ = writeln!(
                    e.out,
                    "  %aggfield{tag}_{field_index} = getelementptr inbounds i8, ptr {v}, i64 {}",
                    field.offset
                );
                if is_inline_aggregate(field_ty) {
                    emit_memcpy(
                        e,
                        &format!("%aggfield{tag}_{field_index}"),
                        &format!("%v{value}"),
                        u64::from(field_ty.size().unwrap_or(8)),
                    );
                } else {
                    let _ = writeln!(
                        e.out,
                        "  store {} %v{value}, ptr %aggfield{tag}_{field_index}, align {}",
                        ir_ty(field_ty),
                        field_ty.align().unwrap_or(1).max(1)
                    );
                }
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
            address,
        } => {
            let v = d("field");
            if let Some(dst) = dst {
                e.types.insert(dst, ty.clone());
            }
            if *address || is_inline_aggregate(ty) {
                // The subobject stays where it was constructed; a chained
                // field reads through this address. `address` is a borrow
                // of the field (`&h.inner`): the result is the field's
                // storage itself, never the word stored in it (D-31).
                let _ = writeln!(
                    e.out,
                    "  {v} = getelementptr inbounds i8, ptr %v{base}, i64 {off}",
                    off = offset
                );
            } else {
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
            }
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
            if is_inline_aggregate(ty) {
                emit_memcpy(
                    e,
                    &format!("%fsoff{tag}"),
                    &format!("%v{value}"),
                    u64::from(ty.size().unwrap_or(8)),
                );
            } else {
                let _ = writeln!(
                    e.out,
                    "  store {} %v{value}, ptr %fsoff{tag}, align {}",
                    ir_ty(ty),
                    ty.align().unwrap_or(1).max(1)
                );
            }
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
        LirInstr::FfiCall {
            symbol,
            args,
            params,
            modes,
            rets,
            outs,
            passes,
            ..
        } => {
            // A certified bind call (§7.2, D-105): AOT emits a direct
            // `declare` + call to the C symbol, and the driver links
            // `-l<lib>` (`driver::build`). Marshalling mirrors the VM
            // (`ffi_mode` in erasure decides per parameter), so the
            // executors cannot drift apart on shapes.
            let ret0 = rets.first().cloned().unwrap_or(LirTy::Unit);
            // Lowering refuses these shapes; this is the backstop that
            // keeps a hand-built program from emitting nonsense IR.
            let unshaped = |t: &LirTy| {
                matches!(
                    t,
                    LirTy::Struct { .. }
                        | LirTy::Slice { .. }
                        | LirTy::Arr { .. }
                        | LirTy::Fn { .. }
                ) || matches!(t, LirTy::Float { kind } if matches!(kind, FloatTy::F16 | FloatTy::BF16))
            };
            if unshaped(&ret0) {
                e.fail(format!(
                    "ffi {symbol}: return shape {ret0:?} is not dispatched"
                ));
                return;
            }
            for (i, t) in params.iter().enumerate() {
                if unshaped(t) {
                    e.fail(format!(
                        "ffi {symbol}: parameter {i} shape {t:?} is not dispatched"
                    ));
                    return;
                }
            }
            let ir_ret = match &ret0 {
                LirTy::Unit => "void".to_string(),
                // C `_Bool` returns in a byte; the LIR value is `i1`.
                LirTy::Bool => "i8".to_string(),
                t => ir_ty(t),
            };
            let param_tys: Vec<String> = params
                .iter()
                .map(|t| {
                    if matches!(t, LirTy::Bool) {
                        "i1".to_string()
                    } else {
                        ir_ty(t)
                    }
                })
                .collect();
            e.declare(
                symbol,
                &ir_ret,
                &param_tys.iter().map(String::as_str).collect::<Vec<_>>(),
            );
            // Caller-argument mapping (`#[out]` parameters have none),
            // exactly as the VM computes it.
            let mut arg_of_param: Vec<Option<usize>> = Vec::with_capacity(params.len());
            let mut next = 0usize;
            for i in 0..params.len() {
                if outs.contains(&(i as u32)) {
                    arg_of_param.push(None);
                } else {
                    arg_of_param.push(Some(next));
                    next += 1;
                }
            }
            // Out buffers: entry-block allocas, zeroed before the call.
            let mut out_bufs: BTreeMap<u32, String> = BTreeMap::new();
            if !outs.is_empty() {
                let memset =
                    e.need_intrinsic("llvm.memset.p0.i64", "void", &["ptr", "i8", "i64", "i1"]);
                for &oi in outs {
                    let pointee = match &params[oi as usize] {
                        LirTy::Ptr { to, .. } => (**to).clone(),
                        _ => {
                            e.fail(format!("ffi {symbol}: out parameter {oi} is not a pointer"));
                            return;
                        }
                    };
                    let size = pointee.size().unwrap_or(8).max(1);
                    let align = pointee.align().unwrap_or(8).max(1);
                    let buf = format!("%ffi.out{tag}.{oi}");
                    e.spill(format!("{buf} = alloca i8, i64 {size}, align {align}"));
                    let _ = writeln!(
                        e.out,
                        "  call void @{memset}(ptr {buf}, i8 0, i64 {size}, i1 false)"
                    );
                    out_bufs.insert(oi, buf);
                }
            }
            let mut call_args: Vec<String> = Vec::with_capacity(params.len());
            for i in 0..params.len() {
                if outs.contains(&(i as u32)) {
                    call_args.push(format!("ptr {}", out_bufs[&(i as u32)]));
                    continue;
                }
                let ai = arg_of_param[i].expect("caller argument");
                let operand = args[ai];
                match modes.get(i).copied().unwrap_or(FfiParamMode::Value) {
                    FfiParamMode::Value => {
                        call_args.push(format!("{} %v{operand}", param_tys[i]));
                    }
                    FfiParamMode::PtrDirect => {
                        call_args.push(format!("ptr %v{operand}"));
                    }
                    FfiParamMode::HandleDeref => {
                        // The operand addresses the handle's cell; C
                        // wants the handle itself.
                        let t = format!("%ffi.handle{tag}.{i}");
                        let _ = writeln!(e.out, "  {t} = load i64, ptr %v{operand}, align 8");
                        call_args.push(format!("i64 {t}"));
                    }
                    FfiParamMode::RefCell => {
                        let pointee = match &params[i] {
                            LirTy::Ptr { to, .. } => (**to).clone(),
                            _ => {
                                e.fail(format!(
                                    "ffi {symbol}: parameter {i} is not a pointer cell"
                                ));
                                return;
                            }
                        };
                        let ity = ir_ty(&pointee);
                        let align = pointee.align().unwrap_or(8).max(1);
                        let cell = format!("%ffi.cell{tag}.{i}");
                        e.spill(format!("{cell} = alloca {ity}, align {align}"));
                        let _ = writeln!(
                            e.out,
                            "  store {ity} %v{operand}, ptr {cell}, align {align}"
                        );
                        call_args.push(format!("ptr {cell}"));
                    }
                }
            }
            // A `_Bool` return arrives as a byte, and a multi-slot
            // result is boxed into an aggregate named after the
            // destination; both name the raw call result apart from
            // `%v{dst}` so neither collides with it.
            let ret_ssa = if ir_ret == "void" {
                let _ = writeln!(e.out, "  call void @{symbol}({})", call_args.join(", "));
                None
            } else {
                let v = if matches!(ret0, LirTy::Bool) || rets.len() > 1 {
                    format!("%ffi.ret{tag}")
                } else {
                    d("ffi")
                };
                let _ = writeln!(
                    e.out,
                    "  {v} = call {ir_ret} @{symbol}({})",
                    call_args.join(", ")
                );
                Some(v)
            };
            if rets.len() == 1 {
                if let Some(dst) = dst {
                    match &ret0 {
                        // A unit value has no IR representation of its own.
                        LirTy::Unit => {
                            e.types.insert(dst, LirTy::u64());
                            let _ = writeln!(e.out, "  %v{dst} = add i64 0, 0 ; unit");
                        }
                        LirTy::Bool => {
                            e.types.insert(dst, LirTy::Bool);
                            let src = ret_ssa.as_deref().unwrap_or("0");
                            let _ = writeln!(e.out, "  %v{dst} = trunc i8 {src} to i1");
                        }
                        _ => {
                            e.types.insert(dst, ret0.clone());
                        }
                    }
                }
            } else {
                let Some((size, slots)) = multi_return_layout(rets) else {
                    e.fail(format!("ffi {symbol}: result layout is not computable"));
                    return;
                };
                let slot = match dst {
                    Some(value) => value,
                    None => match e.fresh_value() {
                        Some(value) => value,
                        None => {
                            e.fail("no fresh SSA id for ffi result");
                            return;
                        }
                    },
                };
                let ptr = format!("%v{slot}");
                e.spill(format!(
                    "{ptr} = alloca i8, i64 {size}, align 64 ; ffi slots"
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
                // Slot 0: the C return value.
                if !matches!(ret0, LirTy::Unit) {
                    let (off0, ty0) = slots[0].clone();
                    let (val, ity) = if matches!(ret0, LirTy::Bool) {
                        let t = format!("%ffi.retb{tag}");
                        let _ = writeln!(
                            e.out,
                            "  {t} = trunc i8 {} to i1",
                            ret_ssa.as_deref().unwrap_or("0")
                        );
                        (t, "i1".to_string())
                    } else {
                        (ret_ssa.expect("return value"), ir_ty(&ty0))
                    };
                    let _ = writeln!(
                        e.out,
                        "  %ffi.slot{tag}.0 = getelementptr inbounds i8, ptr {ptr}, i64 {off0}"
                    );
                    let _ = writeln!(
                        e.out,
                        "  store {ity} {val}, ptr %ffi.slot{tag}.0, align {}",
                        ty0.align().unwrap_or(1).max(1)
                    );
                }
                // Out slots: load the scalar, copy the aggregate image.
                for (j, &oi) in outs.iter().enumerate() {
                    let idx = 1 + j;
                    let (off, ty) = slots[idx].clone();
                    let buf = out_bufs[&oi].clone();
                    let _ = writeln!(
                        e.out,
                        "  %ffi.slot{tag}.{idx} = getelementptr inbounds i8, ptr {ptr}, i64 {off}"
                    );
                    match &ty {
                        LirTy::Struct { size, .. } => {
                            emit_memcpy(
                                e,
                                &format!("%ffi.slot{tag}.{idx}"),
                                &buf,
                                u64::from(*size),
                            );
                        }
                        _ => {
                            let t = format!("%ffi.out{tag}.{idx}");
                            let _ = writeln!(
                                e.out,
                                "  {t} = load {}, ptr {buf}, align {}",
                                ir_ty(&ty),
                                ty.align().unwrap_or(8).max(1)
                            );
                            let _ = writeln!(
                                e.out,
                                "  store {} {t}, ptr %ffi.slot{tag}.{idx}, align {}",
                                ir_ty(&ty),
                                ty.align().unwrap_or(1).max(1)
                            );
                        }
                    }
                }
                // Pass-through slots: the argument SSA itself.
                for (j, &pi) in passes.iter().enumerate() {
                    let idx = 1 + outs.len() + j;
                    let (off, ty) = slots[idx].clone();
                    let ai = arg_of_param[pi as usize].expect("pass argument");
                    let operand = args[ai];
                    let _ = writeln!(
                        e.out,
                        "  %ffi.slot{tag}.{idx} = getelementptr inbounds i8, ptr {ptr}, i64 {off}"
                    );
                    let _ = writeln!(
                        e.out,
                        "  store {} %v{operand}, ptr %ffi.slot{tag}.{idx}, align {}",
                        ir_ty(&ty),
                        ty.align().unwrap_or(1).max(1)
                    );
                }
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
            if target == "__lat_io_write" {
                emit_io_write(e, args, dst);
                return;
            }
            if target == "task.sleep" {
                emit_sleep_call(e, args);
                return;
            }
            if let Some(operation) = target.strip_prefix("chan.") {
                emit_chan_call(e, operation, args, rets, dst);
                return;
            }
            if target.starts_with("nursery.") {
                emit_nursery_call(e, target, args, rets, dst);
                return;
            }
            if let Some(operation) = target.strip_prefix("net.") {
                emit_net_call(e, operation, args, rets, dst);
                return;
            }
            if let Some(sig) = e.poll_sigs.get(target).cloned() {
                if sig.is_poll {
                    // A plain call to a segmented function runs it to
                    // completion through the native scheduler (D-104 poll
                    // protocol), mirroring `Machine::call` on `is_poll`.
                    emit_poll_call(e, &sig, args, rets, dst);
                    return;
                }
            }
            if let Some(operation) = target.strip_prefix("__lat_derive_") {
                let operation = operation
                    .split_once(':')
                    .map_or(operation, |(operation, _)| operation)
                    .to_string();
                e.fail_derive(&operation);
                return;
            }
            let export_name = e.export_call_name(target);
            let sym = if let Some(name) = &export_name {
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
            let internal_aggregate = export_name.is_none()
                && e.internal_returns.get(target).is_some_and(|signature| {
                    matches!(signature.as_slice(), [LirTy::Struct { .. }])
                });
            let flattened_aggregate =
                export_return.is_none() && (internal_aggregate || *aggregate || rets.len() > 1);
            let result_slots = if flattened_aggregate {
                let Some(layout) = multi_return_layout(rets) else {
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
                        e.types.insert(dst, rets[0].clone());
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
        LirTy::Float { kind } => kind.name().into(),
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
        LirTerm::Yield { .. } => {
            // Stream yields are pump-driver cuts (D-104): a poll function
            // emits them through `emit_term_poll`; reaching the plain
            // emitter means erasure left a non-poll function with a cut.
            e.error = Some(
                Diagnostic::new(
                    ErrorCode::Backend,
                    Span::dummy(),
                    "stream yield reached the plain emitter (D-104): poll functions take the tick path, so this is an internal inconsistency, not a user program",
                )
                .with_subcode("SEGMENT_NATIVE"),
            );
            let _ = writeln!(e.out, "  unreachable");
        }
        LirTerm::Suspend { .. } => {
            // Segment cuts emit through `emit_term_poll` (D-104 native
            // poll protocol); reaching the plain emitter means erasure
            // left a non-poll function with a cut.
            e.error = Some(
                Diagnostic::new(
                    ErrorCode::Backend,
                    Span::dummy(),
                    "segment cut reached the plain emitter (D-104): poll functions take the tick path, so this is an internal inconsistency, not a user program",
                )
                .with_subcode("SEGMENT_NATIVE"),
            );
            let _ = writeln!(e.out, "  unreachable");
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
    declared: &std::collections::BTreeSet<String>,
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
            LirTy::Float { .. } => {}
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
    if f.is_poll {
        // The emitter may already have declared these for poll call sites in
        // the body; a second declaration is a clang error, so consult the set.
        if !declared.contains("lat_run_poll") {
            let _ = writeln!(out, "declare void @lat_run_poll(ptr, ptr, ptr, ptr, ptr)");
        }
        if !declared.contains("llvm.memset.p0.i64") {
            let _ = writeln!(out, "declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)");
        }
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
    let mut arg_values: Vec<(String, LirTy)> = Vec::new();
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
            LirTy::Float { kind: FloatTy::F32 } => {
                let _ = writeln!(
                    out,
                    "  %lat.arg{index} = fptrunc double %lat.raw{index} to float"
                );
                format!("%lat.arg{index}")
            }
            LirTy::Float { kind: FloatTy::F64 } => format!("%lat.raw{index}"),
            LirTy::Float { .. } => {
                let _ = writeln!(
                    out,
                    "  %lat.arg{index} = fptrunc double %lat.raw{index} to {}",
                    ir_ty(ty)
                );
                format!("%lat.arg{index}")
            }
            _ => unreachable!("parameter types were checked above"),
        };
        call_args.push(format!("{} {argument}", ir_ty(ty)));
        arg_values.push((argument, ty.clone()));
    }

    // A segmented entry runs through the native scheduler (D-104 poll
    // protocol) instead of a direct call: pack the converted scalars into
    // the argument image, zero a fresh state, and let the result branches
    // below read the outcome image exactly as they read a direct call's.
    let poll_tick = if f.is_poll {
        Some(format!("latpoll_{entry_symbol}"))
    } else {
        None
    };
    if let Some(tick) = &poll_tick {
        let param_tys: Vec<LirTy> = f.params.iter().map(|(_, t)| t.clone()).collect();
        let (args_size, arg_layout) = multi_return_layout(&param_tys).unwrap_or((8, Vec::new()));
        let state_size = poll_state_size(f).max(8);
        let yielded_size = poll_yielded_size(f).unwrap_or(8).max(8);
        let _ = tick;
        let _ = writeln!(
            out,
            "  %lat.poll.args = alloca i8, i64 {}, align 64",
            args_size.max(1)
        );
        for ((name, ty), (offset, _)) in arg_values.iter().zip(arg_layout.iter()) {
            let _ = writeln!(out, "  %lat.poll.arg{offset} = getelementptr inbounds i8, ptr %lat.poll.args, i64 {offset}");
            let _ = writeln!(
                out,
                "  store {}, ptr %lat.poll.arg{offset}, align {}",
                format_args!("{} {name}", ir_ty(ty)),
                ty.align().unwrap_or(1).max(1)
            );
        }
        let _ = writeln!(
            out,
            "  %lat.poll.state = alloca i8, i64 {state_size}, align 8"
        );
        let _ = writeln!(
            out,
            "  %lat.poll.yielded = alloca i8, i64 {yielded_size}, align 8"
        );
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
        if let Some(tick) = &poll_tick {
            let _ = writeln!(
                out,
                "  call void @llvm.memset.p0.i64(ptr %lat.poll.state, i8 0, i64 {}, i1 false)",
                poll_state_size(f).max(8)
            );
            let _ = writeln!(
                out,
                "  call void @lat_run_poll(ptr @{tick}, ptr %lat.poll.state, ptr %lat.poll.args, ptr %lat.result, ptr %lat.poll.yielded), !lat.entry !0"
            );
        } else {
            let _ = writeln!(
                out,
                "  call void @{entry_symbol}({}), !lat.entry !0",
                result_args.join(", ")
            );
        }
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
    } else if let Some(tick) = &poll_tick {
        let out_size = multi_return_layout(&f.rets)
            .map_or(8, |(size, _)| size)
            .max(8);
        let _ = writeln!(out, "  %lat.poll.out = alloca i8, i64 {out_size}, align 64");
        let _ = writeln!(
            out,
            "  call void @llvm.memset.p0.i64(ptr %lat.poll.state, i8 0, i64 {}, i1 false)",
            poll_state_size(f).max(8)
        );
        let _ = writeln!(
            out,
            "  call void @lat_run_poll(ptr @{tick}, ptr %lat.poll.state, ptr %lat.poll.args, ptr %lat.poll.out, ptr %lat.poll.yielded), !lat.entry !0"
        );
        if f.rets.is_empty() {
            let _ = writeln!(out, "  ret i32 0");
        } else {
            let _ = writeln!(
                out,
                "  %lat.ret = load {}, ptr %lat.poll.out, align {}",
                ir_ty(&f.rets[0]),
                f.rets[0].align().unwrap_or(1).max(1)
            );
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
                is_poll: false,
                state_slots: Vec::new(),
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
        let ft = LirTy::float(FloatTy::F64);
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
        let ft = LirTy::float(FloatTy::F64);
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
            ty: LirTy::float(FloatTy::F64),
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
        let ft = LirTy::float(FloatTy::F64);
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
        let ft = LirTy::float(FloatTy::F64);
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
        let ft = LirTy::float(FloatTy::F64);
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
                from: LirTy::float(FloatTy::F64),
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
