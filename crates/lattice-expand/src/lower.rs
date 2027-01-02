//! Surface → Core lowering (SPEC §3.3, §5).
//!
//! The lowering is untrusted: it emits Core plus a list of *obligations*
//! (index bounds, checked-arithmetic overflow, shifts, division, narrowing
//! casts, allocation sizes, loop progress, explicit `assert`s) that
//! `lattice-solver` discharges and `lattice-core` re-checks.
//!
//! Design notes that matter for correctness:
//! * Core is an SSA region graph with **block parameters**; every join carries
//!   its values explicitly (`br … -> T(%args), F(%args)` / `jmp R(%args)`).
//! * Ghost facts are kept as linear hypotheses: the type of a binding
//!   (`Fin[n]`, `Nat[lo..hi]`, unsigned scalars) contributes its range, loop
//!   guards and branch refinements contribute their comparison, and `.len()`
//!   is a ghost variable so `for i in 0..xs.len()` proves `xs[i]`.
//! * Terminator contexts are checked, never repaired (`E1004/TERMINATOR_CONTEXT`).

use crate::capture;
use crate::types::{
    head_name, index_bound, infer_types, named_type, scalar_primitive, substitute, type_arg_expr,
    type_args, type_key, FnSignature, TypeTable,
};
use lattice_ast::core::{
    ArithKind, ArithMode, CallTarget, CoreFn, CoreInstr, CoreParam, CoreRegion, CoreSignature,
    Decay, FnKind, LitVal, Op, PrimTy, RegionId, Terminator, ValueId,
};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    BinOp, Block, Clauses, CostBound, Expr, ExprKind, FieldInit, FnDecl, GenericParam, Ident, Lit,
    Mode, ParamKind, Path, Pattern, Stmt, Type, TypeArg, TypeKind, UnOp,
};
use lattice_ast::Span;
use lattice_core::cert_check::{AxiomApp, Farkas, LiaTree, ProofCert};
use lattice_core::{
    CaptureCert, Fraction, Goal, Label, LinExpr, MonoidProp, ProductGoal, Summary, VarRange,
};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ObligationKind {
    Index,
    Overflow,
    DivZero,
    Shift,
    Cast,
    Alloc,
    Progress,
    Assert,
    LockRank,
    Contract,
}

impl ObligationKind {
    pub fn name(self) -> &'static str {
        match self {
            ObligationKind::Index => "index",
            ObligationKind::Overflow => "overflow",
            ObligationKind::DivZero => "div-zero",
            ObligationKind::Shift => "shift",
            ObligationKind::Cast => "cast",
            ObligationKind::Alloc => "alloc",
            ObligationKind::Progress => "progress",
            ObligationKind::Assert => "assert",
            ObligationKind::LockRank => "lock-rank",
            ObligationKind::Contract => "contract",
        }
    }
}

/// Where the certificate for an obligation is attached in Core.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertSite {
    pub region: RegionId,
    pub instr: usize,
}

#[derive(Clone, Debug)]
pub struct ObligationRequest {
    pub function: String,
    pub id: u32,
    pub tag: String,
    pub kind: ObligationKind,
    pub goal: Goal,
    pub tactic: String,
    pub span: Span,
    pub site: Option<CertSite>,
    /// A proposed certificate for non-arithmetic obligations.  The pipeline
    /// re-checks it before attaching a `CertRef` to the Core instruction.
    pub proof: Option<ProofCert>,
    /// How many facts the obligation was built over: its neighbourhood, after
    /// attachment has already dropped everything outside the cone of influence
    /// (D-68).  This is the number the declared locality budget is compared with
    /// (D-72) — the cost of an obligation has to follow its own neighbourhood,
    /// and a neighbourhood past the budget is refused, not searched.
    pub facts: usize,
    /// The construct the obligation sits in — `fold`, `loop`, or straight-line
    /// code — so the "where to split" advice can name it (D-72).
    pub scope: Option<&'static str>,
}

/// A contract leaf is either an ordinary linear constraint or the explicitly
/// certified product-lower-bound form.  Keeping the distinction here prevents
/// a nonlinear expression from being silently dropped as a linear hypothesis.
#[derive(Clone, Debug)]
enum ContractConstraint {
    Linear(LinExpr),
    Product(ProductGoal),
}

#[derive(Clone, Debug, Default)]
pub struct Lowered {
    pub funcs: Vec<CoreFn>,
    pub reqs: Vec<ObligationRequest>,
    pub diags: Vec<Diagnostic>,
    pub captures: Vec<(String, CaptureCert)>,
    /// Contract clauses that could not be translated into the linear fragment.
    pub contract_skips: Vec<(String, String)>,
    /// Statement-position `par` results whose lane values are not all `()`.
    /// The policy gate turns these into E7002 when `UselessValue` is enabled.
    pub par_discards: Vec<(Span, String)>,
}

// ---------------------------------------------------------------------------
// Operands and typed values
// ---------------------------------------------------------------------------

#[derive(Clone, Debug, PartialEq)]
enum Operand {
    Value(ValueId),
    Lit(LitVal),
}

#[derive(Clone, Debug)]
struct Typed {
    op: Operand,
    ty: Type,
    label: Label,
}

impl Typed {
    fn unit(span: Span) -> Typed {
        Typed {
            op: Operand::Lit(LitVal::Unit),
            ty: Type::unit(span),
            label: Label::Public,
        }
    }
    fn never(span: Span) -> Typed {
        Typed {
            op: Operand::Lit(LitVal::Unit),
            ty: Type::new(TypeKind::Never, span),
            label: Label::Public,
        }
    }
    fn lit(l: LitVal, ty: Type) -> Typed {
        Typed {
            op: Operand::Lit(l),
            ty,
            label: Label::Public,
        }
    }
}

/// One `field` column as the `step` lowering sees it (`docs/SIMULATION.md`
/// §4.3): the element type, the whole column type and the linear form of
/// its length — the same form the index obligations are stated over.
#[derive(Clone)]
struct StepCol {
    name: String,
    elem_ty: Type,
    col_ty: Type,
    len_lin: LinExpr,
}

/// An enclosing `step` whose body is being lowered (`docs/SIMULATION.md`
/// §4.3): the source and destination buffers, the field's edge policy and
/// radius, and the loop values (`i`, the population size) the
/// neighbour-read rewriting needs. Pushed by `lower_step` for the duration
/// of the body; the read/write hooks below consult the innermost one.
#[derive(Clone)]
struct StepCtx {
    src: String,
    dst: String,
    cols: Vec<StepCol>,
    edge: lattice_ast::surface::FieldEdge,
    radius: i64,
    iv: ValueId,
    hi: ValueId,
}

fn note(found: &mut Option<Diagnostic>, d: Diagnostic) {
    if found.is_none() {
        *found = Some(d);
    }
}

fn step_err(span: Span, sub: &'static str, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(ErrorCode::Type, span, msg.into()).with_subcode(sub)
}

/// Does this pattern bind `name` anywhere inside it?
fn pattern_binds(pattern: &Pattern, name: &str) -> bool {
    match pattern {
        Pattern::Bind(id) | Pattern::Ref(id) | Pattern::Own(id) => id.name == name,
        Pattern::Tuple(items, _) => items.iter().any(|p| pattern_binds(p, name)),
        Pattern::Range { lo, hi, .. } => pattern_binds(lo, name) || pattern_binds(hi, name),
        Pattern::Path {
            args: Some(args), ..
        } => args.iter().any(|p| pattern_binds(p, name)),
        Pattern::Struct { fields, .. } => fields
            .iter()
            .any(|(_, p)| p.as_ref().is_some_and(|p| pattern_binds(p, name))),
        _ => false,
    }
}

/// The root binding name of a place-shaped expression (`dst.temp[i]` →
/// `dst`), for the reads/writes a step body may or may not make.
fn expr_root_name(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Path { path, .. } => path.segments.first().map(|s| s.name.clone()),
        ExprKind::Field { recv, .. } => expr_root_name(recv),
        ExprKind::Index { recv, .. } => expr_root_name(recv),
        _ => None,
    }
}

fn step_lit_int(e: &Expr) -> Option<i128> {
    match &e.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(*value),
        _ => None,
    }
}

/// The offset of a step-body index form (`i`, `i - 1`, `i + 1`, `1 + i`)
/// relative to the step's own `i`; anything else is not a neighbourhood
/// read this mechanism can boundary-adjust, and is refused rather than
/// quietly lowered with an out-of-range trap at the seam.
fn step_offset(index: &Expr, radius: i64, span: Span) -> Result<i64, Diagnostic> {
    let is_i = |e: &Expr| match &e.kind {
        ExprKind::Path { path, .. } => path.segments.len() == 1 && path.segments[0].name == "i",
        _ => false,
    };
    let form_err = || {
        step_err(
            span,
            "STEP_INDEX_FORM",
            "a step body reads the source at `i`, `i - 1` or `i + 1` within the \
             field's neighbourhood radius; other indices are not neighbour \
             reads and cannot be boundary-adjusted (docs/SIMULATION.md \u{a7}4.3)",
        )
    };
    let k: i128 = match &index.kind {
        ExprKind::Path { .. } if is_i(index) => 0,
        ExprKind::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } if is_i(lhs) => step_lit_int(rhs).ok_or_else(form_err)?,
        ExprKind::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } if is_i(rhs) => step_lit_int(lhs).ok_or_else(form_err)?,
        ExprKind::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } if is_i(lhs) => -step_lit_int(rhs).ok_or_else(form_err)?,
        _ => return Err(form_err()),
    };
    if k < 0 {
        if -k > radius as i128 {
            return Err(step_err(
                span,
                "STEP_RADIUS",
                format!(
                    "neighbour offset {k} is outside this field's neighbourhood \
                     (radius {radius}); reads past the seam are only defined \
                     inside the declared radius"
                ),
            ));
        }
    } else if k > radius as i128 {
        return Err(step_err(
            span,
            "STEP_RADIUS",
            format!(
                "neighbour offset {k} is outside this field's neighbourhood \
                 (radius {radius}); reads past the seam are only defined \
                 inside the declared radius"
            ),
        ));
    }
    Ok(k as i64)
}

/// The synthetic index expression `i`, `i + k` or `i - k` the boundary
/// lowering feeds to the ordinary index machinery inside its in-range arm.
fn step_index_expr(k: i64, span: Span) -> Expr {
    let i_expr = Expr::new(
        ExprKind::Path {
            path: Path::single(Ident::new("i", span)),
            args: Vec::new(),
        },
        span,
    );
    if k == 0 {
        return i_expr;
    }
    let lit = Expr::new(
        ExprKind::Lit(Lit::Int {
            value: k.unsigned_abs() as i128,
            suffix: None,
        }),
        span,
    );
    Expr::new(
        ExprKind::Binary {
            op: if k > 0 { BinOp::Add } else { BinOp::Sub },
            lhs: Box::new(i_expr),
            rhs: Box::new(lit),
        },
        span,
    )
}

/// Is this index expression exactly the plain path `i`?
fn is_plain_i(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Path { path, .. } => path.segments.len() == 1 && path.segments[0].name == "i",
        _ => false,
    }
}

/// Validate one assignment place against the step contract
/// (`docs/SIMULATION.md` §4.3): the source is never written, and the
/// destination is written only as `dst.<column>[i]` — the current cell,
/// exactly once per column per step. Shared by the body scanner and by
/// the place-assignment hook, so both state the same rule.
fn validate_step_write(
    place: &lattice_ast::surface::Place,
    src: &str,
    dst: &str,
    columns: &[String],
) -> Result<(), Diagnostic> {
    use lattice_ast::surface::PlaceStep;
    if place.root.name == src {
        return Err(step_err(
            place.root.span,
            "STEP_WRITE_SRC",
            format!(
                "a step body never writes its source `{src}`: the source is \
                 the previous frame every neighbour read sees, which is what \
                 makes the update synchronous"
            ),
        ));
    }
    if place.root.name != dst {
        return Ok(());
    }
    match place.steps.as_slice() {
        [PlaceStep::Field(col), PlaceStep::Index(idx)] => {
            if !columns.iter().any(|c| c == &col.name) {
                return Err(step_err(
                    col.span,
                    "STEP_UNKNOWN_COLUMN",
                    format!(
                        "`{}` is not a column of this field; a step writes \
                         the declared columns at the current cell",
                        col.name
                    ),
                ));
            }
            if !is_plain_i(idx) {
                return Err(step_err(
                    idx.span,
                    "STEP_WRITE_INDEX",
                    "a step body writes the destination at `i` only: every \
                     cell is written exactly once per step, at its own \
                     index, so no cell of the new frame can be skipped or \
                     written twice by a shifted store",
                ));
            }
            Ok(())
        }
        _ => Err(step_err(
            place.root.span,
            "STEP_WRITE_FORM",
            format!(
                "a step body writes the destination as `{dst}.<column>[i]`; \
                 whole-column or partial writes are not a synchronous step"
            ),
        )),
    }
}

#[derive(Clone, Debug)]
struct Bind {
    /// The type was written by the programmer (annotated `let`, parameter), so
    /// it is not a default guess and may be checked against (D-47).
    declared: bool,
    ty: Type,
    op: Operand,
    label: Label,
    linear: bool,
    moved: bool,
    /// An obligation may still be live on some path even when another path
    /// moved it. This is distinct from `moved` (possible double consume).
    live: bool,
    owns: bool,
    /// The place this binding is a *view* of, when it is one: `let text = s.as_str()`
    /// keeps `s`'s bytes, not a copy, so `text` is only valid while `s` is alive and
    /// unchanged (D-67).
    borrows: Option<String>,
    /// Set when an owner named in `borrows` was freed or reassigned: the view points
    /// at storage that no longer exists.
    expired: Option<String>,
    span: Span,
    /// Incremented for every declaration or assignment, including same-value
    /// assignments.  Scope exit uses this to invalidate facts even when the
    /// operand itself did not change.
    generation: u64,
    is_state: bool,
    /// Declared `let mut`. §3.4 makes the root of an assignment place required
    /// to be `mut`, and that is a property of the declaration, not of the type.
    mutable: bool,
    /// A parameter of the enclosing function (§3.1).  A parameter list has no
    /// `mut` position, so the §3.4 root rule cannot ask a parameter for one;
    /// rebinding it is the SSA form D-64 describes, and it is what the ghost
    /// tests exercise (D-90).
    param: bool,
}

/// One level of a place store, kept while the walk runs and replayed outwards
/// (inner projection first) once the new value is known (§3.4 `p.f = e`).
enum PlaceStore {
    Field {
        index: u32,
        base: u32,
        base_ty: Type,
    },
    Index {
        base: u32,
        index: u32,
        elem_ty: Type,
        base_ty: Type,
    },
}

/// What a place walk needs from `xs[i]` (§3.1 `Place`, §3.3 index obligations).
enum IndexPlace {
    /// `xs[lo..hi]`: a slice view, never an assignable place.
    Slice(Typed),
    /// `xs[i]`: the receiver, the index operand (evaluated once) and the
    /// element type, with the bounds/width obligations already emitted.
    Element {
        base: u32,
        index: u32,
        elem_ty: Type,
        label: Label,
        /// Whether the receiver is a runtime vector (`Vec`/`VecDeque`) rather
        /// than an array. Their elements live in the vector runtime's own table,
        /// not in the arena block behind the handle, so an element read is a
        /// call into that runtime — a raw `Op::Read` at the handle would read
        /// the header (DEVIATIONS D-98).
        vec: bool,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Ctx {
    Fn,
    Fold,
    Loop,
    Stream,
    Chor,
}

/// Whether a binding can be safely unfolded in a pure contract expression.
/// This is deliberately narrow: arbitrary calls, mutable state, and effectful
/// expressions never become ghost definitions.
fn contract_borrow_alias(e: &Expr) -> Option<Expr> {
    let ExprKind::Unary {
        op: UnOp::Deref,
        expr,
    } = &e.kind
    else {
        return None;
    };
    if contract_path_name(expr).is_some() {
        Some((**expr).clone())
    } else {
        None
    }
}

/// Return the bytes of a literal `Arr::from_static` constructor.  This is
/// deliberately structural: a source name or a diagnostic rendering is not
/// enough to identify an array, and a shadowed binding must not inherit an
/// older literal's contents.
fn static_array_bytes(e: &Expr) -> Option<Vec<u8>> {
    let call = match &e.kind {
        ExprKind::Call { .. } => e,
        ExprKind::Unary {
            op: UnOp::Deref,
            expr,
        } => expr.as_ref(),
        _ => return None,
    };
    let ExprKind::Call { callee, args } = &call.kind else {
        return None;
    };
    let ExprKind::Path { path, .. } = &callee.kind else {
        return None;
    };
    if path.segments.len() < 2
        || path.segments[path.segments.len() - 2].name != "Arr"
        || path.segments.last()?.name != "from_static"
        || args.len() != 1
    {
        return None;
    }
    match &args[0].kind {
        ExprKind::Lit(Lit::Str(text)) => Some(text.as_bytes().to_vec()),
        ExprKind::Lit(Lit::ByteStr(bytes)) => Some(bytes.clone()),
        _ => None,
    }
}

fn contract_def_expr(e: &Expr) -> bool {
    if lin_of(e).is_some() || static_array_bytes(e).is_some() {
        return true;
    }
    // A truncating division is a pure source definition too.  Keep the
    // original expression; arithmetic lowering will add the appropriate
    // sign-sensitive quotient facts when it uses this definition.
    let mut axioms = Vec::new();
    if div_rewrite(e, &mut axioms)
        .and_then(|rewritten| lin_of(&rewritten))
        .is_some()
    {
        return true;
    }
    matches!(&e.kind, ExprKind::MethodCall { name, .. }
        if matches!(name.name.as_str(), "with" | "set"))
}

/// Value of an unsuffixed integer constant expression built from literals with
/// unary `-` and binary `+ - *`. `None` for anything else, for suffixed
/// literals, or when the arithmetic leaves `i128`.
fn const_int(e: &Expr) -> Option<i128> {
    match &e.kind {
        ExprKind::Lit(Lit::Int {
            value,
            suffix: None,
        }) => Some(*value),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => const_int(expr)?.checked_neg(),
        ExprKind::Binary { op, lhs, rhs } => {
            let (a, b) = (const_int(lhs)?, const_int(rhs)?);
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A literal expression checked against a declared type (SPEC §3.1). Only
/// primitive declared types and literal forms whose type is certain are
/// checked; anything else is left to the rest of the lowering.
///
/// * a negative constant where an unsigned integer is required → `NEGATIVE_UNSIGNED`;
/// * a literal of another primitive class (`true` for an integer, `2.5` for an
///   integer, `'a'` for a number, `"s"` for any scalar) → `LITERAL_MISMATCH`.
///
/// An unsuffixed integer may initialise a float, as before.
fn check_literal_against(ty: &Type, e: &Expr) -> Result<(), Diagnostic> {
    // A mode (`own`/`&`) is a use discipline, not part of the literal's type:
    // `take(x: own u64)` still takes a `u64` literal.
    let ty = ty.strip_mode();
    if is_unsigned_int(ty) && matches!(const_int(e), Some(v) if v < 0) {
        return Err(negative_unsigned(e.span, ty));
    }
    let head = head_name(ty);
    let is_int = crate::types::is_integer_name(&head);
    let is_float = lattice_ast::scalars::is_float(&head);
    let is_scalar = is_int || is_float || matches!(head.as_str(), "bool" | "char");
    if !is_scalar {
        return Ok(());
    }
    let mismatch = match &e.kind {
        ExprKind::Lit(Lit::Bool(_)) => head != "bool",
        ExprKind::Lit(Lit::Char(_)) => head != "char",
        ExprKind::Lit(Lit::Str(_)) => true,
        ExprKind::Lit(Lit::Int {
            suffix: Some(sfx), ..
        }) => scalar_primitive(&path_type(sfx, e.span)) != scalar_primitive(ty),
        ExprKind::Lit(Lit::Float {
            suffix: Some(sfx), ..
        }) => scalar_primitive(&path_type(sfx, e.span)) != scalar_primitive(ty),
        ExprKind::Lit(Lit::Float { suffix: None, .. }) => {
            is_int || head == "bool" || head == "char"
        }
        ExprKind::Lit(Lit::Int { suffix: None, .. })
        | ExprKind::Unary { .. }
        | ExprKind::Binary { .. }
            if const_int(e).is_some() =>
        {
            head == "bool" || head == "char"
        }
        _ => false,
    };
    if mismatch {
        return Err(Diagnostic::new(
            ErrorCode::Type,
            e.span,
            format!("literal does not have the declared type `{head}`"),
        )
        .with_subcode("LITERAL_MISMATCH"));
    }
    Ok(())
}

/// `E2001/NEGATIVE_UNSIGNED` (D-44): a negative constant where an unsigned
/// integer is required (annotated `let`, unsigned return, unsigned argument).
fn negative_unsigned(span: Span, ty: &Type) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Type,
        span,
        format!(
            "negative constant cannot be a `{}` (unsigned) value",
            head_name(ty)
        ),
    )
    .with_subcode("NEGATIVE_UNSIGNED")
}

/// `true` for the unsigned integer types (`u8`..`u64`, C unsigned aliases).
fn is_unsigned_int(ty: &Type) -> bool {
    crate::types::unsigned_int_name(ty)
}

fn scalar_of(ty: &Type) -> PrimTy {
    let head = head_name(ty);
    match head.as_str() {
        "u8" => PrimTy::U8,
        "u16" => PrimTy::U16,
        "u32" => PrimTy::U32,
        "u64" | "usize" | "c_size_t" => PrimTy::U64,
        "i8" => PrimTy::I8,
        "i16" => PrimTy::I16,
        "i32" | "c_int" | "c_uint" => PrimTy::I32,
        "i64" | "isize" | "c_long" | "c_ulong" | "c_ssize_t" => PrimTy::I64,
        "bool" => PrimTy::Bool,
        "char" => PrimTy::Char,
        _ => PrimTy::U64,
    }
}

fn int_bits(ty: &Type) -> Option<u32> {
    Some(match head_name(ty).as_str() {
        "u8" | "i8" => 8,
        "u16" | "i16" => 16,
        "u32" | "i32" | "c_int" | "c_uint" => 32,
        "u64" | "i64" | "usize" | "isize" | "c_size_t" | "c_long" | "c_ulong" | "c_ssize_t"
        | "Fin" | "Int" | "Nat" => 64,
        _ => return None,
    })
}

/// The value of a primitive boundary constant: `u64::MAX`, `i8::MIN`, …
///
/// These spellings exist so a contract can state a bound *as* the type's bound.
/// Before them the only way to write one was the number, which says nothing about
/// which type it belongs to and drifts silently when the type changes; the
/// checker rejects such a literal in a contract (`E4001/MAGIC_BOUND`), so the
/// constant has to exist for the rejection to have a target.
pub(crate) fn primitive_bound(path: &Path, args: &[TypeArg]) -> Option<(String, i128)> {
    if !args.is_empty() || path.segments.len() != 2 {
        return None;
    }
    let ty = path.segments[0].name.clone();
    let (lo, hi) = fixed_integer_bounds(&path_type(&ty, path.span))?;
    match path.segments[1].name.as_str() {
        "MAX" => Some((ty, hi)),
        "MIN" => Some((ty, lo)),
        _ => None,
    }
}

/// Replace a contract's references to integer `const` items with their values.
///
/// A constant must reach the solver as a number, or `requires x <= M` with
/// `const M: u8 = 255u8` says nothing about 255. Names bound by the function
/// itself (parameters) shadow a constant of the same name, so they are left
/// alone. Returns `None` when nothing changed — an ordinary program pays nothing.
fn const_substituted(
    term: &Expr,
    table: &crate::types::TypeTable,
    module: &[String],
    bound: &BTreeSet<String>,
) -> Option<Expr> {
    let rewrite = |e: &Expr| const_substituted(e, table, module, bound);
    let rebuilt = |kind: ExprKind| Some(Expr::new(kind, term.span));
    match &term.kind {
        ExprKind::Path { path, args } => {
            if !args.is_empty() || path.segments.len() != 1 {
                return None;
            }
            let name = &path.segments[0].name;
            if bound.contains(name) {
                return None;
            }
            let value = table.const_value(module, path)?;
            rebuilt(ExprKind::Lit(Lit::Int {
                value,
                suffix: None,
            }))
        }
        ExprKind::Unary { op, expr } => rebuilt(ExprKind::Unary {
            op: op.clone(),
            expr: Box::new(rewrite(expr)?),
        }),
        ExprKind::Cast { expr, ty } => rebuilt(ExprKind::Cast {
            expr: Box::new(rewrite(expr)?),
            ty: ty.clone(),
        }),
        ExprKind::Binary { op, lhs, rhs } => {
            let (a, b) = (rewrite(lhs), rewrite(rhs));
            if a.is_none() && b.is_none() {
                return None;
            }
            rebuilt(ExprKind::Binary {
                op: op.clone(),
                lhs: Box::new(a.unwrap_or_else(|| (**lhs).clone())),
                rhs: Box::new(b.unwrap_or_else(|| (**rhs).clone())),
            })
        }
        ExprKind::Call { callee, args } => {
            let head = rewrite(callee);
            let replaced: Vec<Option<Expr>> = args.iter().map(&rewrite).collect();
            if head.is_none() && replaced.iter().all(Option::is_none) {
                return None;
            }
            rebuilt(ExprKind::Call {
                callee: Box::new(head.unwrap_or_else(|| (**callee).clone())),
                args: args
                    .iter()
                    .zip(replaced)
                    .map(|(old, new)| new.unwrap_or_else(|| old.clone()))
                    .collect(),
            })
        }
        ExprKind::Quantified {
            forall,
            params,
            body,
        } => rebuilt(ExprKind::Quantified {
            forall: *forall,
            params: params.clone(),
            body: Box::new(rewrite(body)?),
        }),
        ExprKind::Implies { lhs, rhs, iff } => {
            let (a, b) = (rewrite(lhs), rewrite(rhs));
            if a.is_none() && b.is_none() {
                return None;
            }
            rebuilt(ExprKind::Implies {
                lhs: Box::new(a.unwrap_or_else(|| (**lhs).clone())),
                rhs: Box::new(b.unwrap_or_else(|| (**rhs).clone())),
                iff: *iff,
            })
        }
        ExprKind::Block(block) => {
            let tail = rewrite(block.tail.as_deref()?)?;
            let mut block = block.clone();
            block.tail = Some(Box::new(tail));
            rebuilt(ExprKind::Block(block))
        }
        _ => None,
    }
}

/// The integer a term spells directly: `4294967295`, `-9223372036854775808`.
/// Whether an expression contains a (truncating) division anywhere. Used to decide whether a
/// rewrite that needs the whole hypothesis context has to run at all: the context
/// is a full copy, and paying for it per instruction is what made the cost of
/// `lat check` follow the length of the function rather than the obligation (D-72).
fn expr_has_division(e: &Expr) -> bool {
    let mut found = false;
    crate::gates::walk_expr(e, &mut |e| {
        if matches!(&e.kind, ExprKind::Binary { op: BinOp::Div, .. }) {
            found = true;
        }
    });
    found
}

/// Whether a type carries a borrowed view anywhere inside it.
///
/// `&T` is the obvious case; `Option[&T]` (what `get` answers) and a tuple of views
/// are the same borrow with a wrapper, so the check is structural (D-67).
fn type_holds_borrow(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Borrow { .. } => true,
        TypeKind::Own(inner) | TypeKind::Slice(inner) => type_holds_borrow(inner),
        TypeKind::Tuple(fields) => fields.iter().any(type_holds_borrow),
        TypeKind::Exists { ty, body, .. } => type_holds_borrow(ty) || type_holds_borrow(body),
        TypeKind::Path { args, .. } => args.iter().any(|arg| match arg {
            TypeArg::Type(inner) => type_holds_borrow(inner),
            _ => false,
        }),
        _ => false,
    }
}

fn spelled_integer(term: &Expr) -> Option<i128> {
    match &term.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(*value),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => match &expr.kind {
            ExprKind::Lit(Lit::Int { value, .. }) => value.checked_neg(),
            _ => None,
        },
        _ => None,
    }
}

/// The type a contract term has without inference: a parameter, `ret`, a cast,
/// a primitive bound, or arithmetic over those.
///
/// Only what a clause may name is resolved here. The point is not to type-check
/// clauses (that happens later); it is to know *which* type a literal is being
/// compared with, so a boundary is recognised as this type's boundary.
fn contract_type_of(term: &Expr, env: &BTreeMap<String, Type>) -> Option<Type> {
    match &term.kind {
        ExprKind::Path { path, args } => {
            if let Some((ty, _)) = primitive_bound(path, args) {
                return Some(path_type(&ty, path.span));
            }
            if !args.is_empty() || path.segments.len() != 1 {
                return None;
            }
            env.get(&path.segments[0].name).cloned()
        }
        ExprKind::Cast { ty, .. } => Some(ty.clone()),
        ExprKind::Unary { expr, .. } => contract_type_of(expr, env),
        ExprKind::Binary { op, lhs, rhs } => {
            let arithmetic = matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem
            );
            if !arithmetic {
                return None;
            }
            let (a, b) = (contract_type_of(lhs, env), contract_type_of(rhs, env));
            match (a, b) {
                (Some(a), Some(b)) if head_name(&a) == head_name(&b) => Some(a),
                (Some(a), None) => Some(a),
                (None, Some(b)) => Some(b),
                _ => None,
            }
        }
        _ => None,
    }
}

/// A boundary of the *type it is compared with*, spelled as a number.
///
/// The comparison is what makes it a boundary claim: `x <= 4294967295u64` with
/// `x: u64` is `u64::MAX` written out; `n <= 2147483647` with `n: u64` is not —
/// that is some domain limit of the program, and rewriting it as `i32::MAX` would
/// be worse than the number, not better.
fn magic_bound(term: &Expr, env: &BTreeMap<String, Type>) -> Option<(i128, String, Span)> {
    if let ExprKind::Binary { op, lhs, rhs } = &term.kind {
        let comparison = matches!(
            op,
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
        );
        if comparison {
            for (literal, other) in [(lhs, rhs), (rhs, lhs)] {
                let Some(value) = spelled_integer(literal) else {
                    continue;
                };
                let Some(ty) = contract_type_of(other, env) else {
                    continue;
                };
                let head = head_name(&ty);
                let Some((lo, hi)) = fixed_integer_bounds(&ty) else {
                    continue;
                };
                // Zero is the minimum of every unsigned type, so `n > 0` would
                // be "fixed" into `n > u64::MIN` — noise, not clarity. A boundary
                // worth naming is the one a reader cannot derive from the type
                // they see.
                if value == 0 {
                    continue;
                }
                let which = if value == hi {
                    "MAX"
                } else if value == lo {
                    "MIN"
                } else {
                    continue;
                };
                return Some((value, format!("{head}::{which}"), literal.span));
            }
        }
    }
    let found = |e: &Expr| magic_bound(e, env);
    match &term.kind {
        ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => {
            block.tail.as_deref().and_then(found)
        }
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => found(expr),
        ExprKind::Binary { lhs, rhs, .. } | ExprKind::Implies { lhs, rhs, .. } => {
            found(lhs).or_else(|| found(rhs))
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => found(cond)
            .or_else(|| then_block.tail.as_deref().and_then(found))
            .or_else(|| else_block.as_deref().and_then(found)),
        ExprKind::Quantified { body, .. } => found(body),
        ExprKind::Tuple(items) => items.iter().find_map(found),
        ExprKind::Call { callee, args } => found(callee).or_else(|| args.iter().find_map(found)),
        ExprKind::MethodCall {
            recv, call_args, ..
        } => found(recv).or_else(|| call_args.iter().find_map(found)),
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => found(recv),
        ExprKind::Index { recv, index, .. } => found(recv).or_else(|| found(index)),
        _ => None,
    }
}

/// Exact endpoints for a fixed-width primitive integer. `Fin`, `Nat`, and
/// `Int` are deliberately excluded: their bounds are type arguments or are
/// unbounded, not a fixed-width machine integer.
fn fixed_integer_bounds(ty: &Type) -> Option<(i128, i128)> {
    let head = head_name(ty);
    if !matches!(
        head.as_str(),
        "u8" | "u16"
            | "u32"
            | "u64"
            | "usize"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "isize"
            | "c_int"
            | "c_uint"
            | "c_size_t"
            | "c_long"
            | "c_ulong"
            | "c_ssize_t"
    ) {
        return None;
    }
    let bits = int_bits(ty)?;
    if bits == 0 || bits >= 127 {
        return None;
    }
    let magnitude = 1i128.checked_shl(bits - 1)?;
    let unsigned = matches!(
        head.as_str(),
        "u8" | "u16" | "u32" | "u64" | "usize" | "c_uint" | "c_size_t" | "c_ulong"
    );
    if unsigned {
        Some((0, magnitude.checked_mul(2)?.checked_sub(1)?))
    } else {
        Some((-magnitude, magnitude.checked_sub(1)?))
    }
}

fn is_float(ty: &Type) -> bool {
    lattice_ast::scalars::is_float(&head_name(ty))
}

/// Whether an integer-to-integer cast preserves every value of the source
/// type.  Narrowing casts are not identities: the VM wraps them, while the
/// verifier separately emits the specification's narrowing obligation.
fn integer_cast_preserves_value(from: &Type, to: &Type) -> bool {
    if type_key(from) == type_key(to) {
        return true;
    }
    match (fixed_integer_bounds(from), fixed_integer_bounds(to)) {
        (Some((from_lo, from_hi)), Some((to_lo, to_hi))) => to_lo <= from_lo && from_hi <= to_hi,
        _ => false,
    }
}

/// Wrap an integer constant as the VM's int-to-int cast does.  This is used
/// only when the source value is known exactly; unknown narrowing casts remain
/// uninterpreted rather than being treated as identities.
fn wrap_int_constant(value: i128, ty: &Type) -> Option<i128> {
    let bits = int_bits(ty)?;
    if bits == 0 || bits >= 127 {
        return Some(value);
    }
    let mask = (1i128 << bits) - 1;
    let wrapped = value & mask;
    let signed = fixed_integer_bounds(ty).is_some_and(|(lo, _)| lo < 0);
    if signed && (wrapped >> (bits - 1)) & 1 == 1 {
        Some(wrapped - (1i128 << bits))
    } else {
        Some(wrapped)
    }
}

/// The saturating float-to-int operation used by both execution backends.
fn float_to_int_sat(value: f64, ty: &Type) -> Option<i128> {
    let (lo, hi) = fixed_integer_bounds(ty)?;
    if value.is_nan() {
        Some(0)
    } else if value >= hi as f64 {
        Some(hi)
    } else if value <= lo as f64 {
        Some(lo)
    } else {
        Some(value.trunc() as i128)
    }
}

/// The sign information available for a division numerator.
#[derive(Clone, Copy, PartialEq, Eq)]
enum DivisionSign {
    Unknown,
    Nonnegative,
    Positive,
    Nonpositive,
}

/// Linear form of an integer expression over ghost variables, if it has one.
/// Rewrite `a / k` (`k` a positive literal) into a fresh variable `a/k` and
/// record sound truncating-division bounds.  The name is keyed by the
/// numerator's text, so `hi - lo` divided by two is the *same* unknown in the
/// measure and in the `next` state — otherwise the decrease obligation would be
/// vacuous.  The bounds are intentionally valid for negative numerators too;
/// assuming the positive-numerator floor identities unconditionally would make
/// false goals provable.
fn div_rewrite(e: &Expr, ax: &mut Vec<LinExpr>) -> Option<Expr> {
    div_rewrite_with_sign(e, ax, &|_| DivisionSign::Unknown)
}

fn div_rewrite_with_sign(
    e: &Expr,
    ax: &mut Vec<LinExpr>,
    sign: &dyn Fn(&LinExpr) -> DivisionSign,
) -> Option<Expr> {
    if let ExprKind::Binary {
        op: BinOp::Div,
        lhs,
        rhs,
    } = &e.kind
    {
        let k = match &rhs.kind {
            ExprKind::Lit(Lit::Int { value, .. }) if *value > 0 => *value,
            _ => return None,
        };
        let num = lin_of(&div_rewrite_with_sign(lhs, ax, sign)?)?;
        let name = format!("({})/{}", num, k);
        let q = LinExpr::var(name.clone());
        // Rust/LATTICE integer division truncates toward zero.  If
        // `num = k*q + r`, then `|r| <= k-1`; these two inequalities are
        // valid for every sign.  A known numerator sign strengthens one side
        // to the exact truncating-division bound, without assuming floor
        // division for a negative numerator.
        let offset = LinExpr::constant(k.checked_sub(1)?);
        let scaled = q.clone().checked_scale(k)?;
        ax.push(
            scaled
                .clone()
                .checked_sub(&num)?
                .checked_sub(&offset.clone())?,
        );
        ax.push(num.clone().checked_sub(&scaled)?.checked_sub(&offset)?);
        let division_sign = sign(&num);
        match division_sign {
            DivisionSign::Nonnegative | DivisionSign::Positive => {
                // For n >= 0, k*q <= n and q >= 0.
                ax.push(scaled.checked_sub(&num)?);
                ax.push(q.clone().neg());
            }
            DivisionSign::Nonpositive => {
                // For n <= 0, n <= k*q and q <= 0.
                ax.push(num.clone().checked_sub(&scaled)?);
                ax.push(q.clone());
            }
            DivisionSign::Unknown => {}
        }
        if division_sign == DivisionSign::Positive && k >= 2 {
            // For n >= 1 and k >= 2, trunc(n/k) <= n-1.  This is a
            // sound strict bound, not an unconditional floor identity.
            ax.push(q.checked_sub(&num)?.checked_add(&LinExpr::constant(1))?);
        }
        let mut out = e.clone();
        out.kind = ExprKind::Path {
            path: Path::single(Ident::new(name, e.span)),
            args: Vec::new(),
        };
        return Some(out);
    }
    let mut out = e.clone();
    match &mut out.kind {
        ExprKind::Binary { lhs, rhs, .. } => {
            **lhs = div_rewrite_with_sign(lhs, ax, sign)?;
            **rhs = div_rewrite_with_sign(rhs, ax, sign)?;
        }
        ExprKind::Unary { expr, .. } => **expr = div_rewrite_with_sign(expr, ax, sign)?,
        ExprKind::Cast { expr, .. } => **expr = div_rewrite_with_sign(expr, ax, sign)?,
        _ => {}
    }
    Some(out)
}

/// `lin_of` with the division rewrite above; returns the linear form and the
/// facts that must be assumed alongside it.
fn lin_div(e: &Expr) -> Option<(LinExpr, Vec<LinExpr>)> {
    let mut ax = Vec::new();
    let rewritten = div_rewrite(e, &mut ax)?;
    Some((lin_of(&rewritten)?, ax))
}

fn same_linear_expr(a: &LinExpr, b: &LinExpr) -> bool {
    let mut a = a.clone();
    let mut b = b.clone();
    a.normalize();
    b.normalize();
    a == b
}

/// A sufficient, checked test for `target <= 0`. If a hypothesis `h <= 0`
/// and `h - target` is a non-negative constant, then `target <= h <= 0`.
/// This covers both strict integer comparisons and non-strict ones without
/// asking the lowering phase to solve a new arithmetic problem.
fn linear_nonpositive_in(target: &LinExpr, hyps: &[LinExpr]) -> bool {
    hyps.iter().any(|h| {
        if same_linear_expr(h, target) {
            return true;
        }
        h.clone()
            .checked_sub(target)
            .is_some_and(|difference| difference.coeffs.is_empty() && difference.constant >= 0)
    })
}

fn division_sign_in(num: &LinExpr, hyps: &[LinExpr]) -> DivisionSign {
    if let Some(value) = num.as_constant() {
        return if value > 0 {
            DivisionSign::Positive
        } else if value < 0 {
            DivisionSign::Nonpositive
        } else {
            DivisionSign::Nonnegative
        };
    }
    let nonnegative = num
        .clone()
        .checked_neg()
        .is_some_and(|target| linear_nonpositive_in(&target, hyps));
    let nonpositive = linear_nonpositive_in(num, hyps);
    // `1 - n <= 0` is exactly the integer premise `n >= 1`.  Keep it
    // separate from merely non-negative: it licenses the strict quotient
    // bound for divisors at least two, but is never assumed for n = 0.
    let positive = LinExpr::constant(1)
        .checked_sub(num)
        .is_some_and(|target| linear_nonpositive_in(&target, hyps));
    match (nonnegative, nonpositive, positive) {
        (true, false, true) => DivisionSign::Positive,
        (true, false, false) => DivisionSign::Nonnegative,
        (false, true, _) => DivisionSign::Nonpositive,
        // If both signs hold the numerator is zero (or the context is
        // contradictory); either exact-sign rule is sound.
        (true, true, _) => DivisionSign::Nonnegative,
        (false, false, _) => DivisionSign::Unknown,
    }
}

fn division_sign_across(num: &LinExpr, contexts: &[Vec<LinExpr>]) -> DivisionSign {
    let mut combined = None;
    for hyps in contexts {
        let current = division_sign_in(num, hyps);
        match combined {
            None => combined = Some(current),
            Some(previous) if previous == current => {}
            Some(_) => return DivisionSign::Unknown,
        }
    }
    combined.unwrap_or(DivisionSign::Unknown)
}

/// Replace every occurrence of the trait placeholder `Self` with `ty`.
///
/// A trait method reached through a type parameter (`t: &T`, `T: Trait`) has the
/// trait's declaration as its signature, where `Self` means the implementing
/// type. At the call site that place is taken by the parameter itself, so the
/// recorded signature must say `T`, not `Self`: monomorphisation substitutes the
/// parameter afterwards, and `Self` would survive it (D-80).
fn substitute_self_with(ty: &Type, replacement: &Type) -> Type {
    match &ty.kind {
        TypeKind::Path { path, args } => {
            if head_name(ty) == "Self" {
                return replacement.clone();
            }
            Type::new(
                TypeKind::Path {
                    path: path.clone(),
                    args: args
                        .iter()
                        .map(|arg| match arg {
                            TypeArg::Type(inner) => {
                                TypeArg::Type(substitute_self_with(inner, replacement))
                            }
                            other => other.clone(),
                        })
                        .collect(),
                },
                ty.span,
            )
        }
        TypeKind::Own(inner) => Type::new(
            TypeKind::Own(Box::new(substitute_self_with(inner, replacement))),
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
                inner: Box::new(substitute_self_with(inner, replacement)),
            },
            ty.span,
        ),
        TypeKind::Tuple(items) => Type::new(
            TypeKind::Tuple(
                items
                    .iter()
                    .map(|item| substitute_self_with(item, replacement))
                    .collect(),
            ),
            ty.span,
        ),
        _ => ty.clone(),
    }
}

/// Division rewrite with an explicitly supplied, checked hypothesis context.
/// Unknown signs retain the universally sound bounds above.
fn lin_div_in_context(e: &Expr, hyps: &[LinExpr]) -> Option<(LinExpr, Vec<LinExpr>)> {
    lin_div_in_contexts(e, &[hyps.to_vec()])
}

/// Rewrite division using one complete hypothesis set per proof case.  A
/// strengthened identity is used only when its sign premise holds in every
/// case; alternative precondition cases must never be concatenated.
fn lin_div_in_contexts(e: &Expr, contexts: &[Vec<LinExpr>]) -> Option<(LinExpr, Vec<LinExpr>)> {
    let mut ax = Vec::new();
    let rewritten = div_rewrite_with_sign(e, &mut ax, &|num| division_sign_across(num, contexts))?;
    Some((lin_of(&rewritten)?, ax))
}

/// Flatten only multiplication whose leaves are linear ghost expressions.
/// Addition inside a leaf is fine; a product inside a non-multiplicative
/// context is deliberately not guessed at.
fn product_factors_of(e: &Expr) -> Option<Vec<LinExpr>> {
    if let ExprKind::Binary {
        op: BinOp::Mul,
        lhs,
        rhs,
    } = &e.kind
    {
        let mut factors = product_factors_of(lhs)?;
        factors.extend(product_factors_of(rhs)?);
        Some(factors)
    } else {
        lin_of(e).map(|factor| vec![factor])
    }
}

/// Negate a comparison without losing the integer strictness rules.  Disequality
/// is a disjunction and is intentionally not representable by one product goal.
fn product_cmp_op(op: &BinOp, positive: bool) -> Option<BinOp> {
    match (op, positive) {
        (BinOp::Lt, false) => Some(BinOp::Ge),
        (BinOp::Le, false) => Some(BinOp::Gt),
        (BinOp::Gt, false) => Some(BinOp::Le),
        (BinOp::Ge, false) => Some(BinOp::Lt),
        (BinOp::Eq, false) | (BinOp::Ne, true) => None,
        (BinOp::Ne, false) => Some(BinOp::Eq),
        _ => Some(op.clone()),
    }
}

/// Convert `product >= constant` (including the strict integer forms) to an
/// exact product goal.  Upper bounds and nonlinear equalities are unsupported.
fn product_comparison(op: &BinOp, lhs: &Expr, rhs: &Expr, positive: bool) -> Option<ProductGoal> {
    let op = product_cmp_op(op, positive)?;
    let (product_expr, constant, strict) = match op {
        BinOp::Ge | BinOp::Gt => {
            if lin_of(lhs).is_some() {
                return None;
            }
            (lhs, lin_of(rhs)?.as_constant()?, op == BinOp::Gt)
        }
        BinOp::Le | BinOp::Lt => {
            if lin_of(rhs).is_some() {
                return None;
            }
            (rhs, lin_of(lhs)?.as_constant()?, op == BinOp::Lt)
        }
        _ => return None,
    };
    let target = if strict {
        constant.checked_add(1)?
    } else {
        constant
    };
    ProductGoal::new(product_factors_of(product_expr)?, target)
}

/// Linear/product constraints for a boolean contract expression.  This is the
/// product-aware counterpart of `constraints_of`; unsupported connectives and
/// comparisons return `None`, never an empty or vacuous proof.
fn constraint_goals_of(e: &Expr, positive: bool) -> Option<Vec<ContractConstraint>> {
    if let ExprKind::Lit(Lit::Bool(value)) = &e.kind {
        return Some(if *value == positive {
            Vec::new()
        } else {
            vec![ContractConstraint::Linear(LinExpr::constant(1))]
        });
    }
    if let ExprKind::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = &e.kind
    {
        if positive {
            let mut out = constraint_goals_of(lhs, true)?;
            out.extend(constraint_goals_of(rhs, true)?);
            return Some(out);
        }
        return None;
    }
    if let ExprKind::Binary {
        op: BinOp::Or,
        lhs,
        rhs,
    } = &e.kind
    {
        if !positive {
            let mut out = constraint_goals_of(lhs, false)?;
            out.extend(constraint_goals_of(rhs, false)?);
            return Some(out);
        }
        return None;
    }
    if let ExprKind::Unary {
        op: UnOp::Not,
        expr,
    } = &e.kind
    {
        return constraint_goals_of(expr, !positive);
    }
    if let ExprKind::Binary { op, lhs, rhs } = &e.kind {
        if let (Some(a), Some(b)) = (lin_of(lhs), lin_of(rhs)) {
            if let Some(constraints) = constraints_from_cmp(op, &a, &b, positive) {
                return Some(
                    constraints
                        .into_iter()
                        .map(ContractConstraint::Linear)
                        .collect(),
                );
            }
        }
        return Some(vec![ContractConstraint::Product(product_comparison(
            op, lhs, rhs, positive,
        )?)]);
    }
    None
}

fn constraint_goals_of_div(
    e: &Expr,
    positive: bool,
) -> Option<(Vec<ContractConstraint>, Vec<LinExpr>)> {
    let mut ax = Vec::new();
    let rewritten = div_rewrite(e, &mut ax)?;
    Some((constraint_goals_of(&rewritten, positive)?, ax))
}

fn constraint_goals_of_div_with_contexts(
    e: &Expr,
    positive: bool,
    contexts: &[Vec<LinExpr>],
) -> Option<(Vec<ContractConstraint>, Vec<LinExpr>)> {
    let mut ax = Vec::new();
    let rewritten = div_rewrite_with_sign(e, &mut ax, &|num| division_sign_across(num, contexts))?;
    Some((constraint_goals_of(&rewritten, positive)?, ax))
}

/// Stable ghost symbol for the primitive midpoint operation.  `LinExpr`'s
/// display is deterministic (its coefficients are a `BTreeMap`), so this key is
/// stable across the call site and all later uses of the expression.
fn mid_ghost_name(a: &LinExpr, b: &LinExpr) -> String {
    format!("#mid({a},{b})")
}

/// A cast result is a distinct ghost value.  In particular, a float-to-int
/// cast cannot be identified with its floating-point operand: the operation
/// truncates toward zero and saturates (and NaN becomes zero).
///
/// The key is the source occurrence, not the operand's current text.  Contract
/// normalization may inline a local into a cast (`x as i64` becomes `255 as
/// i64`); both forms must denote the same result.  Synthesized expressions can
/// have a dummy span, so retain their operand text as a fallback discriminator.
fn cast_ghost_name(e: &Expr, source: &Expr, ty: &Type) -> String {
    if e.span.is_empty() {
        format!(
            "#cast({}:{}:{} as {})",
            e.span.start,
            e.span.end,
            expr_text(source),
            type_key(ty)
        )
    } else {
        format!("#cast({}:{} as {})", e.span.start, e.span.end, type_key(ty))
    }
}

/// Ghost symbol for one payload field of an enum SSA value.  The payload
/// index excludes the variant tag, matching `Op::Project`.
fn variant_payload_ghost(base: ValueId, index: u32) -> String {
    format!("#payload(#v{base}, {index})")
}

/// Return expressions corresponding to the declared result components.  A
/// single tuple expression is the usual spelling for a multi-component return;
/// a non-tuple value is projected positionally for contract instantiation.
fn return_value_exprs(values: &[Expr], count: usize) -> Vec<Expr> {
    if count == 1 && values.len() == 1 {
        return values.to_vec();
    }
    if values.len() == count {
        return values.to_vec();
    }
    if values.len() == 1 && count > 1 {
        if let ExprKind::Tuple(items) = &values[0].kind {
            return items.clone();
        }
        return (0..count)
            .map(|index| {
                Expr::new(
                    ExprKind::TupleIndex {
                        recv: Box::new(values[0].clone()),
                        index: index as u32,
                    },
                    values[0].span,
                )
            })
            .collect();
    }
    Vec::new()
}

/// The bounds of a slice view, when `e` is one. A view is spelled `x[a..b]`, and
/// its borrow `&x[a..b]` is the same pointer, so both forms are the same place.
fn slice_view_bounds(e: &Expr) -> Option<(LinExpr, LinExpr)> {
    let view = match &e.kind {
        ExprKind::Unary {
            op: UnOp::Deref | UnOp::MutRef,
            expr,
        } => expr.as_ref(),
        _ => e,
    };
    let ExprKind::Index {
        index,
        range_end: Some(Some(end)),
        ..
    } = &view.kind
    else {
        return None;
    };
    Some((lin_of(index)?, lin_of(end)?))
}

/// The exact length of a slice view, in elements.
///
/// `len(x[a..b]) == b - a` is an equality and not a lower bound, because a view
/// only exists when `a <= b` — the compiler refuses a range that is known to be
/// inverted (`slice start <= slice end`) and traps on one that is not known to be
/// valid. A range already known to be inverted therefore carries no fact here.
/// The caller is responsible for the other half of the soundness rule: the
/// bounds' ghost names must still mean what they meant where the view was
/// formed, which is why the fact is stated at the binding and at the call
/// argument rather than read back later (DEVIATIONS D-82).
fn slice_view_length(e: &Expr) -> Option<LinExpr> {
    let (lo, hi) = slice_view_bounds(e)?;
    if let (Some(a), Some(b)) = (lo.as_constant(), hi.as_constant()) {
        if a > b {
            return None;
        }
    }
    hi.checked_sub(&lo)
}

fn lin_of(e: &Expr) -> Option<LinExpr> {
    match &e.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(LinExpr::constant(*value)),
        ExprKind::Path { path, args } => {
            // `u64::MAX` is a *value* in a contract, not an opaque name: the
            // constant exists so a bound can be stated as the type's bound and so
            // the solver knows the number.
            if let Some((_, value)) = primitive_bound(path, args) {
                return Some(LinExpr::constant(value));
            }
            if !args.is_empty() || path.segments.len() != 1 {
                return None;
            }
            let name = &path.segments[0].name;
            if let Ok(v) = name.parse::<i128>() {
                Some(LinExpr::constant(v))
            } else {
                Some(LinExpr::var(ghost_name(name)))
            }
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => lin_of(expr)?.checked_neg(),
        ExprKind::Binary { op, lhs, rhs } => {
            let (a, b) = (lin_of(lhs)?, lin_of(rhs)?);
            match op {
                BinOp::Add => a.checked_add(&b),
                BinOp::Sub => a.checked_sub(&b),
                BinOp::Mul => {
                    if let Some(k) = a.as_constant() {
                        b.checked_scale(k)
                    } else {
                        b.as_constant().and_then(|k| a.checked_scale(k))
                    }
                }
                BinOp::Div => {
                    let k = b.as_constant()?;
                    if k == 0 {
                        None
                    } else {
                        div_const(&a, k)
                    }
                }
                _ => None,
            }
        }
        ExprKind::Cast { expr, ty } => {
            let head = head_name(ty);
            if fixed_integer_bounds(ty).is_some() || matches!(head.as_str(), "Nat" | "Int") {
                Some(LinExpr::var(cast_ghost_name(e, expr, ty)))
            } else {
                None
            }
        }
        ExprKind::Call { callee, args } => {
            let is_mid = matches!(&callee.kind, ExprKind::Path { path, .. }
                if path.segments.last().is_some_and(|id| id.name == "mid"));
            if is_mid && args.len() == 2 {
                let a = lin_of(&args[0])?;
                let b = lin_of(&args[1])?;
                Some(LinExpr::var(mid_ghost_name(&a, &b)))
            } else {
                None
            }
        }
        ExprKind::MethodCall {
            recv,
            name,
            call_args,
            ..
        } if name.name == "len" && call_args.is_empty() => {
            // A view with *constant* bounds has a known length in every
            // context, so the atom is not needed at all: `#len(x[0..2])` is 2.
            // A variable bound stays symbolic here — this rewrite has no state,
            // and the bound's ghost name may have been rebound since the view
            // was formed. Those cases are stated where the bounds are still
            // current: at the binding and at the call argument (D-82).
            if let Some(len) = slice_view_length(recv).filter(|len| len.coeffs.is_empty()) {
                return Some(len);
            }
            Some(LinExpr::var(format!("#len({})", expr_text(recv))))
        }
        ExprKind::Index {
            recv,
            index,
            range_end: None,
            ..
        } => Some(LinExpr::var(format!(
            "#read({},{})",
            expr_text(recv),
            expr_text(index)
        ))),
        ExprKind::Builtin(_) => None,
        ExprKind::Field { recv, name } => Some(LinExpr::var(format!(
            "#field({}, {})",
            expr_text(recv),
            name.name
        ))),
        ExprKind::TupleIndex { recv, index } => Some(LinExpr::var(format!(
            "#field({}, {})",
            expr_text(recv),
            index
        ))),
        _ => None,
    }
}

/// Constraints implied by a boolean expression in the given polarity.
/// Substitute slot names by expressions, simultaneously.
///
/// Simultaneous matters: `next x = y, y = x` swaps, and substituting
/// sequentially would silently model `next x = y, y = y`.
fn subst(e: &Expr, map: &BTreeMap<String, Expr>) -> Expr {
    let mut out = e.clone();
    match &mut out.kind {
        ExprKind::Path { path, args } => {
            if args.is_empty() && path.segments.len() == 1 {
                if let Some(repl) = map.get(&path.segments[0].name) {
                    return repl.clone();
                }
            }
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            **lhs = subst(lhs, map);
            **rhs = subst(rhs, map);
        }
        ExprKind::Unary { expr, .. } => **expr = subst(expr, map),
        ExprKind::Cast { expr, .. } => **expr = subst(expr, map),
        ExprKind::Propagate(inner) => **inner = subst(inner, map),
        ExprKind::Await(inner) => **inner = subst(inner, map),
        ExprKind::Call { callee, args } => {
            **callee = subst(callee, map);
            for a in args.iter_mut() {
                *a = subst(a, map);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            **recv = subst(recv, map);
            for a in call_args.iter_mut() {
                *a = subst(a, map);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            **recv = subst(recv, map);
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            **recv = subst(recv, map);
            **index = subst(index, map);
            if let Some(Some(e)) = range_end {
                **e = subst(e, map);
            }
        }
        ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => subst_block(block, map),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            **cond = subst(cond, map);
            subst_block(then_block, map);
            if let Some(e) = else_block {
                **e = subst(e, map);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            **scrutinee = subst(scrutinee, map);
            for arm in arms.iter_mut() {
                subst_block(&mut arm.body, map);
            }
        }
        ExprKind::Tuple(items) => {
            for i in items.iter_mut() {
                *i = subst(i, map);
            }
        }
        ExprKind::Quantified { params, body, .. } => {
            // A quantifier binds its parameters in its body.  In particular,
            // a result named `k` must not replace a quantified `k`.
            let mut inner = map.clone();
            for param in params.iter() {
                if let ParamKind::Named { name, .. } = &param.kind {
                    inner.remove(&name.name);
                }
            }
            **body = subst(body, &inner);
        }
        ExprKind::Implies { lhs, rhs, .. } => {
            **lhs = subst(lhs, map);
            **rhs = subst(rhs, map);
        }
        ExprKind::TryElse { expr, handler, .. } => {
            **expr = subst(expr, map);
            subst_block(handler, map);
        }
        _ => {}
    }
    out
}

/// Substitute inside a block's statements and tail, in place.
fn subst_block(block: &mut Block, map: &BTreeMap<String, Expr>) {
    for st in block.stmts.iter_mut() {
        match st {
            Stmt::Let { value, .. } | Stmt::Assign { value, .. } => *value = subst(value, map),
            Stmt::Assert { cond, .. } => *cond = subst(cond, map),
            Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
                for v in values.iter_mut() {
                    *v = subst(v, map);
                }
            }
            Stmt::Expr(e) => *e = subst(e, map),
            Stmt::Done { value, .. } | Stmt::Yield { value, .. } | Stmt::Stop { value, .. } => {
                *value = subst(value, map)
            }
            _ => {}
        }
    }
    if let Some(tail) = block.tail.as_mut() {
        **tail = subst(tail, map);
    }
}

fn rewrite_block_first_if(
    block: &mut Block,
    f: &mut impl FnMut(&Expr) -> Result<Expr, ()>,
    target: Option<&Expr>,
    all: bool,
) -> Result<bool, ()> {
    for stmt in &mut block.stmts {
        let found = match stmt {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::Expr(value)
            | Stmt::Done { value, .. }
            | Stmt::Yield { value, .. }
            | Stmt::Stop { value, .. } => rewrite_if(value, f, target, all)?,
            Stmt::Assert { cond, .. } => rewrite_if(cond, f, target, all)?,
            Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
                let mut found = false;
                for value in values {
                    found |= rewrite_if(value, f, target, all)?;
                }
                found
            }
            Stmt::Next { assigns, .. } => {
                let mut found = false;
                for assign in assigns {
                    found |= rewrite_if(&mut assign.value, f, target, all)?;
                }
                found
            }
            _ => false,
        };
        if found && !all {
            return Ok(true);
        }
    }
    match block.tail.as_mut() {
        Some(tail) => rewrite_if(tail, f, target, all),
        None => Ok(false),
    }
}

/// Replace the first `if` expression with `f`'s result.  The callback gets the
/// original node, which lets the caller choose a branch and recover its guard.
fn rewrite_first_if(
    e: &mut Expr,
    f: &mut impl FnMut(&Expr) -> Result<Expr, ()>,
) -> Result<bool, ()> {
    rewrite_if(e, f, None, false)
}

fn rewrite_if(
    e: &mut Expr,
    f: &mut impl FnMut(&Expr) -> Result<Expr, ()>,
    target: Option<&Expr>,
    all: bool,
) -> Result<bool, ()> {
    let matches = matches!(&e.kind, ExprKind::If { .. }) && target.is_none_or(|target| e == target);
    if matches {
        let replacement = f(e)?;
        *e = replacement;
        return Ok(true);
    }
    match &mut e.kind {
        ExprKind::Binary { lhs, rhs, .. } => {
            let left = rewrite_if(lhs, f, target, all)?;
            let right = if all || !left {
                rewrite_if(rhs, f, target, all)?
            } else {
                false
            };
            Ok(left || right)
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Propagate(expr)
        | ExprKind::Await(expr) => rewrite_if(expr, f, target, all),
        ExprKind::Call { callee, args } => {
            let mut found = rewrite_if(callee, f, target, all)?;
            for arg in args {
                if all || !found {
                    found |= rewrite_if(arg, f, target, all)?;
                }
            }
            Ok(found)
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            let mut found = rewrite_if(recv, f, target, all)?;
            for arg in call_args {
                if all || !found {
                    found |= rewrite_if(arg, f, target, all)?;
                }
            }
            Ok(found)
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            rewrite_if(recv, f, target, all)
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            let mut found = rewrite_if(recv, f, target, all)?;
            if all || !found {
                found |= rewrite_if(index, f, target, all)?;
            }
            if all || !found {
                if let Some(Some(end)) = range_end {
                    found |= rewrite_if(end, f, target, all)?;
                }
            }
            Ok(found)
        }
        ExprKind::Tuple(items) => {
            let mut found = false;
            for item in items {
                if all || !found {
                    found |= rewrite_if(item, f, target, all)?;
                }
            }
            Ok(found)
        }
        ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => {
            rewrite_block_first_if(block, f, target, all)
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            // A non-matching outer `if` may contain the target in one of its
            // children.  A matching outer `if` returned above.
            let mut found = rewrite_if(cond, f, target, all)?;
            if all || !found {
                found |= rewrite_block_first_if(then_block, f, target, all)?;
            }
            if all || !found {
                if let Some(other) = else_block {
                    found |= rewrite_if(other, f, target, all)?;
                }
            }
            Ok(found)
        }
        // Do not split inside a binder while proving an enclosing expression.
        // The quantifier handler instantiates the binder first and then splits
        // its body with the fresh variable in both the goal and its guards.
        ExprKind::Quantified { .. } => Ok(false),
        ExprKind::Implies { lhs, rhs, .. } => {
            let left = rewrite_if(lhs, f, target, all)?;
            let right = if all || !left {
                rewrite_if(rhs, f, target, all)?
            } else {
                false
            };
            Ok(left || right)
        }
        ExprKind::TryElse { expr, handler, .. } => {
            let mut found = rewrite_if(expr, f, target, all)?;
            if all || !found {
                found |= rewrite_block_first_if(handler, f, target, all)?;
            }
            Ok(found)
        }
        _ => Ok(false),
    }
}

fn expand_one_contract_branch(
    e: &Expr,
    then_branch: bool,
    inline: &mut impl FnMut(&Block) -> Option<Expr>,
) -> Option<(Expr, Expr)> {
    // Replace only the first occurrence.  The caller recursively splits the
    // resulting whole goal under the added guard; replacing independent copies
    // here could combine different branch choices in one obligation.
    let mut out = e.clone();
    let mut guard = None;
    let found = rewrite_first_if(&mut out, &mut |node| {
        let ExprKind::If {
            cond,
            then_block,
            else_block,
        } = &node.kind
        else {
            return Err(());
        };
        guard = Some((**cond).clone());
        if then_branch {
            inline(then_block).ok_or(())
        } else {
            match else_block.as_deref() {
                Some(Expr {
                    kind: ExprKind::Block(block),
                    ..
                }) => inline(block).ok_or(()),
                Some(other) => Ok(other.clone()),
                None => Err(()),
            }
        }
    })
    .ok()?;
    if !found {
        return None;
    }
    let guard = guard?;
    let guard = if then_branch {
        guard
    } else {
        Expr::new(
            ExprKind::Unary {
                op: UnOp::Not,
                expr: Box::new(guard),
            },
            e.span,
        )
    };
    Some((out, guard))
}

fn expand_contract_defs(e: &Expr, defs: &BTreeMap<String, Expr>, fuel: u32) -> Option<Expr> {
    if fuel == 0 {
        return None;
    }
    let replaced = subst(e, defs);
    if replaced == *e {
        Some(e.clone())
    } else {
        expand_contract_defs(&replaced, defs, fuel - 1)
    }
}

fn contract_path_name(e: &Expr) -> Option<String> {
    let ExprKind::Path { path, args } = &e.kind else {
        return None;
    };
    if args.is_empty() && path.segments.len() == 1 {
        Some(path.segments[0].name.clone())
    } else {
        None
    }
}

/// Normalize pure array reads in a contract.  A read from `a.with(i, v)` is
/// rewritten to `if k == i { v } else { a[k] }`; this is the usual
/// read-over-write equation and leaves only linear arithmetic and boolean
/// case splits for the proof engine.  Definitions are versioned by the
/// lowering pass, so this cannot confuse a shadowed binding with its old value.
fn normalize_contract_expr(
    e: &Expr,
    defs: &BTreeMap<String, Expr>,
    bound: &mut BTreeSet<String>,
    fuel: u32,
    inline: &mut dyn FnMut(&Block) -> Option<Expr>,
) -> Option<Expr> {
    if fuel == 0 {
        return None;
    }
    if let ExprKind::Path { path, args } = &e.kind {
        if args.is_empty() && path.segments.len() == 1 {
            let name = &path.segments[0].name;
            if !bound.contains(name) {
                if let Some(def) = defs.get(name) {
                    return normalize_contract_expr(def, defs, bound, fuel - 1, inline);
                }
            }
        }
    }
    // A return contract is instantiated with the actual returned expression.
    // Projecting a literal tuple or struct constructor must select its actual
    // component; otherwise `lin_of` sees only the placeholder `#expr` and the
    // proof becomes an unrelated uninterpreted field.
    match &e.kind {
        ExprKind::Field { recv, name } => {
            if let ExprKind::StructLit { fields, .. } = &recv.kind {
                if let Some(field) = fields.iter().find(|field| field.name.name == name.name) {
                    return normalize_contract_expr(&field.value, defs, bound, fuel - 1, inline);
                }
            }
        }
        ExprKind::TupleIndex { recv, index } => {
            if let ExprKind::Tuple(items) = &recv.kind {
                if let Some(item) = items.get(*index as usize) {
                    return normalize_contract_expr(item, defs, bound, fuel - 1, inline);
                }
            }
        }
        _ => {}
    }
    let mut out = e.clone();
    match &mut out.kind {
        ExprKind::Binary { lhs, rhs, .. } => {
            **lhs = normalize_contract_expr(lhs, defs, bound, fuel - 1, inline)?;
            **rhs = normalize_contract_expr(rhs, defs, bound, fuel - 1, inline)?;
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Propagate(expr)
        | ExprKind::Await(expr) => {
            **expr = normalize_contract_expr(expr, defs, bound, fuel - 1, inline)?;
        }
        ExprKind::Call { callee, args } => {
            // A callee is a function name, not a value binding.  In
            // particular, `let mid = mid(lo, hi)` must not expand the callee
            // `mid` through the definition of the local `mid` and recurse
            // until the normalization fuel is exhausted.
            let _callee = callee;
            for arg in args {
                *arg = normalize_contract_expr(arg, defs, bound, fuel - 1, inline)?;
            }
        }
        ExprKind::MethodCall {
            recv,
            name,
            call_args,
            ..
        } => {
            // A bound array already carries the length facts for its source
            // identity.  Expanding that identity to a literal or alias here
            // would manufacture a fresh `#len(expression)` atom instead.
            if !(name.name == "len" && call_args.is_empty() && contract_path_name(recv).is_some()) {
                **recv = normalize_contract_expr(recv, defs, bound, fuel - 1, inline)?;
            }
            for arg in call_args {
                *arg = normalize_contract_expr(arg, defs, bound, fuel - 1, inline)?;
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            **recv = normalize_contract_expr(recv, defs, bound, fuel - 1, inline)?;
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            **recv = normalize_contract_expr(recv, defs, bound, fuel - 1, inline)?;
            **index = normalize_contract_expr(index, defs, bound, fuel - 1, inline)?;
            if let Some(Some(end)) = range_end {
                **end = normalize_contract_expr(end, defs, bound, fuel - 1, inline)?;
            }
            if range_end.is_none() {
                // A literal static array has a finite, known contents.  Fold
                // only an in-range literal index; an arbitrary or out-of-range
                // index remains a read atom and must be proved by a case split
                // or rejected, never assigned a fabricated byte.
                if let (Some(bytes), Some(index)) = (static_array_bytes(recv), const_int(index)) {
                    if let Ok(index) = usize::try_from(index) {
                        if let Some(byte) = bytes.get(index) {
                            return Some(Expr::new(
                                ExprKind::Lit(Lit::Int {
                                    value: *byte as i128,
                                    suffix: None,
                                }),
                                e.span,
                            ));
                        }
                    }
                }
                // A read of a value-form `if` or block is not a linear ghost
                // atom.  Push the read into each branch before proving it.
                match &recv.kind {
                    ExprKind::If {
                        cond,
                        then_block,
                        else_block,
                    } => {
                        let then_expr = inline(then_block)?;
                        let else_expr = match else_block.as_deref() {
                            Some(Expr {
                                kind: ExprKind::Block(block),
                                ..
                            }) => inline(block)?,
                            Some(other) => other.clone(),
                            None => return None,
                        };
                        let make_read = |receiver: Expr| {
                            Expr::new(
                                ExprKind::Index {
                                    recv: Box::new(receiver),
                                    index: index.clone(),
                                    range_end: None,
                                    ty_arg: None,
                                },
                                e.span,
                            )
                        };
                        let then_read = normalize_contract_expr(
                            &make_read(then_expr),
                            defs,
                            bound,
                            fuel - 1,
                            inline,
                        )?;
                        let else_read = normalize_contract_expr(
                            &make_read(else_expr),
                            defs,
                            bound,
                            fuel - 1,
                            inline,
                        )?;
                        let if_expr = Expr::new(
                            ExprKind::If {
                                cond: cond.clone(),
                                then_block: Block {
                                    stmts: Vec::new(),
                                    tail: Some(Box::new(then_read)),
                                    span: e.span,
                                },
                                else_block: Some(Box::new(else_read)),
                            },
                            e.span,
                        );
                        return normalize_contract_expr(&if_expr, defs, bound, fuel - 1, inline);
                    }
                    ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => {
                        let receiver = inline(block)?;
                        let read = Expr::new(
                            ExprKind::Index {
                                recv: Box::new(receiver),
                                index: index.clone(),
                                range_end: None,
                                ty_arg: None,
                            },
                            e.span,
                        );
                        return normalize_contract_expr(&read, defs, bound, fuel - 1, inline);
                    }
                    _ => {}
                }
                let ExprKind::MethodCall {
                    recv: base,
                    name,
                    call_args,
                    ..
                } = &recv.kind
                else {
                    return Some(out);
                };
                if !matches!(name.name.as_str(), "with" | "set") || call_args.len() != 2 {
                    return Some(out);
                }
                let write_index = call_args[0].clone();
                let value = call_args[1].clone();
                let condition = contract_cmp(BinOp::Eq, index, &write_index, e.span);
                let then_block = Block {
                    stmts: Vec::new(),
                    tail: Some(Box::new(value)),
                    span: e.span,
                };
                let old_read = Expr::new(
                    ExprKind::Index {
                        recv: base.clone(),
                        index: index.clone(),
                        range_end: None,
                        ty_arg: None,
                    },
                    e.span,
                );
                let if_expr = Expr::new(
                    ExprKind::If {
                        cond: Box::new(condition),
                        then_block,
                        else_block: Some(Box::new(old_read)),
                    },
                    e.span,
                );
                return normalize_contract_expr(&if_expr, defs, bound, fuel - 1, inline);
            }
        }
        ExprKind::Tuple(items) => {
            for item in items {
                *item = normalize_contract_expr(item, defs, bound, fuel - 1, inline)?;
            }
        }
        ExprKind::If {
            cond, else_block, ..
        } => {
            **cond = normalize_contract_expr(cond, defs, bound, fuel - 1, inline)?;
            if let Some(other) = else_block {
                **other = normalize_contract_expr(other, defs, bound, fuel - 1, inline)?;
            }
        }
        ExprKind::Quantified { params, body, .. } => {
            let mut inserted = Vec::new();
            for param in params.iter() {
                if let ParamKind::Named { name, .. } = &param.kind {
                    if bound.insert(name.name.clone()) {
                        inserted.push(name.name.clone());
                    }
                }
            }
            **body = normalize_contract_expr(body, defs, bound, fuel - 1, inline)?;
            for name in inserted {
                bound.remove(&name);
            }
        }
        ExprKind::Implies { lhs, rhs, .. } => {
            **lhs = normalize_contract_expr(lhs, defs, bound, fuel - 1, inline)?;
            **rhs = normalize_contract_expr(rhs, defs, bound, fuel - 1, inline)?;
        }
        ExprKind::TryElse { expr, handler, .. } => {
            **expr = normalize_contract_expr(expr, defs, bound, fuel - 1, inline)?;
            if let Some(tail) = &mut handler.tail {
                **tail = normalize_contract_expr(tail, defs, bound, fuel - 1, inline)?;
            }
        }
        _ => {}
    }
    Some(out)
}

fn collect_contract_linear_replacements(e: &Expr, out: &mut BTreeMap<String, Expr>) {
    match &e.kind {
        ExprKind::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            // A path can be replaced by a distinct linear expression under
            // this equality.  Reject circular rules such as `x == x + 1`;
            // they are not a definition of `x` and must not drive congruence.
            if let Some(name) = contract_path_name(rhs) {
                if contract_path_name(lhs).is_none()
                    && lin_of(lhs).is_some()
                    && !expr_mentions_any(lhs, &BTreeSet::from([name.clone()]))
                {
                    out.insert(name, (**lhs).clone());
                }
            }
            if let Some(name) = contract_path_name(lhs) {
                if contract_path_name(rhs).is_none()
                    && lin_of(rhs).is_some()
                    && !expr_mentions_any(rhs, &BTreeSet::from([name.clone()]))
                {
                    out.insert(name, (**rhs).clone());
                }
            }
        }
        ExprKind::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            collect_contract_linear_replacements(lhs, out);
            collect_contract_linear_replacements(rhs, out);
        }
        _ => {}
    }
}

fn collect_contract_index_equalities(e: &Expr, out: &mut Vec<(String, String)>) {
    match &e.kind {
        ExprKind::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } => {
            if let (Some(a), Some(b)) = (contract_path_name(lhs), contract_path_name(rhs)) {
                if a != b {
                    out.push((a, b));
                }
            }
        }
        ExprKind::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            collect_contract_index_equalities(lhs, out);
            collect_contract_index_equalities(rhs, out);
        }
        _ => {}
    }
}

/// Use path equalities already present in a case to identify reads at the same
/// index.  This is congruence, not an arithmetic assumption: the substitution
/// is valid only under the guards in `conditions`.  Equal paths are replaced
/// simultaneously by one representative of their connected component; using
/// an arbitrary one-direction map would lose equalities such as `i == j` and
/// `j == k`.
fn rewrite_contract_equalities(e: &Expr, conditions: &[Expr]) -> Expr {
    let mut linear_replacements = BTreeMap::new();
    for condition in conditions {
        collect_contract_linear_replacements(condition, &mut linear_replacements);
    }
    let e = subst(e, &linear_replacements);
    let mut edges = Vec::new();
    for condition in conditions {
        collect_contract_index_equalities(condition, &mut edges);
    }
    if edges.is_empty() {
        return e;
    }
    let mut adjacency: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for (a, b) in edges {
        adjacency.entry(a.clone()).or_default().insert(b.clone());
        adjacency.entry(b).or_default().insert(a);
    }
    let mut assigned = BTreeSet::new();
    let mut replacements = BTreeMap::new();
    for start in adjacency.keys().cloned().collect::<Vec<_>>() {
        if assigned.contains(&start) {
            continue;
        }
        let mut component = BTreeSet::new();
        let mut pending = vec![start];
        while let Some(name) = pending.pop() {
            if !component.insert(name.clone()) {
                continue;
            }
            if let Some(next) = adjacency.get(&name) {
                pending.extend(next.iter().cloned());
            }
        }
        assigned.extend(component.iter().cloned());
        let representative = component.iter().next().cloned().unwrap();
        for name in component {
            if name != representative {
                replacements.insert(name, contract_path(representative.clone(), e.span));
            }
        }
    }
    subst(&e, &replacements)
}

fn contract_path(name: String, span: Span) -> Expr {
    Expr::new(
        ExprKind::Path {
            path: Path::single(Ident::new(name, span)),
            args: Vec::new(),
        },
        span,
    )
}

/// Compare contract expressions modulo source spans.  Expressions from
/// separate arms have different spans even when they denote the same value.
/// The rendered expression is checked as well, so lossy diagnostic rendering
/// cannot make two different forms equal.
fn same_contract_expr(a: &Expr, b: &Expr) -> bool {
    fn key(e: &Expr) -> String {
        let debug = format!("{e:?}");
        let mut out = String::with_capacity(debug.len());
        let mut rest = debug.as_str();
        while let Some(pos) = rest.find("span: ") {
            out.push_str(&rest[..pos]);
            out.push_str("span: ?");
            rest = &rest[pos + "span: ".len()..];
            let end = rest.find([',', '}', ')']).unwrap_or(rest.len());
            rest = &rest[end..];
        }
        out.push_str(rest);
        out
    }
    expr_text(a) == expr_text(b) && key(a) == key(b)
}

/// Keep only contract definitions that have the same source value on every
/// continuing control-flow path.  A definition from one arm is not a fact at
/// the join, even when the corresponding runtime binding is merged there.
fn intersect_contract_defs(contexts: &[BTreeMap<String, Expr>]) -> BTreeMap<String, Expr> {
    let Some((first, rest)) = contexts.split_first() else {
        return BTreeMap::new();
    };
    first
        .iter()
        .filter(|(name, value)| {
            rest.iter().all(|context| {
                context
                    .get(*name)
                    .is_some_and(|other| same_contract_expr(value, other))
            })
        })
        .map(|(name, value)| (name.clone(), value.clone()))
        .collect()
}

fn intersect_exprs(contexts: &[Vec<Expr>]) -> Vec<Expr> {
    let Some((first, rest)) = contexts.split_first() else {
        return Vec::new();
    };
    first
        .iter()
        .filter(|expr| {
            rest.iter()
                .all(|context| context.iter().any(|other| same_contract_expr(expr, other)))
        })
        .cloned()
        .collect()
}

/// Return the receiver and fresh index of a linear array read.  Keeping the
/// source expression (rather than parsing its ghost name) lets the congruence
/// rule construct exactly the same read atom on both sides.
fn fresh_index_read(e: &Expr) -> Option<(Expr, String)> {
    let ExprKind::Index {
        recv,
        index,
        range_end: None,
        ty_arg: None,
        ..
    } = &e.kind
    else {
        return None;
    };
    let name = contract_path_name(index)?;
    if !name.starts_with("#qc") {
        return None;
    }
    Some(((**recv).clone(), name))
}

fn collect_fresh_index_reads(e: &Expr, out: &mut Vec<Expr>) {
    let mut candidates = Vec::new();
    collect_quantifier_candidates(e, &mut candidates);
    out.extend(
        candidates
            .into_iter()
            .filter(|candidate| fresh_index_read(candidate).is_some()),
    );
}

fn contains_index_expr(e: &Expr) -> bool {
    let mut candidates = Vec::new();
    collect_quantifier_candidates(e, &mut candidates);
    candidates
        .iter()
        .any(|candidate| matches!(&candidate.kind, ExprKind::Index { .. }))
}

fn contains_static_array_read(e: &Expr) -> bool {
    let mut candidates = Vec::new();
    collect_quantifier_candidates(e, &mut candidates);
    candidates.iter().any(|candidate| {
        matches!(&candidate.kind, ExprKind::Index { recv, range_end: None, .. }
            if static_array_bytes(recv).is_some())
    })
}

fn has_index_bound_guard(e: &Expr, name: &str, op: BinOp, bound: i128) -> bool {
    match &e.kind {
        ExprKind::Binary {
            op: actual,
            lhs,
            rhs,
            ..
        } if actual == &op => {
            let left =
                contract_path_name(lhs) == Some(name.to_string()) && const_int(rhs) == Some(bound);
            let right =
                contract_path_name(rhs) == Some(name.to_string()) && const_int(lhs) == Some(bound);
            left || right
                || has_index_bound_guard(lhs, name, op.clone(), bound)
                || has_index_bound_guard(rhs, name, op.clone(), bound)
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            has_index_bound_guard(lhs, name, op.clone(), bound)
                || has_index_bound_guard(rhs, name, op.clone(), bound)
        }
        ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => block
            .tail
            .as_deref()
            .is_some_and(|tail| has_index_bound_guard(tail, name, op, bound)),
        ExprKind::Unary { expr, .. } => has_index_bound_guard(expr, name, op, bound),
        _ => false,
    }
}

/// Recognize the equality guard installed by the congruence split.  Empty
/// blocks are transparent to the linear guard parser but deliberately opaque
/// to `rewrite_contract_equalities`, so the guard survives until emission.
fn has_path_equality_guard(e: &Expr, a: &str, b: &str) -> bool {
    match &e.kind {
        ExprKind::Block(block) if block.stmts.is_empty() => block
            .tail
            .as_deref()
            .is_some_and(|tail| has_path_equality_guard(tail, a, b)),
        ExprKind::Unary {
            op: UnOp::Not,
            expr,
        } => has_path_equality_guard(expr, a, b),
        ExprKind::Binary {
            op: BinOp::Eq | BinOp::Ne,
            lhs,
            rhs,
            ..
        } => {
            let (Some(left), Some(right)) = (contract_path_name(lhs), contract_path_name(rhs))
            else {
                return false;
            };
            (left == a && right == b) || (left == b && right == a)
        }
        _ => false,
    }
}

fn contract_guard_block(e: Expr) -> Expr {
    let span = e.span;
    Expr::new(
        ExprKind::Block(Block {
            stmts: Vec::new(),
            tail: Some(Box::new(e)),
            span,
        }),
        span,
    )
}

fn quantified_parts(e: &Expr) -> Option<(&[lattice_ast::surface::Param], &Expr)> {
    let ExprKind::Quantified {
        forall: true,
        params,
        body,
    } = &e.kind
    else {
        return None;
    };
    Some((params, body))
}

fn quantified_int(value: i128, span: Span) -> Expr {
    Expr::new(
        ExprKind::Lit(Lit::Int {
            value,
            suffix: None,
        }),
        span,
    )
}

/// The exact integer domain of a quantified parameter.  This is used in both
/// directions: a universal goal gets an arbitrary member of the domain, while
/// a universal assumption may only be instantiated with a member of it.
/// `Nat[lo..hi]` is a closed interval; `Fin[n]` is `0 <= k < n`.
fn quantified_param_range_conditions(
    param: &lattice_ast::surface::Param,
    value: &Expr,
    map: &BTreeMap<String, Expr>,
    span: Span,
) -> Option<Vec<Expr>> {
    let ParamKind::Named { ty, .. } = &param.kind else {
        return None;
    };
    let head = head_name(ty);
    let args = type_args(ty);
    let mut conditions = Vec::new();
    match head.as_str() {
        "Int" => {}
        "Nat" => {
            if args.is_empty() {
                conditions.push(contract_cmp(
                    BinOp::Le,
                    &quantified_int(0, span),
                    value,
                    span,
                ));
            } else if args.len() == 1 {
                let TypeArg::Range(lo, hi) = &args[0] else {
                    return None;
                };
                conditions.push(contract_cmp(BinOp::Le, &subst(lo, map), value, span));
                if let Some(hi) = hi {
                    conditions.push(contract_cmp(BinOp::Le, value, &subst(hi, map), span));
                }
            } else {
                return None;
            }
        }
        "Fin" => {
            if args.len() != 1 {
                return None;
            }
            let n = type_arg_expr(&args[0])?;
            conditions.push(contract_cmp(
                BinOp::Le,
                &quantified_int(0, span),
                value,
                span,
            ));
            conditions.push(contract_cmp(BinOp::Lt, value, &subst(&n, map), span));
        }
        _ => {
            let (lo, hi) = fixed_integer_bounds(ty)?;
            conditions.push(contract_cmp(
                BinOp::Le,
                &quantified_int(lo, span),
                value,
                span,
            ));
            conditions.push(contract_cmp(
                BinOp::Le,
                value,
                &quantified_int(hi, span),
                span,
            ));
        }
    }
    Some(conditions)
}

/// Check the linear shape once with dummy witnesses.  Actual instantiation is
/// still required at each obligation; this check only rejects unsupported
/// contract syntax early instead of failing again for every obligation.
fn quantified_clause_supported(e: &Expr) -> bool {
    let Some((params, body)) = quantified_parts(e) else {
        return false;
    };
    let mut map = BTreeMap::new();
    for param in params {
        let ParamKind::Named { name, .. } = &param.kind else {
            return false;
        };
        let value = quantified_int(0, e.span);
        let Some(ranges) = quantified_param_range_conditions(param, &value, &map, e.span) else {
            return false;
        };
        for condition in ranges {
            if linear_condition_cases(&condition, true).is_none() {
                return false;
            }
        }
        map.insert(name.name.clone(), value);
    }
    linear_condition_cases(&subst(body, &map), true).is_some()
}

/// Split only the top-level conjunction of a loop invariant.  Quantified
/// components are handled as universally quantified assumptions; arithmetic
/// components can be added directly as linear hypotheses.
fn loop_invariant_components(e: &Expr) -> Vec<Expr> {
    if let ExprKind::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = &e.kind
    {
        let mut out = loop_invariant_components(lhs);
        out.extend(loop_invariant_components(rhs));
        out
    } else {
        vec![e.clone()]
    }
}

/// Whether every component of a loop invariant has a proof/assumption
/// representation in the existing linear contract machinery.  This is a
/// fail-closed shape check; actual proof obligations are still emitted.
fn loop_invariant_supported(e: &Expr) -> bool {
    loop_invariant_components(e).iter().all(|component| {
        if matches!(component.kind, ExprKind::Quantified { .. }) {
            quantified_clause_supported(component)
        } else {
            linear_condition_cases(component, true).is_some()
        }
    })
}

/// `true` when `ty` names one of `params` (a type or a const parameter).
///
/// This mirrors the surface representation used by [`infer_types`]: a bare
/// single-segment path, including a symbolic const used in a type position.
fn mentions_param(ty: &Type, params: &[String]) -> bool {
    match &ty.kind {
        TypeKind::Own(inner) | TypeKind::Slice(inner) => mentions_param(inner, params),
        TypeKind::Borrow { inner, .. } => mentions_param(inner, params),
        TypeKind::Tuple(items) => items.iter().any(|t| mentions_param(t, params)),
        TypeKind::Path { path, args } => {
            (args.is_empty() && path.segments.len() == 1 && params.contains(&path.segments[0].name))
                || args.iter().any(|arg| match arg {
                    TypeArg::Type(t) => mentions_param(t, params),
                    TypeArg::Const(_) | TypeArg::Lifetime(_) | TypeArg::Range(_, _) => false,
                })
        }
        _ => false,
    }
}

fn instantiate_quantified_with_values(e: &Expr, values: &[Expr]) -> Option<Expr> {
    let (params, body) = quantified_parts(e)?;
    if params.len() != values.len() {
        return None;
    }
    let mut map = BTreeMap::new();
    for (param, value) in params.iter().zip(values) {
        let ParamKind::Named { name, .. } = &param.kind else {
            return None;
        };
        map.insert(name.name.clone(), value.clone());
    }
    Some(subst(body, &map))
}

fn quantified_range_conditions(e: &Expr, values: &[Expr]) -> Option<Vec<Expr>> {
    let (params, _) = quantified_parts(e)?;
    if params.len() != values.len() {
        return None;
    }
    // Bounds may mention earlier binders, so install each value only after
    // constructing that parameter's range.  This also avoids capturing a
    // candidate that happens to use a later binder's source name.
    let mut map = BTreeMap::new();
    let mut conditions = Vec::new();
    for (param, value) in params.iter().zip(values) {
        let ParamKind::Named { name, .. } = &param.kind else {
            return None;
        };
        conditions.extend(quantified_param_range_conditions(
            param, value, &map, e.span,
        )?);
        map.insert(name.name.clone(), value.clone());
    }
    Some(conditions)
}

/// Collect the linear expressions and index operands from a pure value.  This
/// is used only as a finite set of *instantiation candidates* for universal
/// assumptions; it never turns an expression into an assumed fact by itself.
fn collect_quantifier_candidates(e: &Expr, out: &mut Vec<Expr>) {
    if lin_of(e).is_some() {
        out.push(e.clone());
    }
    match &e.kind {
        ExprKind::Array { elems } => {
            for elem in elems {
                collect_quantifier_candidates(elem, out);
            }
        }
        ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => {
            collect_quantifier_candidates_in_block(block, out);
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_quantifier_candidates(cond, out);
            collect_quantifier_candidates_in_block(then_block, out);
            if let Some(other) = else_block {
                collect_quantifier_candidates(other, out);
            }
        }
        ExprKind::Tuple(items) => {
            for item in items {
                collect_quantifier_candidates(item, out);
            }
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Propagate(expr)
        | ExprKind::Await(expr) => collect_quantifier_candidates(expr, out),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_quantifier_candidates(lhs, out);
            collect_quantifier_candidates(rhs, out);
        }
        ExprKind::Call { callee, args } => {
            collect_quantifier_candidates(callee, out);
            for arg in args {
                collect_quantifier_candidates(arg, out);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            collect_quantifier_candidates(recv, out);
            for arg in call_args {
                collect_quantifier_candidates(arg, out);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            collect_quantifier_candidates(recv, out);
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            collect_quantifier_candidates(recv, out);
            collect_quantifier_candidates(index, out);
            if let Some(Some(end)) = range_end {
                collect_quantifier_candidates(end, out);
            }
        }
        ExprKind::StructLit { fields, base, .. } => {
            for field in fields {
                collect_quantifier_candidates(&field.value, out);
            }
            if let Some(base) = base {
                collect_quantifier_candidates(base, out);
            }
        }
        ExprKind::TryElse { expr, handler, .. } => {
            collect_quantifier_candidates(expr, out);
            collect_quantifier_candidates_in_block(handler, out);
        }
        ExprKind::Implies { lhs, rhs, .. } => {
            collect_quantifier_candidates(lhs, out);
            collect_quantifier_candidates(rhs, out);
        }
        // A quantified body has its own binders.  Do not leak those names into
        // the enclosing function's candidate environment.
        ExprKind::Quantified { .. } => {}
        ExprKind::Match { .. }
        | ExprKind::For { .. }
        | ExprKind::While { .. }
        | ExprKind::Fold { .. }
        | ExprKind::Step { .. }
        | ExprKind::Par { .. }
        | ExprKind::Closure { .. }
        | ExprKind::MacroCall { .. }
        | ExprKind::Builtin(_)
        | ExprKind::Lit(_)
        | ExprKind::Path { .. } => {}
    }
}

fn collect_quantifier_candidates_in_block(block: &Block, out: &mut Vec<Expr>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::Assert { cond: value, .. }
            | Stmt::Done { value, .. }
            | Stmt::Yield { value, .. }
            | Stmt::Stop { value, .. }
            | Stmt::Expr(value)
            | Stmt::Value(value) => collect_quantifier_candidates(value, out),
            Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
                for value in values {
                    collect_quantifier_candidates(value, out);
                }
            }
            Stmt::Next { assigns, .. } => {
                for assign in assigns {
                    collect_quantifier_candidates(&assign.value, out);
                }
            }
            Stmt::Continue { .. } | Stmt::SendTag { .. } => {}
            Stmt::AssignPlace { place, value, .. } => {
                for step in &place.steps {
                    if let lattice_ast::surface::PlaceStep::Index(index) = step {
                        collect_quantifier_candidates(index, out);
                    }
                }
                collect_quantifier_candidates(value, out);
            }
        }
    }
    if let Some(tail) = &block.tail {
        collect_quantifier_candidates(tail, out);
    }
}

fn contract_not(e: &Expr) -> Expr {
    Expr::new(
        ExprKind::Unary {
            op: UnOp::Not,
            expr: Box::new(e.clone()),
        },
        e.span,
    )
}

fn contract_cmp(op: BinOp, lhs: &Expr, rhs: &Expr, span: Span) -> Expr {
    Expr::new(
        ExprKind::Binary {
            op,
            lhs: Box::new(lhs.clone()),
            rhs: Box::new(rhs.clone()),
        },
        span,
    )
}

/// Whether a list of path conditions has no satisfying linear case.
/// Unsupported guard forms return `false`; they are left for the ordinary
/// obligation path rather than being treated as contradictions.
fn conditions_contradictory(conditions: &[Expr]) -> bool {
    match linear_guard_cases(conditions) {
        Some(cases) => cases.is_empty(),
        None => false,
    }
}

/// The tactic named by `init by <tactic>`, defaulting to `lia` (§3.3).
fn proof_tactic(p: Option<&lattice_ast::surface::Proof>) -> String {
    match p.and_then(|p| p.steps.first()) {
        Some(step) => step.name.name.clone(),
        None => "lia".to_string(),
    }
}

fn constraints_of(e: &Expr, positive: bool) -> Option<Vec<LinExpr>> {
    if let ExprKind::Block(block) = &e.kind {
        if block.stmts.is_empty() {
            if let Some(tail) = block.tail.as_deref() {
                return constraints_of(tail, positive);
            }
        }
        return None;
    }
    if let ExprKind::Lit(Lit::Bool(value)) = &e.kind {
        // A true literal contributes no constraint; a false literal is the
        // unsatisfiable goal `1 <= 0`.  This also makes `true && P` and
        // `false || P` compose with the ordinary comparison rules.
        return Some(if *value == positive {
            Vec::new()
        } else {
            vec![LinExpr::constant(1)]
        });
    }
    if let ExprKind::Binary {
        op: BinOp::And,
        lhs,
        rhs,
    } = &e.kind
    {
        if positive {
            let mut v = constraints_of(lhs, true)?;
            v.extend(constraints_of(rhs, true)?);
            return Some(v);
        }
        return None;
    }
    if let ExprKind::Binary {
        op: BinOp::Or,
        lhs,
        rhs,
    } = &e.kind
    {
        if !positive {
            let mut v = constraints_of(lhs, false)?;
            v.extend(constraints_of(rhs, false)?);
            return Some(v);
        }
        return None;
    }
    if let ExprKind::Unary {
        op: UnOp::Not,
        expr,
    } = &e.kind
    {
        return constraints_of(expr, !positive);
    }
    if let ExprKind::Binary { op, lhs, rhs } = &e.kind {
        let (a, b) = (lin_of(lhs)?, lin_of(rhs)?);
        return constraints_from_cmp(op, &a, &b, positive);
    }
    None
}

/// Convert a boolean guard to a finite set of linear hypothesis sets.  A
/// disequality is a disjunction (`a < b` or `a > b`), not a pair of
/// hypotheses; keeping that distinction is essential for sound branch
/// refinement.
fn linear_condition_cases(e: &Expr, positive: bool) -> Option<Vec<Vec<LinExpr>>> {
    if let ExprKind::Block(block) = &e.kind {
        if block.stmts.is_empty() {
            if let Some(tail) = block.tail.as_deref() {
                return linear_condition_cases(tail, positive);
            }
        }
        return None;
    }
    if let ExprKind::Lit(Lit::Bool(value)) = &e.kind {
        return Some(if *value == positive {
            vec![Vec::new()]
        } else {
            vec![vec![LinExpr::constant(1)]]
        });
    }
    if let ExprKind::Unary {
        op: UnOp::Not,
        expr,
    } = &e.kind
    {
        return linear_condition_cases(expr, !positive);
    }
    if let ExprKind::Implies { lhs, rhs, iff } = &e.kind {
        if *iff {
            return None;
        }
        if positive {
            // `a -> b` is `!a || b`.
            let mut out = linear_condition_cases(lhs, false)?;
            out.extend(linear_condition_cases(rhs, true)?);
            return Some(out);
        }
        // `!(a -> b)` is `a && !b`.
        let left = linear_condition_cases(lhs, true)?;
        let right = linear_condition_cases(rhs, false)?;
        return Some(cartesian_cases(&left, &right));
    }
    if let ExprKind::Binary { op, lhs, rhs } = &e.kind {
        match op {
            BinOp::And => {
                if positive {
                    let left = linear_condition_cases(lhs, true)?;
                    let right = linear_condition_cases(rhs, true)?;
                    return Some(cartesian_cases(&left, &right));
                }
                let mut out = linear_condition_cases(lhs, false)?;
                out.extend(linear_condition_cases(rhs, false)?);
                return Some(out);
            }
            BinOp::Or => {
                if positive {
                    let mut out = linear_condition_cases(lhs, true)?;
                    out.extend(linear_condition_cases(rhs, true)?);
                    return Some(out);
                }
                let left = linear_condition_cases(lhs, false)?;
                let right = linear_condition_cases(rhs, false)?;
                return Some(cartesian_cases(&left, &right));
            }
            BinOp::Eq | BinOp::Ne => {
                let equality = if *op == BinOp::Eq {
                    positive
                } else {
                    !positive
                };
                if equality {
                    let (a, b) = (lin_of(lhs)?, lin_of(rhs)?);
                    return constraints_from_cmp(&BinOp::Eq, &a, &b, true).map(|cs| vec![cs]);
                }
                // `a != b`, over integers, is exactly `a < b || a > b`.
                let (a, b) = (lin_of(lhs)?, lin_of(rhs)?);
                let diff = a.checked_sub(&b)?;
                return Some(vec![
                    vec![diff.clone().checked_add(&LinExpr::constant(1))?],
                    vec![diff.checked_neg()?.checked_add(&LinExpr::constant(1))?],
                ]);
            }
            _ => {}
        }
        return constraints_of(e, positive).map(|cs| vec![cs]);
    }
    constraints_of(e, positive).map(|cs| vec![cs])
}

fn cartesian_cases(left: &[Vec<LinExpr>], right: &[Vec<LinExpr>]) -> Vec<Vec<LinExpr>> {
    let mut out = Vec::new();
    for a in left {
        for b in right {
            let mut case = a.clone();
            case.extend(b.clone());
            out.push(case);
        }
    }
    out
}

/// Add two normalised linear hypotheses without allowing integer overflow to
/// turn a failed check into a contradiction.
fn checked_linear_sum(a: &LinExpr, b: &LinExpr) -> Option<LinExpr> {
    let mut out = a.clone();
    for (name, coefficient) in &b.coeffs {
        let old = out.coeffs.get(name).copied().unwrap_or(0);
        out.coeffs
            .insert(name.clone(), old.checked_add(*coefficient)?);
    }
    out.constant = out.constant.checked_add(b.constant)?;
    out.normalize();
    Some(out)
}

/// A case is vacuous when one hypothesis is already `c > 0`, or two
/// hypotheses add to `c > 0`.  Both are directly checkable Farkas proofs;
/// unlike a textual atom comparison, this also handles `i < j` together with
/// `i == j` after their linear guards have been expanded.
fn linear_case_contradictory(case: &[LinExpr]) -> bool {
    for (index, a) in case.iter().enumerate() {
        if a.coeffs.is_empty() && a.constant > 0 {
            return true;
        }
        for b in &case[index + 1..] {
            let Some(sum) = checked_linear_sum(a, b) else {
                continue;
            };
            if sum.coeffs.is_empty() && sum.constant > 0 {
                return true;
            }
        }
    }
    false
}

fn linear_guard_cases(conditions: &[Expr]) -> Option<Vec<Vec<LinExpr>>> {
    let mut cases = vec![Vec::new()];
    for condition in conditions {
        let next = linear_condition_cases(condition, true)?;
        cases = cartesian_cases(&cases, &next)
            .into_iter()
            .filter(|case| !linear_case_contradictory(case))
            .collect();
        if cases.is_empty() {
            return Some(Vec::new());
        }
    }
    Some(cases)
}

fn constraints_from_cmp(
    op: &BinOp,
    a: &LinExpr,
    b: &LinExpr,
    positive: bool,
) -> Option<Vec<LinExpr>> {
    let diff = a.clone().checked_sub(b)?;
    let one = LinExpr::constant(1);
    let out = match (op, positive) {
        (BinOp::Lt, true) => vec![diff.checked_add(&one)?],
        (BinOp::Le, true) => vec![diff],
        (BinOp::Gt, true) => vec![diff.checked_neg()?.checked_add(&one)?],
        (BinOp::Ge, true) => vec![diff.checked_neg()?],
        (BinOp::Eq, true) => vec![diff.clone(), diff.checked_neg()?],
        // ¬(a < b) is a >= b, ¬(a <= b) is a >= b + 1, ¬(a == b) is a disjunction
        (BinOp::Lt, false) => vec![diff.checked_neg()?],
        (BinOp::Le, false) => vec![diff.checked_neg()?.checked_add(&one)?],
        // ¬(`a > b`) is `a <= b`; ¬(`a >= b`) is `a < b`, i.e.
        // `a + 1 <= b` for integers.  These two negative-polarity rules are
        // easy to get wrong by one and are exactly what early-return guards
        // rely on.
        (BinOp::Gt, false) => vec![diff],
        (BinOp::Ge, false) => vec![diff.checked_add(&one)?],
        (BinOp::Eq, false) => return None,
        _ => return None,
    };
    Some(out)
}

/// The symbol of an impl method (§3.2). Methods of `impl Trait[Arg] for T`
/// carry the argument head, so `impl From[A] for T` and `impl From[B] for T`
/// lower to different functions.
pub fn method_symbol(owner: &str, name: &str, arg: Option<&str>) -> String {
    match arg {
        Some(a) => format!("{owner}::{name}@{a}"),
        None => format!("{owner}::{name}"),
    }
}

fn ghost_name(name: &str) -> String {
    name.to_string()
}

/// Whether a ghost symbol mentions a source name as a complete token.  Ghost
/// names contain expressions such as `#len(xs)` and `#mid(lo, hi)`, so plain
/// substring matching would also match unrelated names such as `xs2`.
fn ghost_mentions(key: &str, name: &str) -> bool {
    key.match_indices(name).any(|(i, _)| {
        let before = key[..i].chars().next_back();
        let after = key[i + name.len()..].chars().next();
        before.is_none_or(|c| !c.is_alphanumeric() && c != '_')
            && after.is_none_or(|c| !c.is_alphanumeric() && c != '_')
    })
}

/// Rename source-name occurrences in an opaque ghost symbol.  Ghost symbols
/// include `#len(x)` and `#mid(x, y)`, so renaming only the whole symbol would
/// leave stale facts behind.  Internal retired names deliberately do not contain
/// the source name, and therefore are not renamed again by a later shadowing
/// step.
fn rename_ghost_symbol(symbol: &str, from: &str, to: &str) -> String {
    if from.is_empty() || !ghost_mentions(symbol, from) {
        return symbol.to_string();
    }
    let mut out = String::with_capacity(symbol.len());
    let mut rest = symbol;
    while let Some(i) = rest.find(from) {
        let before = rest[..i].chars().next_back();
        let after = rest[i + from.len()..].chars().next();
        let boundary = before.is_none_or(|c| !c.is_alphanumeric() && c != '_')
            && after.is_none_or(|c| !c.is_alphanumeric() && c != '_');
        out.push_str(&rest[..i]);
        if boundary {
            out.push_str(to);
        } else {
            out.push_str(from);
        }
        rest = &rest[i + from.len()..];
    }
    out.push_str(rest);
    out
}

fn rename_ghost_expr(expr: &LinExpr, from: &str, to: &str) -> LinExpr {
    let coeffs = expr
        .coeffs
        .iter()
        .map(|(name, coeff)| (rename_ghost_symbol(name, from, to), *coeff))
        .collect();
    LinExpr {
        coeffs,
        constant: expr.constant,
    }
}

/// Translate references to bindings retired by a shadowing pattern into their
/// fresh ghost identities.  This is simultaneous substitution: `let (x, y) =
/// (y, x)` must not turn into a sequential rename.
fn retired_value_expr(value: &Expr, rebound: &BTreeMap<String, String>) -> Expr {
    let map = rebound
        .iter()
        .map(|(name, old)| {
            let replacement = Expr::new(
                ExprKind::Path {
                    path: Path::single(Ident::new(old.clone(), value.span)),
                    args: Vec::new(),
                },
                value.span,
            );
            (name.clone(), replacement)
        })
        .collect();
    subst(value, &map)
}

/// Does an expression mention a name being rebound?  The value-fact recorder
/// only needs the expression forms below; other forms have no linear value
/// fact to record and are conservatively ignored here.
fn expr_mentions_any(e: &Expr, names: &BTreeSet<String>) -> bool {
    match &e.kind {
        ExprKind::Path { path, .. } => path.segments.iter().any(|id| names.contains(&id.name)),
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Propagate(expr)
        | ExprKind::Await(expr) => expr_mentions_any(expr, names),
        ExprKind::Binary { lhs, rhs, .. } => {
            expr_mentions_any(lhs, names) || expr_mentions_any(rhs, names)
        }
        ExprKind::Call { callee, args } => {
            expr_mentions_any(callee, names) || args.iter().any(|a| expr_mentions_any(a, names))
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            expr_mentions_any(recv, names) || call_args.iter().any(|a| expr_mentions_any(a, names))
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            expr_mentions_any(recv, names)
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            expr_mentions_any(recv, names)
                || expr_mentions_any(index, names)
                || matches!(range_end, Some(Some(end)) if expr_mentions_any(end, names))
        }
        ExprKind::Tuple(exprs) => exprs.iter().any(|e| expr_mentions_any(e, names)),
        ExprKind::Quantified { params, body, .. } => {
            let mut free = names.clone();
            for param in params {
                if let ParamKind::Named { name, .. } = &param.kind {
                    free.remove(&name.name);
                }
            }
            expr_mentions_any(body, &free)
        }
        ExprKind::Implies { lhs, rhs, .. } => {
            expr_mentions_any(lhs, names) || expr_mentions_any(rhs, names)
        }
        _ => {
            // Unsupported expression forms must not hide a free occurrence
            // from invalidation.  Debug rendering covers the complete syntax
            // tree; a false positive only drops a fact or skips an equality.
            let text = format!("{e:?}");
            names.iter().any(|name| ghost_mentions(&text, name))
        }
    }
}

fn binop_text(op: &BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::In => "in",
    }
}

fn unop_text(op: &UnOp) -> &'static str {
    match op {
        UnOp::Neg => "-",
        UnOp::Not => "!",
        UnOp::Deref => "&",
        UnOp::MutRef => "&mut ",
    }
}

fn lit_text(lit: &Lit) -> String {
    match lit {
        Lit::Int { value, suffix } => {
            format!("{}{}", value, suffix.clone().unwrap_or_default())
        }
        Lit::Float { value, suffix } => {
            format!("{:?}{}", value, suffix.clone().unwrap_or_default())
        }
        Lit::Str(s) => format!("{s:?}"),
        Lit::ByteStr(bytes) => format!("b{bytes:?}"),
        Lit::Char(c) => format!("{c:?}"),
        Lit::Bool(v) => v.to_string(),
        Lit::Hash(h) => format!("#{h}"),
        Lit::HashIdent(h) => format!("#{h}"),
    }
}

/// Textual rendering used in diagnostics and as a stable key for ghost terms.
/// Keep the source structure here: returning `#expr` for a common contract
/// form makes the resulting diagnostic useless and hides which clause failed.
pub fn expr_text(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Lit(lit) => lit_text(lit),
        ExprKind::Path { path, .. } => path
            .segments
            .iter()
            .map(|i| i.name.clone())
            .collect::<Vec<_>>()
            .join("::"),
        ExprKind::Field { recv, name } => format!("{}.{}", expr_text(recv), name.name),
        ExprKind::TupleIndex { recv, index } => format!("{}.{}", expr_text(recv), index),
        ExprKind::MethodCall {
            recv,
            name,
            call_args,
            ..
        } => {
            let args = call_args
                .iter()
                .map(expr_text)
                .collect::<Vec<_>>()
                .join(", ");
            if call_args.is_empty() {
                format!("{}.{}()", expr_text(recv), name.name)
            } else {
                format!("{}.{}({args})", expr_text(recv), name.name)
            }
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => match range_end {
            Some(Some(end)) => format!(
                "{}[{}..{}]",
                expr_text(recv),
                expr_text(index),
                expr_text(end)
            ),
            Some(None) => format!("{}[{}..]", expr_text(recv), expr_text(index)),
            None => format!("{}[{}]", expr_text(recv), expr_text(index)),
        },
        ExprKind::Binary { op, lhs, rhs } => {
            format!("({} {} {})", expr_text(lhs), binop_text(op), expr_text(rhs))
        }
        ExprKind::Unary { op, expr } => format!("{}{}", unop_text(op), expr_text(expr)),
        ExprKind::Cast { expr, ty } => format!("({} as {})", expr_text(expr), tyname(ty)),
        ExprKind::Call { callee, args } => format!(
            "{}({})",
            expr_text(callee),
            args.iter().map(expr_text).collect::<Vec<_>>().join(", ")
        ),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => format!(
            "if {} {{ {} }} else {{ {} }}",
            expr_text(cond),
            block_text(then_block),
            else_block
                .as_deref()
                .map(expr_text)
                .unwrap_or_else(|| "()".into())
        ),
        ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => block_text(block),
        ExprKind::Tuple(items) => format!(
            "({})",
            items.iter().map(expr_text).collect::<Vec<_>>().join(", ")
        ),
        ExprKind::Quantified {
            forall,
            params,
            body,
        } => format!(
            "{}({}) => {}",
            if *forall { "forall" } else { "exists" },
            params
                .iter()
                .map(|p| match &p.kind {
                    ParamKind::Named { name, ty, .. } => format!("{}: {}", name.name, tyname(ty)),
                    _ => "?".into(),
                })
                .collect::<Vec<_>>()
                .join(", "),
            expr_text(body)
        ),
        ExprKind::Implies { lhs, rhs, iff } => format!(
            "({} {} {})",
            expr_text(lhs),
            if *iff { "<->" } else { "->" },
            expr_text(rhs)
        ),
        ExprKind::TryElse { expr, .. } => format!("try {} else {{ ... }}", expr_text(expr)),
        ExprKind::Propagate(inner) => format!("{}?", expr_text(inner)),
        ExprKind::Await(inner) => format!("{}.await", expr_text(inner)),
        _ => "#expr".into(),
    }
}

fn block_text(block: &Block) -> String {
    let mut parts = block
        .stmts
        .iter()
        .map(|s| format!("{s:?}"))
        .collect::<Vec<_>>();
    if let Some(tail) = &block.tail {
        parts.push(expr_text(tail));
    }
    parts.join("; ")
}

/// The root of a `Stmt::AssignPlace` is an assignment *unless* the store lands
/// inside the value the root handles rather than in the binding itself: a
/// vector's element write keeps the handle (D-98). The caller supplies that
/// judgement because it is a property of the types, not of the syntax.
type LeavesRoot<'a> = &'a dyn Fn(&lattice_ast::surface::Place) -> bool;

fn assigned_names(block: &Block, leaves_root: LeavesRoot<'_>, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Assign { name, value, .. } => {
                out.insert(name.name.clone());
                assigned_names_in_expr(value, leaves_root, out);
            }
            Stmt::AssignPlace { place, value, .. } => {
                if !leaves_root(place) {
                    out.insert(place.root.name.clone());
                }
                for step in &place.steps {
                    if let lattice_ast::surface::PlaceStep::Index(index) = step {
                        assigned_names_in_expr(index, leaves_root, out);
                    }
                }
                assigned_names_in_expr(value, leaves_root, out);
            }
            Stmt::Let { value, .. }
            | Stmt::Expr(value)
            | Stmt::Value(value)
            | Stmt::Done { value, .. }
            | Stmt::Yield { value, .. }
            | Stmt::Stop { value, .. }
            | Stmt::Assert { cond: value, .. } => assigned_names_in_expr(value, leaves_root, out),
            Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
                for value in values {
                    assigned_names_in_expr(value, leaves_root, out);
                }
            }
            Stmt::Next { assigns, .. } => {
                for assign in assigns {
                    assigned_names_in_expr(&assign.value, leaves_root, out);
                }
            }
            Stmt::Continue { .. } | Stmt::SendTag { .. } => {}
        }
    }
    if let Some(tail) = &block.tail {
        assigned_names_in_expr(tail, leaves_root, out);
    }
}

fn assigned_names_in_expr(e: &Expr, leaves_root: LeavesRoot<'_>, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Array { elems } => {
            for elem in elems {
                assigned_names_in_expr(elem, leaves_root, out);
            }
        }
        ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => {
            assigned_names(block, leaves_root, out)
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            assigned_names_in_expr(cond, leaves_root, out);
            assigned_names(then_block, leaves_root, out);
            if let Some(other) = else_block {
                assigned_names_in_expr(other, leaves_root, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            assigned_names_in_expr(scrutinee, leaves_root, out);
            for arm in arms {
                assigned_names(&arm.body, leaves_root, out);
            }
        }
        ExprKind::For { body, .. }
        | ExprKind::While { body, .. }
        | ExprKind::Fold { body, .. }
        | ExprKind::Step { body, .. } => assigned_names(body, leaves_root, out),
        ExprKind::Tuple(items) => {
            for item in items {
                assigned_names_in_expr(item, leaves_root, out);
            }
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Propagate(expr)
        | ExprKind::Await(expr) => assigned_names_in_expr(expr, leaves_root, out),
        ExprKind::Binary { lhs, rhs, .. } | ExprKind::Implies { lhs, rhs, .. } => {
            assigned_names_in_expr(lhs, leaves_root, out);
            assigned_names_in_expr(rhs, leaves_root, out);
        }
        ExprKind::Call { callee, args } => {
            assigned_names_in_expr(callee, leaves_root, out);
            for arg in args {
                assigned_names_in_expr(arg, leaves_root, out);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            assigned_names_in_expr(recv, leaves_root, out);
            for arg in call_args {
                assigned_names_in_expr(arg, leaves_root, out);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            assigned_names_in_expr(recv, leaves_root, out)
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            assigned_names_in_expr(recv, leaves_root, out);
            assigned_names_in_expr(index, leaves_root, out);
            if let Some(Some(end)) = range_end {
                assigned_names_in_expr(end, leaves_root, out);
            }
        }
        ExprKind::StructLit { fields, base, .. } => {
            for field in fields {
                assigned_names_in_expr(&field.value, leaves_root, out);
            }
            if let Some(base) = base {
                assigned_names_in_expr(base, leaves_root, out);
            }
        }
        ExprKind::TryElse { expr, handler, .. } => {
            assigned_names_in_expr(expr, leaves_root, out);
            assigned_names(handler, leaves_root, out);
        }
        // A closure body, a quantifier body and a `par` lane have their own
        // binders and their own scope: they are not this loop's state.
        ExprKind::Closure { .. }
        | ExprKind::Quantified { .. }
        | ExprKind::Par { .. }
        | ExprKind::MacroCall { .. }
        | ExprKind::Builtin(_)
        | ExprKind::Lit(_)
        | ExprKind::Path { .. } => {}
    }
}

/// Collect the names a block introduces with `let` at its own level, plus the
/// ones inside nested plain blocks (which extend the same scope).
///
/// The scan is deliberately shallow where a nested construct opens its own
/// scope. A `let` that only shadows inside a branch or an inner loop does not
/// redeclare the name for this body, and under-reporting a declaration can only
/// add a carried parameter — over-reporting would drop one and silently lose
/// the outer assignment, which is the defect this machinery exists to fix.
fn declared_names(block: &Block, out: &mut BTreeSet<String>) {
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { pattern, .. } => pattern_binding_names(pattern, out),
            Stmt::Expr(e) => declared_names_in_expr(e, out),
            _ => {}
        }
    }
    if let Some(tail) = &block.tail {
        declared_names_in_expr(tail, out);
    }
}

fn declared_names_in_expr(e: &Expr, out: &mut BTreeSet<String>) {
    if let ExprKind::Block(block) | ExprKind::UnsafeBlock(block) = &e.kind {
        declared_names(block, out);
    }
}

/// Merge the binding state of two arms of a branch.
///
/// Only paths that reach the join contribute ownership state. A moved value
/// on any continuing path is unsafe to use; a live value on any continuing
/// path still owes consumption at exit (D-20/D-27).
fn merge_branch_envs(
    base: &[BTreeMap<String, Bind>],
    paths: &[(bool, Vec<BTreeMap<String, Bind>>)],
) -> Vec<BTreeMap<String, Bind>> {
    let mut out = base.to_vec();
    for (i, scope) in out.iter_mut().enumerate() {
        for (name, bind) in scope.iter_mut() {
            let live_paths: Vec<_> = paths
                .iter()
                .filter(|(open, _)| *open)
                .map(|(_, env)| env.get(i).and_then(|s| s.get(name)))
                .collect();
            if live_paths.is_empty() {
                continue;
            }
            bind.generation = live_paths
                .iter()
                .filter_map(|b| b.map(|b| b.generation))
                .max()
                .unwrap_or(bind.generation);
            bind.moved = live_paths.iter().any(|b| b.is_none_or(|b| b.moved));
            bind.live = live_paths.iter().any(|b| b.is_some_and(|b| b.live));
            if live_paths.len() == 1 {
                if let Some(Some(b)) = live_paths.first() {
                    bind.op = b.op.clone();
                    bind.ty = b.ty.clone();
                    bind.label = b.label;
                    bind.linear = b.linear;
                    bind.owns = b.owns;
                }
            } else {
                // If every continuing path has the same operand, there is no
                // need for a phi (and retaining the base operand would be
                // wrong after both arms assign the same literal).
                let first_op = match live_paths.first() {
                    Some(Some(b)) => Some(b.op.clone()),
                    _ => None,
                };
                let same_op = live_paths.iter().all(|b| match b {
                    Some(b) => Some(b.op.clone()) == first_op,
                    None => first_op.is_none(),
                });
                if same_op {
                    if let Some(op) = first_op {
                        bind.op = op;
                    }
                }
            }
        }
    }
    out
}

fn sub_const(e: LinExpr, k: i128) -> LinExpr {
    e.sub(&LinExpr::constant(k))
}

fn cmp_op_of(op: &BinOp) -> Option<lattice_ast::core::CmpPred> {
    use lattice_ast::core::CmpPred;
    Some(match op {
        BinOp::Eq => CmpPred::Eq,
        BinOp::Ne => CmpPred::Ne,
        BinOp::Lt => CmpPred::Lt,
        BinOp::Le => CmpPred::Le,
        BinOp::Gt => CmpPred::Gt,
        BinOp::Ge => CmpPred::Ge,
        _ => return None,
    })
}

fn arith_kind_of(op: &BinOp) -> Option<ArithKind> {
    Some(match op {
        BinOp::Add => ArithKind::Add,
        BinOp::Sub => ArithKind::Sub,
        BinOp::Mul => ArithKind::Mul,
        _ => return None,
    })
}

fn bit_kind_of(op: &BinOp) -> Option<lattice_ast::core::BitKind> {
    use lattice_ast::core::BitKind;
    Some(match op {
        BinOp::BitAnd => BitKind::And,
        BinOp::BitOr => BitKind::Or,
        BinOp::BitXor => BitKind::Xor,
        BinOp::Shl => BitKind::Shl,
        BinOp::Shr => BitKind::Shr,
        _ => return None,
    })
}

/// Divide exactly when the quotient and the reconstruction both fit in
/// `i128`.  In particular, `MIN / -1` is rejected rather than panicking, and
/// a negative divisor is handled without changing the exactness requirement.
fn exact_div(value: i128, divisor: i128) -> Option<i128> {
    let quotient = value.checked_div(divisor)?;
    if quotient.checked_mul(divisor)? == value {
        Some(quotient)
    } else {
        None
    }
}

/// Exact division of a linear form by a nonzero constant, when every
/// coefficient and the constant term divide exactly.
fn div_const(e: &LinExpr, k: i128) -> Option<LinExpr> {
    if k == 0 {
        return None;
    }
    let mut out = LinExpr::constant(0);
    for (v, c) in &e.coeffs {
        let quotient = exact_div(*c, k)?;
        out = out.checked_add(&LinExpr::var(v.clone()).checked_scale(quotient)?)?;
    }
    let constant = exact_div(e.constant, k)?;
    out.checked_add(&LinExpr::constant(constant))
}

// ---------------------------------------------------------------------------
// Function lowering
// ---------------------------------------------------------------------------

/// What a `fold` promises, for the obligations its body must discharge.
///
/// The verifier here works on the *names* the program wrote: the invariant and
/// the measure are linear forms over slots and parameters, and the obligations
/// are emitted with the path hypotheses in force (`if i < n` refines `i` on the
/// `next` path). That keeps counterexamples readable (`i=1, n=0` instead of
/// `#v7=1`), which is the point of the CEGSS line.
impl FoldSpec {
    /// Variables the declared measure mentions, for the ambiguity check.
    fn meas_vars(&self) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        if let Some((m, _)) = &self.meas {
            if let Some(lin) = lin_of(m) {
                for v in lin.vars() {
                    out.insert(v.clone());
                }
            }
        }
        out
    }
}

type ContractJoinContext = (
    Vec<LinExpr>,
    BTreeMap<String, VarRange>,
    BTreeMap<String, Expr>,
    Vec<Expr>,
);

#[derive(Clone)]
struct ScopeSnapshot {
    hyps: Vec<LinExpr>,
    ranges: BTreeMap<String, VarRange>,
    env: Vec<BTreeMap<String, Bind>>,
    preserve_hyps: bool,
    quantified_requires: Vec<Expr>,
    loop_invariants: Vec<Expr>,
    quantifier_candidates: Vec<Expr>,
    comparison_sources: BTreeMap<ValueId, (Expr, Expr)>,
    shadow_names: BTreeMap<(String, u32), String>,
    shadow_contract_defs: BTreeMap<(String, u32), BTreeMap<String, Expr>>,
    contract_defs: BTreeMap<String, Expr>,
}

#[derive(Clone)]
struct StateUpdate {
    name: String,
    value: Expr,
    region: RegionId,
}

/// A `done` path of a fold.  The path's facts cannot be left in the general
/// hypothesis stack when the body scope closes, but they are valid at the
/// fold exit and can be transferred to the bindings of its result.
#[derive(Clone)]
struct FoldDone {
    value: Expr,
    hyps: Vec<LinExpr>,
    ranges: BTreeMap<String, VarRange>,
    loop_invariants: Vec<Expr>,
    local_names: BTreeSet<String>,
}

struct FoldSpec {
    /// `fold`, `for` or `while` — used in the obligation statements.
    kind: &'static str,
    slots: Vec<String>,
    inv: Option<Expr>,
    meas: Option<(Expr, Decay)>,
    /// `let` definitions in scope, oldest first: `(name, value, env depth)`.
    ///
    /// A `let` inside a fold body is how programs write `let mid = …` before
    /// assigning the state; the obligations need to see through it, otherwise
    /// `mid` is an unconstrained unknown and `mid < hi` is unprovable.
    lets: Vec<(String, Expr, usize)>,
    /// The state update of the current iteration: slot → its value after the
    /// assignment. Unlike `lets` this is *not* scoped — an assignment inside the
    /// body block has to survive the block's scope closing, which is where the
    /// back edge reads it.
    step: BTreeMap<String, Expr>,
    /// Source-ordered state assignments in an explicit `fold`.  Unlike
    /// `step`, these records retain their CFG region: a `next` in one arm must
    /// not inherit an assignment from a sibling arm.
    updates: Vec<StateUpdate>,
    /// Scope depth of the loop body, so an assignment inside a nested scope can
    /// be recognised as conditional.
    body_depth: usize,
    /// Region the loop body starts in. An assignment in a *different* region is
    /// behind an `if`/`match`, so its post-value is a join; an assignment that is
    /// merely inside a nested block is not, and belongs to the step as a whole.
    body_region: RegionId,
    /// State slots assigned on a path that is not the body's top level.
    ambiguous: BTreeSet<String>,
    /// Type of the `done` expression — the loop's own result type. It is *not*
    /// the first slot's type: `fold (acc = 1, i = 0) … { done acc; }` returns a
    /// `u64`, and typing the exit as `()` made the exit parameter disagree with
    /// the value passed into it.
    done_ty: Option<Type>,
    /// This fold is the function's result-producing tail.  Its `done` paths
    /// are therefore function exits, not merely loop exits.
    function_result: bool,
    /// Outer bindings the body assigns: loop state that the program did not
    /// name in the head, carried as region parameters (D-64 for `for`/`while`,
    /// D-116 for the explicit `fold`, which used to drop the assignment).
    carried: Vec<(String, Type)>,
}

// `module` and `ctx` carry the lowering context that later stages (`stream`
// state, `chor` locality, LIR emission) consume. A field nothing reads is not
// kept "for later": it is either wired where it is needed or removed, because a
// recorded-but-unread context is a claim the tree cannot check (D-52 owns the
// async state slots when that stage arrives).
/// The slice of the accumulated context one obligation gets.
#[derive(Default)]
struct Attachment {
    /// Facts the obligation may use, in context order.
    facts: Vec<LinExpr>,
    /// Derived facts with their derivations, in dependency order, as a *shared*
    /// prefix of the lowering's own table: `summaries_len` entries of `summaries`
    /// are visible to this obligation. Handing over a pointer keeps the price of
    /// stating a goal independent of how much the function has derived so far
    /// (D-72).
    summaries: Option<SummaryPool>,
    summaries_len: usize,
    /// The entries of `summaries` whose facts this obligation may use.
    summary_roots: Vec<usize>,
    /// Range facts, restricted to the variables this obligation mentions.
    ranges: Vec<(String, VarRange)>,
    /// Every variable the obligation mentions, including summary roots.
    variables: BTreeSet<String>,
}

/// A telescoped definition: `x = scale*root + offset`, where `root` is the first
/// variable of the chain that is not itself a translation.
///
/// The two facts `x - scale*root - offset <= 0` and its negation follow from the
/// definition facts along the chain. Composing them once, at the definition, is
/// what keeps an obligation from carrying the chain: the summary is one fact (with
/// its own derivation) where the raw context had one fact per step.
///
/// An entry exists only when both of its facts are representable, and it names the
/// definition it replaces, so an obligation can drop that definition by value. The
/// same equality reaches `hyps` through paths that do not go through
/// `add_ghost_eq`, and a copy left behind re-opens the chain.
#[derive(Clone)]
struct SpineEntry {
    root: String,
    /// Non-negative: negative multiples cannot be composed with non-negative
    /// Farkas weights, so those definitions get no summary.
    scale: i128,
    offset: i128,
    /// The definition itself, `x - b <= 0` and `b - x <= 0`. The same equality
    /// reaches `hyps` through paths that do not go through `add_ghost_eq`, so it is
    /// recognised by value — and only for a variable whose summary this obligation
    /// actually attached, so nothing is dropped without being replaced.
    definition: (LinExpr, LinExpr),
    /// The multiplier of this step: `x = step*source + constant`.
    step: i128,
    /// This entry's `(forward, backward)` summaries in `Lowerer::summary_table`.
    summaries: (usize, usize),
}

impl SpineEntry {
    /// `x - scale*root - offset <= 0`
    fn forward_fact(&self, var: &str) -> Option<LinExpr> {
        let root = LinExpr::var(self.root.clone()).checked_scale(self.scale)?;
        let expr = LinExpr::var(var).checked_sub(&root)?;
        expr.checked_sub(&LinExpr::constant(self.offset))
    }

    /// `scale*root + offset - x <= 0`
    fn backward_fact(&self, var: &str) -> Option<LinExpr> {
        self.forward_fact(var)?.checked_neg()
    }

    /// Whether `hypothesis` is this definition, in either direction.
    fn holds_definition(&self, hypothesis: &LinExpr) -> bool {
        hypothesis == &self.definition.0 || hypothesis == &self.definition.1
    }
}

/// The term a clause defines the result by: the right-hand side of
/// `ensures ret == e`.
///
/// `ret` is the name the checker binds to the result (`lower_function`), so it is
/// the only name whose equality is a definition. A component of a multi-value
/// result (`ret.0`) is deliberately not matched: the clause would define one
/// component while the body would have to be a whole tuple, and which tuple is
/// not something the contract says.
fn defined_result(clause: &Expr) -> Option<Expr> {
    let ExprKind::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = &clause.kind
    else {
        return None;
    };
    let ExprKind::Path { path, args } = &lhs.kind else {
        return None;
    };
    if !args.is_empty() || path.segments.len() != 1 {
        return None;
    }
    let name = &path.segments[0].name;
    (name == "ret").then(|| (**rhs).clone())
}

/// Why `term` cannot stand as a body, if it cannot.
///
/// A contract may speak about things a body cannot compute: quantifiers, the
/// pre-state `old(..)`, the result itself. Such a clause is a statement about a
/// program, not a program — the difference between "the result is an index `i`
/// with `a[i] == k`" and "the result is `a.len() - 1`".
fn specification_only(term: &Expr) -> Option<&'static str> {
    match &term.kind {
        ExprKind::Quantified { .. } => Some("a quantifier is not a value the body can compute"),
        ExprKind::Implies { .. } => Some("an implication is a relation between facts, not a value"),
        ExprKind::Call { callee, args } => {
            if let ExprKind::Path { path, .. } = &callee.kind {
                if path.segments.len() == 1 && path.segments[0].name == "old" {
                    return Some("`old(..)` names the pre-state, which a body cannot return");
                }
            }
            if let ExprKind::Path { path, .. } = &callee.kind {
                if let [segment] = path.segments.as_slice() {
                    if segment.name == "ret" {
                        return Some("the result cannot be defined in terms of itself");
                    }
                }
            }
            args.iter().find_map(specification_only)
        }
        ExprKind::Path { path, .. } => {
            if let [segment] = path.segments.as_slice() {
                if matches!(segment.name.as_str(), "old" | "ret") {
                    return Some("the clause names the pre-state or the result itself");
                }
            }
            None
        }
        _ => None,
    }
}

/// The const parameter this term names, if it names one.
///
/// A const parameter is a type-level quantity: a contract may state `ret == n`,
/// but a *body* has no binding for `n` — the value exists only in the
/// instantiated type. Naming it is the same kind of mistake as naming the
/// pre-state, so it is reported as one instead of surfacing as `unknown name`.
///
/// The walk covers the shapes a defining term realistically takes. It is a
/// diagnostic aid, not a check: anything missed falls back to the ordinary
/// unknown-name rule when the synthesised body is lowered, and nothing is
/// accepted because of it.
fn const_parameter(term: &Expr, consts: &BTreeSet<String>) -> Option<String> {
    let path_name = |path: &Path, args: &[TypeArg]| -> Option<String> {
        if !args.is_empty() || path.segments.len() != 1 {
            return None;
        }
        let name = &path.segments[0].name;
        consts.contains(name).then(|| name.clone())
    };
    match &term.kind {
        ExprKind::Path { path, args } => path_name(path, args),
        ExprKind::Block(block) | ExprKind::UnsafeBlock(block) => block
            .tail
            .as_deref()
            .and_then(|tail| const_parameter(tail, consts)),
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => const_parameter(expr, consts),
        ExprKind::Binary { lhs, rhs, .. } => {
            const_parameter(lhs, consts).or_else(|| const_parameter(rhs, consts))
        }
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => const_parameter(cond, consts)
            .or_else(|| {
                then_block
                    .tail
                    .as_deref()
                    .and_then(|tail| const_parameter(tail, consts))
            })
            .or_else(|| {
                else_block
                    .as_deref()
                    .and_then(|other| const_parameter(other, consts))
            }),
        ExprKind::Tuple(items) => items.iter().find_map(|e| const_parameter(e, consts)),
        ExprKind::Call { callee, args } => const_parameter(callee, consts)
            .or_else(|| args.iter().find_map(|a| const_parameter(a, consts))),
        ExprKind::MethodCall {
            recv, call_args, ..
        } => const_parameter(recv, consts)
            .or_else(|| call_args.iter().find_map(|a| const_parameter(a, consts))),
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            const_parameter(recv, consts)
        }
        ExprKind::Index { recv, index, .. } => {
            const_parameter(recv, consts).or_else(|| const_parameter(index, consts))
        }
        _ => None,
    }
}

/// `expr` is a bare variable: `x`.
fn is_plain_variable(expr: &LinExpr) -> bool {
    expr.coeffs.len() == 1 && expr.constant == 0 && expr.coeffs.values().next() == Some(&1)
}

/// `b` in `a = b` mentions exactly one variable, and it is not `a` itself: with
/// `ab = a - b` in hand, that means `ab` has two variables, one of them `a`.
fn b_is_single_variable(ab: &LinExpr, var: &str) -> bool {
    ab.coeffs.len() == 2 && ab.coeffs.contains_key(var)
}

/// Split `ab = var - (coefficient*`source` + constant)` into its parts.
fn affine_step(ab: &LinExpr, var: &str) -> Option<(String, i128, i128)> {
    let (source, coefficient) = ab.coeffs.iter().find(|(name, _)| name.as_str() != var)?;
    Some((
        source.clone(),
        coefficient.checked_neg()?,
        ab.constant.checked_neg()?,
    ))
}

/// The hypotheses of the current point of the program, with the two indexes the
/// lowering needs to answer questions about them in constant time.
///
/// Both questions used to be full scans: "which hypotheses mention `x`?" (built
/// from scratch for every obligation) and "is `h` itself a hypothesis?" (asked
/// inside a scan over all hypotheses, which made recovering a definition
/// `x = e` quadratic in the size of the prefix). The list is the single source of
/// truth; the indexes are derived from it by the same three mutators, so they
/// cannot drift: `push`/`extend` add, and `assign`/`truncate`/`retain` rebuild.
#[derive(Default)]
struct Hypotheses {
    list: Vec<LinExpr>,
    /// Positions of the hypotheses that mention a variable, by variable name.
    by_name: HashMap<String, Vec<usize>>,
    /// Positions of the hypotheses with no variables. A constant contradiction
    /// closes any goal, so the attachment needs them for every obligation.
    constants: Vec<usize>,
    /// Positions of the hypotheses by a fingerprint of their exact content, so
    /// "is the opposite direction also present?" is a lookup over a handful of
    /// candidates. The fingerprint only narrows the search: every candidate is
    /// still compared structurally, so a collision costs time, never an answer.
    by_fingerprint: HashMap<u64, Vec<usize>>,
    /// Each hypothesis's fingerprint of its negation, when that negation is
    /// representable. This is what makes "the opposite direction is also a
    /// hypothesis" one lookup per candidate instead of one built expression.
    negated_fingerprints: Vec<Option<u64>>,
}

/// A deterministic fingerprint of a linear expression. `LinExpr::hash` follows the
/// map's order, so equal expressions fingerprint equally.
fn fingerprint(hypothesis: &LinExpr) -> u64 {
    use std::hash::{Hash, Hasher};
    let mut hasher = std::collections::hash_map::DefaultHasher::new();
    hypothesis.hash(&mut hasher);
    hasher.finish()
}

/// Whether `b` is exactly `-a`, decided structurally: no negation is materialised,
/// and an overflowing negation is "no such hypothesis".
fn is_negation(a: &LinExpr, b: &LinExpr) -> bool {
    if a.coeffs.len() != b.coeffs.len() {
        return false;
    }
    if a.constant.checked_neg() != Some(b.constant) {
        return false;
    }
    a.coeffs.iter().all(|(name, coefficient)| {
        coefficient
            .checked_neg()
            .and_then(|negated| b.coeffs.get(name).copied().map(|other| other == negated))
            == Some(true)
    })
}

impl Hypotheses {
    fn index_one(&mut self, position: usize, hypothesis: &LinExpr) {
        for name in hypothesis.coeffs.keys() {
            self.by_name.entry(name.clone()).or_default().push(position);
        }
        if hypothesis.coeffs.is_empty() {
            self.constants.push(position);
        }
        self.by_fingerprint
            .entry(fingerprint(hypothesis))
            .or_default()
            .push(position);
        let negated = hypothesis
            .coeffs
            .iter()
            .map(|(name, coefficient)| coefficient.checked_neg().map(|other| (name.clone(), other)))
            .collect::<Option<Vec<(String, i128)>>>()
            .zip(hypothesis.constant.checked_neg())
            .map(|(coeffs, constant)| {
                fingerprint(&LinExpr {
                    coeffs: coeffs.into_iter().collect(),
                    constant,
                })
            });
        self.negated_fingerprints.push(negated);
    }

    fn push(&mut self, hypothesis: LinExpr) {
        let position = self.list.len();
        self.index_one(position, &hypothesis);
        self.list.push(hypothesis);
    }

    fn extend(&mut self, hypotheses: impl IntoIterator<Item = LinExpr>) {
        for hypothesis in hypotheses {
            self.push(hypothesis);
        }
    }

    fn assign(&mut self, list: Vec<LinExpr>) {
        self.list = list;
        self.by_name.clear();
        self.constants.clear();
        self.by_fingerprint.clear();
        self.negated_fingerprints.clear();
        for position in 0..self.list.len() {
            let hypothesis = self.list[position].clone();
            self.index_one(position, &hypothesis);
        }
    }

    fn truncate(&mut self, len: usize) {
        if len < self.list.len() {
            let kept = self.list[..len].to_vec();
            self.assign(kept);
        }
    }

    fn retain(&mut self, keep: impl FnMut(&LinExpr) -> bool) {
        let kept: Vec<LinExpr> = self.list.drain(..).filter(keep).collect();
        self.assign(kept);
    }

    fn positions(&self, name: &str) -> &[usize] {
        self.by_name.get(name).map(Vec::as_slice).unwrap_or(&[])
    }

    fn constants(&self) -> &[usize] {
        &self.constants
    }

    /// Whether the hypothesis at `position` also has its opposite in the list —
    /// the condition that makes it an equality rather than a one-sided bound.
    fn contains_negation_at(&self, position: usize) -> bool {
        let Some(negated) = self.negated_fingerprints[position] else {
            return false;
        };
        let Some(candidates) = self.by_fingerprint.get(&negated) else {
            return false;
        };
        candidates
            .iter()
            .any(|candidate| is_negation(&self.list[position], &self.list[*candidate]))
    }
}

impl std::iter::FromIterator<LinExpr> for Hypotheses {
    fn from_iter<I: IntoIterator<Item = LinExpr>>(iter: I) -> Self {
        let mut hypotheses = Hypotheses::default();
        hypotheses.extend(iter);
        hypotheses
    }
}

impl std::ops::Deref for Hypotheses {
    type Target = Vec<LinExpr>;
    fn deref(&self) -> &Self::Target {
        &self.list
    }
}

/// A function's derived facts, shared between the goals that cite them.
///
/// A goal holds the table itself and the length of the prefix it may cite, so
/// stating a goal costs a reference count and never a copy of the chain the
/// function has derived so far (D-72).
type SummaryPool = std::rc::Rc<lattice_core::term::SummaryPool>;

pub struct Lowerer<'a> {
    table: &'a TypeTable,
    module: Vec<String>,
    fn_name: String,
    /// The self type of the enclosing `impl`, for `self`, `&self` and `Self`
    /// in parameter types (D-46). `None` outside an impl.
    self_ty: Option<Type>,
    /// Declared result of the function whose body block is about to be lowered;
    /// taken by that block so nested blocks do not see it (D-47).
    fn_body_ret: Option<Type>,
    /// The function body's tail is a fold/for/while whose `done` values are
    /// function results.  Those exits must be checked individually; the fold
    /// expression itself is not a linear contract expression.
    function_tail_fold: bool,
    fn_ensures_checked_at_fold_exit: bool,
    expected: Option<Type>,
    /// The pattern of the `let` whose value is being lowered. A `par` uses this
    /// only to avoid declaring the same lane name twice when the surrounding
    /// tuple pattern is about to bind it; nested expressions clear it.
    destination_pattern: Option<lattice_ast::surface::Pattern>,
    generic_names: BTreeSet<String>,
    generic_bounds: BTreeMap<String, Vec<String>>,
    leaked: BTreeSet<(String, u32, u32)>,
    regions: Vec<CoreRegion>,
    /// Where each value was produced: `(region position, instruction index)`.
    /// Filled by the emitter, so typing a value or asking what produced it is one
    /// lookup instead of a scan over the whole function (D-72). Regions are only
    /// ever appended, so a position stays valid while lowering runs.
    value_site: HashMap<ValueId, (usize, usize)>,
    /// Structured parent region for each CFG region.  This is lowering
    /// metadata, not an additional runtime edge; it lets fold proof updates
    /// distinguish a dominating assignment from a sibling-branch assignment.
    region_parents: BTreeMap<RegionId, RegionId>,
    /// Incoming hypotheses/ranges at region entry.  These are deliberately
    /// separate from `hyps`, which assignments invalidate on the current path.
    region_contexts: BTreeMap<RegionId, (Vec<LinExpr>, BTreeMap<String, VarRange>)>,
    cur: usize,
    next_region: u32,
    next_value: u32,
    params: Vec<CoreParam>,
    rets: Vec<Type>,
    env: Vec<BTreeMap<String, Bind>>,
    /// Linear hypotheses in force (loop guards, branch refinements, ranges).
    hyps: Hypotheses,
    /// The summaries recorded so far in this function, in dependency order. An
    /// obligation carries a prefix of it and shares the table itself, so the n-th
    /// obligation neither copies the table nor walks it (D-72).
    summary_table: SummaryPool,
    /// Telescoped definitions in force. Cleared whenever `hyps` is restored or
    /// captured, because a summary may only restate facts the current path has.
    spine: HashMap<String, SpineEntry>,
    /// Entry state for each lexical scope. Nested scopes restore their outer
    /// ghost context; the function-body scope is retained for its tail
    /// postcondition.
    scope_snapshots: Vec<ScopeSnapshot>,
    ranges: BTreeMap<String, VarRange>,
    ctx: Vec<Ctx>,
    loop_head: Option<RegionId>,
    loop_exit: Option<RegionId>,
    loop_state_args: Vec<ValueId>,
    /// Enclosing `step` forms whose bodies are being lowered (innermost
    /// last): the neighbour-read rewriting and the destination-write
    /// contract consult this stack (`docs/SIMULATION.md` §4.3).
    step_ctxs: Vec<StepCtx>,
    policy_notes: Vec<(String, String)>,
    par_discards: Vec<(Span, String)>,
    /// Closure bodies lowered as their own Core functions (D-93): a closure is
    /// a `FnPtr` value, so its body cannot stay inline in the enclosing
    /// function. Taken by `lower_one` next to the enclosing function.
    closure_fns: Vec<CoreFn>,
    /// Per-enclosing-function closure numbering: `{fn}$closure{n}` is unique
    /// because the counter belongs to the enclosing function and nested
    /// closures extend the enclosing closure's name.
    closure_seq: u32,
    /// Closure value id → (`target` function name, capture count), so a call
    /// through a just-created value can still record the visible parameter
    /// types an unannotated closure parameter was lowered with `"?"` (D-93).
    closure_targets: BTreeMap<ValueId, (String, usize, Vec<String>)>,
    reqs: Vec<ObligationRequest>,
    /// Operational instructions whose proof was not representable by the
    /// linear solver. They are emitted with an explicit runtime trap.
    traps: BTreeSet<(RegionId, usize)>,
    diags: Vec<Diagnostic>,
    captures: Vec<(String, CaptureCert)>,
    contract_skips: Vec<(String, String)>,
    obligations: u32,
    ret_ty: Vec<Type>,
    /// Postconditions and named result components of the function currently
    /// being lowered.  They are kept here so every `return` can instantiate
    /// the result names with the expressions actually returned on that path.
    fn_ensures: Vec<Expr>,
    fn_return_names: Vec<Option<String>>,
    /// Enclosing `fold` bodies, innermost last.
    fold_specs: Vec<FoldSpec>,
    /// Done paths collected while lowering a fold body, keyed by its exit.
    fold_done_paths: BTreeMap<RegionId, Vec<FoldDone>>,
    /// Done-path records attached to the SSA value of a completed fold.
    fold_results: BTreeMap<ValueId, Vec<FoldDone>>,
    /// Types of the values the lowering created, keyed by value id. The SSA
    /// threading pass needs them to type the parameters it captures: a captured
    /// value typed `()` is a ghost and is erased, which would silently drop the
    /// operand of the instruction that uses it.
    value_ty: BTreeMap<ValueId, Type>,
    /// Generic arguments inferred for each direct call.  Contract clauses use
    /// these substitutions as well as the ordinary parameter/result mapping.
    call_generic_args: BTreeMap<ValueId, BTreeMap<String, TypeArg>>,
    /// Source operands of primitive three-way comparisons, keyed by the SSA
    /// value of their `Ordering` result.  The facts are installed only in the
    /// corresponding match arm.
    comparison_sources: BTreeMap<ValueId, (Expr, Expr)>,
    /// Names that may not be assigned: a `for` loop's index (§3.3).
    fixed: Vec<String>,
    /// Old ghost names retired by the current pattern-binding operation.  A
    /// shadowing initializer refers to the old binding, while the new binding
    /// uses the source name; keeping both names distinct is essential for
    /// facts such as `let x = x + 1`.
    rebound_ghost: BTreeMap<String, String>,
    next_shadow: u32,
    next_binding_generation: u64,
    /// Parameter names in `requires`/`ensures` always denote entry values,
    /// even when a body binding shadows them.
    entry_names: BTreeSet<String>,
    entry_ghost: BTreeMap<String, String>,
    /// Pure source-level definitions used only while translating contracts.
    /// They are invalidated on assignment, versioned on shadowing, and
    /// intersected at control-flow joins; they are never assumptions about an
    /// arbitrary call result.
    contract_defs: BTreeMap<String, Expr>,
    /// Alternative linear hypothesis sets for `requires` clauses.  A
    /// disequality is a disjunction, so one inequality cannot represent it.
    require_cases: Vec<Vec<LinExpr>>,
    /// Universal `requires` clauses are retained as assumptions, rather than
    /// being mistaken for a single arbitrary linear hypothesis.  They are
    /// instantiated only at expressions relevant to an individual obligation;
    /// every instantiation is a consequence of the original universal claim.
    quantified_requires: Vec<Expr>,
    /// Invariants of enclosing loops whose entry and preservation obligations
    /// have been lowered.  They are kept separate from entry requirements so
    /// shadowing can continue to version the latter without losing the loop's
    /// induction context.
    loop_invariants: Vec<Expr>,
    /// Source expressions available for those instantiations.  Keeping the
    /// expressions (rather than only their printed names) is important for
    /// indices such as `mid + 1`, whose ghost read symbol is not itself a
    /// linear expression.
    quantifier_candidates: Vec<Expr>,
    /// The texts of `quantifier_candidates`, so remembering one is a set insert
    /// rather than a scan that re-renders every candidate already stored (D-72).
    quantifier_candidate_texts: std::collections::HashSet<String>,
    quantified_error_reported: bool,
    next_quantifier: u32,
    /// Memoize proof states within one return-path instantiation.  `None`
    /// marks an active state, so a malformed normalization cycle fails closed
    /// instead of recursing forever.
    proof_memo: BTreeMap<String, Option<bool>>,
    /// Number of active proof-tree calls.  Only the outermost call starts a
    /// new context generation; recursive calls share the same hypotheses,
    /// ranges, require-cases and contract definitions.
    proof_depth: u32,
    proof_context: u64,
    /// The retired ghost name associated with each shadowing binding site.
    shadow_names: BTreeMap<(String, u32), String>,
    /// Contract definitions immediately before each lexical shadowing site.
    shadow_contract_defs: BTreeMap<(String, u32), BTreeMap<String, Expr>>,
}

impl<'a> Lowerer<'a> {
    pub fn new(table: &'a TypeTable, module: Vec<String>, fn_name: String) -> Lowerer<'a> {
        Lowerer {
            table,
            module,
            fn_name,
            self_ty: None,
            fn_body_ret: None,
            function_tail_fold: false,
            fn_ensures_checked_at_fold_exit: false,
            expected: None,
            destination_pattern: None,
            generic_names: BTreeSet::new(),
            generic_bounds: BTreeMap::new(),
            leaked: BTreeSet::new(),
            regions: Vec::new(),
            value_site: HashMap::new(),
            region_parents: BTreeMap::new(),
            region_contexts: BTreeMap::new(),
            cur: 0,
            next_region: 1,
            next_value: 0,
            params: Vec::new(),
            rets: Vec::new(),
            env: vec![BTreeMap::new()],
            hyps: Hypotheses::default(),
            summary_table: std::rc::Rc::new(lattice_core::term::SummaryPool::new()),
            spine: HashMap::new(),
            scope_snapshots: Vec::new(),
            ranges: BTreeMap::new(),
            ctx: vec![Ctx::Fn],
            loop_head: None,
            loop_exit: None,
            loop_state_args: Vec::new(),
            step_ctxs: Vec::new(),
            policy_notes: Vec::new(),
            par_discards: Vec::new(),
            closure_fns: Vec::new(),
            closure_seq: 0,
            closure_targets: BTreeMap::new(),
            reqs: Vec::new(),
            traps: BTreeSet::new(),
            diags: Vec::new(),
            captures: Vec::new(),
            contract_skips: Vec::new(),
            obligations: 0,
            ret_ty: Vec::new(),
            fn_ensures: Vec::new(),
            fn_return_names: Vec::new(),
            fold_specs: Vec::new(),
            fold_done_paths: BTreeMap::new(),
            fold_results: BTreeMap::new(),
            value_ty: BTreeMap::new(),
            call_generic_args: BTreeMap::new(),
            comparison_sources: BTreeMap::new(),
            fixed: Vec::new(),
            rebound_ghost: BTreeMap::new(),
            next_shadow: 0,
            next_binding_generation: 0,
            entry_names: BTreeSet::new(),
            entry_ghost: BTreeMap::new(),
            contract_defs: BTreeMap::new(),
            require_cases: vec![Vec::new()],
            quantified_requires: Vec::new(),
            loop_invariants: Vec::new(),
            quantifier_candidates: Vec::new(),
            quantifier_candidate_texts: std::collections::HashSet::new(),
            quantified_error_reported: false,
            next_quantifier: 0,
            proof_memo: BTreeMap::new(),
            proof_depth: 0,
            proof_context: 0,
            shadow_names: BTreeMap::new(),
            shadow_contract_defs: BTreeMap::new(),
        }
    }

    /// Obligations accumulated by the last `lower_fn` call.
    pub fn take_requests(&mut self) -> Vec<ObligationRequest> {
        std::mem::take(&mut self.reqs)
    }

    /// Capture certificates produced for the closure bodies lowered so far.
    pub fn take_captures(&mut self) -> Vec<(String, CaptureCert)> {
        std::mem::take(&mut self.captures)
    }

    /// Contract clauses whose translation left the linear fragment.
    pub fn take_contract_skips(&mut self) -> Vec<(String, String)> {
        std::mem::take(&mut self.contract_skips)
    }

    /// Statement-position `par` discards collected for the policy gate.
    pub fn take_par_discards(&mut self) -> Vec<(Span, String)> {
        std::mem::take(&mut self.par_discards)
    }

    /// Diagnostics accumulated by lowering.
    pub fn take_diags(&mut self) -> Vec<Diagnostic> {
        std::mem::take(&mut self.diags)
    }

    /// Closure functions lowered while lowering this function (D-93),
    /// including closures nested inside them.
    pub fn take_closures(&mut self) -> Vec<CoreFn> {
        std::mem::take(&mut self.closure_fns)
    }

    fn fresh_value(&mut self) -> ValueId {
        let v = self.next_value;
        self.next_value += 1;
        v
    }

    fn new_region(&mut self, label: &str) -> RegionId {
        let id = self.next_region;
        self.next_region += 1;
        if let Some(parent) = self.regions.get(self.cur).map(|region| region.id) {
            self.region_parents.insert(id, parent);
        }
        self.region_contexts
            .insert(id, (self.hyps.clone(), self.ranges.clone()));
        self.regions.push(CoreRegion {
            id,
            label: label.to_string(),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::Unreachable,
        });
        id
    }

    fn index_of(&self, id: RegionId) -> usize {
        self.regions.iter().position(|r| r.id == id).unwrap_or(0)
    }

    fn capture_region_context(&mut self, region: RegionId) {
        self.region_contexts
            .insert(region, (self.hyps.clone(), self.ranges.clone()));
    }

    fn incoming_region_context(
        &self,
        region: RegionId,
    ) -> Option<(Vec<LinExpr>, BTreeMap<String, VarRange>)> {
        let mut current = Some(region);
        let mut seen = BTreeSet::new();
        while let Some(id) = current {
            if !seen.insert(id) {
                return None;
            }
            if let Some(context) = self.region_contexts.get(&id) {
                return Some(context.clone());
            }
            current = self.region_parents.get(&id).copied();
        }
        None
    }

    /// Whether the already lowered CFG has a path from `start` to `target`.
    /// Loop head and exit are barriers: an edge from one iteration must not
    /// make an assignment in a sibling arm appear to dominate another one.
    fn region_reaches(&self, start: RegionId, target: RegionId, barriers: &[RegionId]) -> bool {
        if start == target {
            return true;
        }
        let mut pending = vec![start];
        let mut seen = BTreeSet::new();
        while let Some(region) = pending.pop() {
            if region == target {
                return true;
            }
            if barriers.contains(&region) || !seen.insert(region) {
                continue;
            }
            if let Some(core) = self.regions.iter().find(|candidate| candidate.id == region) {
                pending.extend(core.term.successors());
            }
        }
        false
    }

    /// Enumerate simple CFG paths to a fold back-edge.  The bound is a
    /// fail-closed proof-search limit, not a licence to drop an unanalysed path.
    fn collect_cfg_paths(
        &self,
        current: RegionId,
        target: RegionId,
        barriers: &[RegionId],
        path: &mut Vec<RegionId>,
        seen: &mut BTreeSet<RegionId>,
        out: &mut Vec<Vec<RegionId>>,
    ) -> bool {
        if out.len() >= 64 || path.len() > 128 {
            return false;
        }
        if current == target {
            out.push(path.clone());
            return true;
        }
        if barriers.contains(&current) || !seen.insert(current) {
            return true;
        }
        let successors = self
            .regions
            .iter()
            .find(|region| region.id == current)
            .map(|region| region.term.successors())
            .unwrap_or_default();
        for next in successors {
            if barriers.contains(&next) && next != target {
                continue;
            }
            path.push(next);
            let ok = self.collect_cfg_paths(next, target, barriers, path, seen, out);
            path.pop();
            if !ok {
                return false;
            }
        }
        seen.remove(&current);
        true
    }

    fn emit_to(
        &mut self,
        region: RegionId,
        op: Op,
        operands: Vec<ValueId>,
        lits: Vec<LitVal>,
    ) -> ValueId {
        let v = self.fresh_value();
        let idx = self.index_of(region);
        let slot = self.regions[idx].instrs.len();
        self.regions[idx].instrs.push(CoreInstr {
            result: Some(v),
            op,
            operands,
            lits,
            cert: None,
            trap: self.traps.contains(&(region, idx)),
            result_ty: None,
            signature: None,
        });
        // Where the value was produced, so typing it later does not scan the
        // whole function (D-72: `materialise` runs for every operand).
        self.value_site.insert(v, (idx, slot));
        v
    }

    fn emit(&mut self, op: Op, operands: Vec<ValueId>, lits: Vec<LitVal>) -> ValueId {
        let cur = self.regions[self.cur].id;
        self.emit_to(cur, op, operands, lits)
    }

    fn emit_void(&mut self, op: Op, operands: Vec<ValueId>, lits: Vec<LitVal>) {
        let cur = self.regions[self.cur].id;
        let idx = self.index_of(cur);
        self.regions[idx].instrs.push(CoreInstr {
            result: None,
            op,
            operands,
            lits,
            cert: None,
            trap: self.traps.contains(&(cur, idx)),
            result_ty: None,
            signature: None,
        });
    }

    /// Emit a result with its declared Core type. Keeping this on the instruction
    /// is what makes erasure a mechanical operation rather than a type guesser.
    fn emit_typed(
        &mut self,
        op: Op,
        operands: Vec<ValueId>,
        lits: Vec<LitVal>,
        ty: Type,
    ) -> ValueId {
        let region = self.regions[self.cur].id;
        self.emit_typed_to(region, op, operands, lits, ty)
    }

    fn emit_typed_to(
        &mut self,
        region: RegionId,
        op: Op,
        operands: Vec<ValueId>,
        lits: Vec<LitVal>,
        ty: Type,
    ) -> ValueId {
        let v = self.emit_to(region, op, operands, lits);
        // A value's fixed-width type is a range fact *after* the operation
        // that produced it.  In particular, do not use this fact to discharge
        // the overflow obligation of that same operation: the obligation is
        // emitted before the result exists.
        self.push_value_range_facts(format!("#v{v}"), &ty);
        self.value_ty.insert(v, ty.clone());
        let idx = self.index_of(region);
        if let Some(ins) = self.regions[idx].instrs.last_mut() {
            ins.result_ty = Some(ty);
        }
        v
    }

    /// Attach the resolved call signature to an already emitted call. The call
    /// sites already have the instantiated formal types; this avoids reconstructing
    /// them from a symbol name in `lattice-lir`.
    fn annotate_call(
        &mut self,
        value: ValueId,
        params: Vec<Type>,
        rets: Vec<Type>,
        generic_args: BTreeMap<String, TypeArg>,
    ) {
        let rets = normalize_return_types(rets);
        let result_ty = signature_result_type(&CoreSignature {
            params: params.clone(),
            rets: rets.clone(),
            generic_args: generic_args.clone(),
        })
        .unwrap_or_else(|| Type::unit(Span::dummy()));
        self.value_ty.insert(value, result_ty.clone());
        for region in &mut self.regions {
            for ins in &mut region.instrs {
                if ins.result == Some(value) {
                    ins.result_ty = Some(result_ty);
                    ins.signature = Some(CoreSignature {
                        params,
                        rets,
                        generic_args,
                    });
                    return;
                }
            }
        }
    }

    /// Attach a closure's full signature (captures first, then the visible
    /// parameters) to its `MakeClosure`, without lying about the result: the
    /// value is a `FnPtr[ret]`, not a `ret`, and `ret` stays one stored result
    /// (a tuple return is one aggregate, not flattened components) (D-93).
    fn annotate_closure_value(
        &mut self,
        value: ValueId,
        params: Vec<Type>,
        ret: Type,
        fnptr_ty: Type,
        generic_args: BTreeMap<String, TypeArg>,
    ) {
        self.annotate_call(value, params, vec![ret.clone()], generic_args);
        self.value_ty.insert(value, fnptr_ty.clone());
        for region in &mut self.regions {
            for ins in &mut region.instrs {
                if ins.result == Some(value) {
                    ins.result_ty = Some(fnptr_ty.clone());
                    if let Some(sig) = &mut ins.signature {
                        sig.rets = vec![ret.clone()];
                    }
                    return;
                }
            }
        }
    }

    fn annotate_method_call(&mut self, value: ValueId, receiver: &Type, args: &[Type], ret: Type) {
        let mut params = Vec::with_capacity(args.len() + 1);
        params.push(receiver.clone());
        params.extend(args.iter().cloned());
        self.annotate_call(value, params, vec![ret], BTreeMap::new());
    }

    fn set_result_ty(&mut self, value: ValueId, ty: Type) {
        self.value_ty.insert(value, ty.clone());
        // Every operand of every instruction passes through here, so finding the
        // producing instruction by scanning all of them made typing quadratic in
        // the size of the function. The emitter records where each value was
        // produced, which is one lookup instead (D-72).
        let Some((region, slot)) = self.value_site.get(&value).copied() else {
            return;
        };
        if let Some(instruction) = self.regions[region].instrs.get_mut(slot) {
            if instruction.result == Some(value) {
                instruction.result_ty = Some(ty);
            }
        }
    }

    /// The instruction that produced `value`, by the emitter's index.
    fn instruction_of(&self, value: ValueId) -> Option<&CoreInstr> {
        let (region, slot) = *self.value_site.get(&value)?;
        self.regions[region].instrs.get(slot)
    }

    /// Fill metadata for operations whose result type is already determined by
    /// their opcode and operands. This is deliberately a second pass: lowering
    /// often emits a value before its first use, and `materialise` may not have
    /// seen it yet (notably enum payload projections and conversion calls).
    fn finalize_metadata(&mut self, f: &mut CoreFn) {
        let mut types = self.value_ty.clone();
        for _ in 0..16 {
            let mut grew = false;
            for region in &mut f.regions {
                for (v, ty) in &region.params {
                    if let std::collections::btree_map::Entry::Vacant(e) = types.entry(*v) {
                        e.insert(ty.clone());
                        grew = true;
                    }
                }
                for ins in &mut region.instrs {
                    if matches!(ins.op, Op::Call { .. }) && ins.signature.is_none() {
                        if let Some(signature) = self.infer_call_signature(ins, &types) {
                            ins.signature = Some(signature);
                            grew = true;
                        }
                    }
                    let Some(value) = ins.result else {
                        continue;
                    };
                    if ins.result_ty.is_none() {
                        if let Some(signature) = &ins.signature {
                            if let Some(ty) = signature_result_type(signature) {
                                ins.result_ty = Some(ty);
                                grew = true;
                            }
                        } else if let Some(ty) = self.infer_result_type(ins, &types) {
                            ins.result_ty = Some(ty);
                            grew = true;
                        }
                    }
                    if let Some(ty) = &ins.result_ty {
                        if let std::collections::btree_map::Entry::Vacant(e) = types.entry(value) {
                            e.insert(ty.clone());
                            grew = true;
                        }
                    }
                }
            }
            if !grew {
                break;
            }
        }
        self.value_ty = types;
    }

    fn infer_result_type(&self, ins: &CoreInstr, types: &BTreeMap<ValueId, Type>) -> Option<Type> {
        let span = Span::dummy();
        let operand = |i: usize| ins.operands.get(i).and_then(|v| types.get(v)).cloned();
        match &ins.op {
            Op::Arith { ty, .. }
            | Op::Div { ty }
            | Op::Mod { ty }
            | Op::Neg { ty }
            | Op::Mid { ty }
            | Op::Min { ty }
            | Op::Max { ty }
            | Op::Bit(_, ty)
            | Op::Cnt(_, ty) => Some(path_type(ty.name(), span)),
            Op::Not | Op::Cmp(_) | Op::FCmp { .. } | Op::IsNan(_) | Op::IsFinite(_) => {
                Some(path_type("bool", span))
            }
            Op::FArith { ty, .. }
            | Op::FNeg(ty)
            | Op::FAbs(ty)
            | Op::FSqrt(ty)
            | Op::FMin(ty)
            | Op::FMax(ty)
            | Op::FFloor(ty)
            | Op::FCeil(ty)
            | Op::FTrunc(ty)
            | Op::FFma(ty) => Some(path_type(ty.name(), span)),
            Op::Cast { to, .. } if is_plain_type_name(to) => Some(path_type(to, span)),
            Op::Read { .. } | Op::PtrLoad { .. } | Op::VolatileLoad { .. } => {
                operand(0).and_then(|t| elem_of(&t))
            }
            Op::Write { .. } => operand(0),
            Op::Len => Some(path_type("u64", span)),
            Op::Field { index, .. } => {
                let base = operand(0)?;
                let head = head_name(&base);
                if *index == 0 && self.table.enum_for_name(&head, &self.module).is_some() {
                    // Enum tags are symbols, represented by the same pointer
                    // width as string/symbol literals in LIR.
                    return Some(path_type("variant", span));
                }
                match &base.kind {
                    TypeKind::Tuple(fields) => fields.get(*index as usize).cloned(),
                    TypeKind::Path { args, .. } => {
                        let info = self.table.struct_for(&base, &self.module)?;
                        let (_, ty) = info.fields.get(*index as usize)?;
                        let subs = info
                            .generic_arities
                            .iter()
                            .zip(args.iter())
                            .map(|(n, a)| (n.clone(), a.clone()))
                            .collect();
                        Some(substitute(ty, &subs))
                    }
                    _ => None,
                }
            }
            Op::Project { index, .. } => {
                let base = operand(0)?;
                let info = self.table.enum_for(&base, &self.module)?;
                let variant = ins.lits.iter().find_map(|lit| match lit {
                    LitVal::Sym(name) => Some(name.as_str()),
                    _ => None,
                });
                let fields = if let Some(variant) = variant {
                    info.variants
                        .iter()
                        .find(|(name, _)| name == variant)
                        .map(|(_, fields)| fields)
                } else if info.variants.len() == 1 {
                    info.variants.first().map(|(_, fields)| fields)
                } else {
                    None
                }?;
                let declared = fields.get(*index as usize)?;
                let substitutions: BTreeMap<String, TypeArg> = info
                    .generics
                    .iter()
                    .zip(type_args(&base))
                    .map(|(name, arg)| (name.clone(), arg.clone()))
                    .collect();
                Some(substitute(declared, &substitutions))
            }
            Op::Tuple(_) => {
                let fields = ins
                    .operands
                    .iter()
                    .map(|v| types.get(v).cloned())
                    .collect::<Option<Vec<_>>>()?;
                Some(Type::new(TypeKind::Tuple(fields), span))
            }
            Op::ParJoin { lanes } => {
                let fields = ins
                    .operands
                    .iter()
                    .map(|v| types.get(v).cloned())
                    .collect::<Option<Vec<_>>>()?;
                if *lanes == 1 {
                    fields.first().cloned()
                } else {
                    Some(Type::new(TypeKind::Tuple(fields), span))
                }
            }
            Op::Construct { ty, .. } => {
                let head = ty.split(['[', '<']).next()?.trim();
                if is_plain_type_name(head) {
                    Some(path_type(head, span))
                } else {
                    None
                }
            }
            Op::Call { .. } => ins.signature.as_ref().and_then(signature_result_type),
            _ => None,
        }
    }

    fn infer_call_signature(
        &self,
        ins: &CoreInstr,
        types: &BTreeMap<ValueId, Type>,
    ) -> Option<CoreSignature> {
        let Op::Call { target, nargs } = &ins.op else {
            return None;
        };
        let name = match target {
            CallTarget::Builtin(name) | CallTarget::Bind(name) => name.clone(),
            CallTarget::Hash(_) | CallTarget::Indirect => return None,
        };
        let signature = self
            .table
            .functions
            .get(&name)
            .or_else(|| {
                self.table.functions.values().find(|sig| {
                    sig.symbol == name
                        || sig
                            .symbol
                            .strip_prefix(&name)
                            .is_some_and(|rest| rest.starts_with('@'))
                })
            })?
            .clone();
        let actual = ins
            .operands
            .iter()
            .take(*nargs as usize)
            .map(|v| types.get(v).cloned())
            .collect::<Option<Vec<_>>>()?;
        let recv = signature.has_self().then(|| actual.first()).flatten();
        let (ret, instantiated) = self.instantiate(&signature, &[], &actual, recv);
        let mut params = Vec::new();
        let mut arg_index = 0usize;
        for (p, ty) in signature.params.iter().zip(instantiated) {
            if matches!(p.kind, ParamKind::AttrOnly(_)) {
                continue;
            }
            let ty = ty
                .or_else(|| p.ty().cloned())
                .or_else(|| actual.get(arg_index).cloned());
            params.push(ty?);
            arg_index += 1;
        }
        Some(CoreSignature {
            params,
            rets: signature_return_types(&ret),
            generic_args: self.generic_substitutions(&signature, &[], &actual, recv),
        })
    }

    fn set_term(&mut self, region: RegionId, term: Terminator) {
        let idx = self.index_of(region);
        self.regions[idx].term = term;
    }

    fn declare(&mut self, name: &str, ty: Type, op: Operand, label: Label, is_state: bool) {
        self.next_binding_generation += 1;
        let generation = self.next_binding_generation;
        if let Operand::Value(v) = &op {
            self.value_ty.entry(*v).or_insert_with(|| ty.clone());
        }
        let linear =
            self.table.is_linear(&ty) && head_name(&ty) != "?" && head_name(&ty) != "FnPtr";
        let owns = self.table.owns(&ty);
        let span = ty.span;
        if let Some(last) = self.env.last_mut() {
            if let Some(old) = last
                .get(name)
                .filter(|b| b.owns && b.live && !b.is_state)
                .cloned()
            {
                if self
                    .leaked
                    .insert((name.to_string(), old.span.start, old.span.end))
                {
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Leak,
                            old.span,
                            format!("own binding `{name}` is not consumed before it is shadowed"),
                        )
                        .with_subcode("LEAK"),
                    );
                }
            }
            last.insert(
                name.to_string(),
                Bind {
                    declared: false,
                    ty,
                    op,
                    label,
                    linear,
                    moved: false,
                    live: linear,
                    owns,
                    borrows: None,
                    expired: None,
                    span,
                    generation,
                    is_state,
                    mutable: false,
                    param: false,
                },
            );
        }
    }

    fn binding_span(&mut self, name: &str, span: Span) {
        if let Some(b) = self.env.last_mut().and_then(|s| s.get_mut(name)) {
            b.span = span;
        }
    }

    /// Record that `name` was declared `let mut` (§3.4 places).
    fn mark_param(&mut self, name: &str) {
        for scope in self.env.iter_mut().rev() {
            if let Some(b) = scope.get_mut(name) {
                b.param = true;
                return;
            }
        }
    }

    fn mark_mutable(&mut self, name: &str, mutable: bool) {
        for scope in self.env.iter_mut().rev() {
            if let Some(b) = scope.get_mut(name) {
                b.mutable = mutable;
                return;
            }
        }
    }

    /// Mark the innermost binding `name` as declared by the programmer (D-47).
    fn mark_declared(&mut self, name: &str) {
        if let Some(b) = self.env.last_mut().and_then(|s| s.get_mut(name)) {
            b.declared = true;
        }
    }

    fn lookup(&self, name: &str) -> Option<&Bind> {
        for scope in self.env.iter().rev() {
            if let Some(b) = scope.get(name) {
                return Some(b);
            }
        }
        None
    }

    /// The owner whose storage a bound view keeps, if the binding is a view.
    ///
    /// `s.as_str()`/`v.get(i)`/`v.iter()` return a `&T` into the owner's block: the
    /// value travels with the owner's lifetime, and nothing in the type system used
    /// to enforce that (D-67). The chain is unwrapped back to the place it starts
    /// from, because `s.as_str()` and `s.bytes()[0..2]` are the same borrow.
    fn view_owner_of(value: &Expr, ty: &Type) -> Option<String> {
        if !type_holds_borrow(ty) {
            return None;
        }
        let mut expr = value;
        loop {
            match &expr.kind {
                ExprKind::MethodCall { recv, .. } | ExprKind::Field { recv, .. } => expr = recv,
                ExprKind::TupleIndex { recv, .. } => expr = recv,
                ExprKind::Unary {
                    op: UnOp::Deref | UnOp::MutRef,
                    expr: inner,
                } => expr = inner,
                ExprKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
                    return Some(path.segments[0].name.clone())
                }
                _ => return None,
            }
        }
    }

    /// Record that `name` is a view of `owner`.
    fn mark_view(&mut self, name: &str, owner: &str) {
        for scope in self.env.iter_mut().rev() {
            if let Some(bind) = scope.get_mut(name) {
                bind.borrows = Some(owner.to_string());
                return;
            }
        }
    }

    /// The owner went away (freed, reassigned): every view of it is now a dangling
    /// pointer, whatever the type system thinks.
    fn expire_views_of(&mut self, owner: &str, how: &str) {
        for scope in self.env.iter_mut() {
            for bind in scope.values_mut() {
                if bind.borrows.as_deref() == Some(owner) && bind.expired.is_none() {
                    bind.expired = Some(format!("`{owner}` was {how}"));
                }
            }
        }
    }

    fn use_binding(&mut self, name: &str, span: Span, consume: bool) -> Result<Typed, Diagnostic> {
        let bind = match self.lookup(name) {
            Some(b) => b.clone(),
            None => return Err(self.unknown_name(name, span)),
        };
        if let Some(reason) = &bind.expired {
            return Err(Diagnostic::new(
                ErrorCode::Borrow,
                span,
                format!(
                    "`{name}` is a view of storage that no longer exists: {reason}, and the view is \
                     used afterwards. A view keeps its owner's bytes, not a copy; free or reassign \
                     it only after the last use of the view (DEVIATIONS D-67)"
                ),
            )
            .with_subcode("VIEW_EXPIRY"));
        }
        if bind.moved && bind.linear {
            return Err(Diagnostic::new(
                ErrorCode::DoubleConsume,
                span,
                format!("own binding `{name}` is used after it was consumed"),
            )
            .with_subcode("DOUBLE_CONSUME"));
        }
        if consume && bind.linear {
            for scope in self.env.iter_mut().rev() {
                if let Some(b) = scope.get_mut(name) {
                    b.moved = true;
                    b.live = false;
                    break;
                }
            }
        }
        // A consumed owner takes every view of it with it (`free`, and any other
        // consuming use). This is what native fails stop on, and the VM answers with
        // a copy — the two executors disagreeing about a program that should never
        // have been accepted (D-67).
        if consume && bind.owns {
            self.expire_views_of(name, "freed");
        }
        Ok(Typed {
            op: bind.op,
            ty: bind.ty,
            label: bind.label,
        })
    }

    fn unknown_name(&self, name: &str, span: Span) -> Diagnostic {
        Diagnostic::new(
            ErrorCode::Name,
            span,
            format!("unknown name `{name}` in `{}`", self.fn_name),
        )
        .with_subcode("UNKNOWN_NAME")
    }

    // -- ghost context ------------------------------------------------------

    fn push_binding_facts(&mut self, name: &str, ty: &Type) {
        let var = || LinExpr::var(ghost_name(name));
        match head_name(ty).as_str() {
            "Fin" => {
                if let Some(r) = index_bound(ty) {
                    if let Some(n) = r.hi_exclusive.as_ref().and_then(lin_of) {
                        // 0 <= i < n
                        self.ranges.insert(
                            ghost_name(name),
                            VarRange {
                                lo: Some(0),
                                hi: None,
                                integer: true,
                            },
                        );
                        self.hyps.push(var().neg());
                        self.hyps.push(sub_const(var().sub(&n), -1));
                    }
                }
            }
            "Nat" => {
                if let Some(r) = index_bound(ty) {
                    if let Some(lo) = r.lo.as_ref().and_then(lin_of) {
                        self.hyps.push(lo.sub(&var()));
                    }
                    if let Some(hi) = r.hi_exclusive.as_ref().and_then(lin_of) {
                        self.hyps.push(sub_const(var().sub(&hi), -1));
                    }
                } else {
                    self.hyps.push(var().neg());
                }
            }
            "Int" => {}
            "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize"
            | "c_int" | "c_uint" | "c_size_t" | "c_long" | "c_ulong" | "c_ssize_t" => {
                if let Some((lo, hi)) = fixed_integer_bounds(ty) {
                    if let (Some(lower), Some(upper)) = (
                        LinExpr::constant(lo).checked_sub(&var()),
                        var().checked_sub(&LinExpr::constant(hi)),
                    ) {
                        self.hyps.extend([lower, upper]);
                        self.ranges.insert(
                            ghost_name(name),
                            VarRange {
                                lo: Some(lo),
                                hi: Some(hi),
                                integer: true,
                            },
                        );
                    }
                }
            }
            // An array's length is its type argument: `#len(a) == n` is what
            // makes `a[i]` provable against `i < n`.
            "Arr" => {
                let len_lin = type_args(ty)
                    .last()
                    .and_then(type_arg_expr)
                    .and_then(|e| lin_of(&e));
                if let Some(lin) = len_lin {
                    let l = LinExpr::var(format!("#len({name})"));
                    if let (Some(l_en), Some(n_el), Some(l_neg)) = (
                        l.clone().checked_sub(&lin),
                        lin.checked_sub(&l),
                        l.clone().checked_neg(),
                    ) {
                        self.hyps.extend([l_en, n_el, l_neg]);
                        self.ranges.insert(
                            format!("#len({name})"),
                            VarRange {
                                lo: Some(0),
                                hi: None,
                                integer: true,
                            },
                        );
                    }
                }
            }
            // A view carries its own length, and a length is a count of
            // elements: it is never negative. Without this fact a *parameter*
            // view has a free length atom, so `inv(i <= v.len())` held at entry
            // only for lengths the solver could not rule out as negative
            // (`CE: #len(v) = -1`) and every loop over a slice was unprovable
            // (D-111). `state_view_length` records the same floor for views
            // built in the body; this is the entry case.
            "[T]" | "str" => {
                let len = LinExpr::var(format!("#len({name})"));
                self.hyps.push(len.neg());
                self.ranges.insert(
                    format!("#len({name})"),
                    VarRange {
                        lo: Some(0),
                        hi: None,
                        integer: true,
                    },
                );
            }
            "bool" => {}
            _ => {}
        }
    }

    /// Add the range guaranteed by a value's type to an expression-ghost
    /// symbol.  This is deliberately separate from `push_binding_facts`:
    /// fields and SSA results do not necessarily pass through a source binding.
    fn push_value_range_facts(&mut self, symbol: String, ty: &Type) {
        if let Some((lo, hi)) = fixed_integer_bounds(ty) {
            self.ranges.insert(
                symbol,
                VarRange {
                    lo: Some(lo),
                    hi: Some(hi),
                    integer: true,
                },
            );
        }
    }

    /// A `Fin`/`Nat`/unsigned field has the same index range as a local of
    /// that type.  Field expressions do not go through `bind_pattern`, so their
    /// ghost names need these facts explicitly (for example `s.at` in
    /// `s.base[s.at]`).
    fn push_field_index_facts(&mut self, index: &Expr) {
        if !matches!(
            index.kind,
            ExprKind::Field { .. } | ExprKind::TupleIndex { .. }
        ) {
            return;
        }
        let (Some(ty), Some(var)) = (self.receiver_type(index), lin_of(index)) else {
            return;
        };
        match head_name(&ty).as_str() {
            "Fin" => {
                self.hyps.push(var.clone().neg());
                if let Some(bound) = index_bound(&ty)
                    .and_then(|r| r.hi_exclusive)
                    .and_then(|e| lin_of(&e))
                {
                    self.hyps.push(var.sub(&bound).add(&LinExpr::constant(1)));
                }
            }
            "Nat" => {
                if let Some(bounds) = index_bound(&ty) {
                    if let Some(lo) = bounds.lo.and_then(|e| lin_of(&e)) {
                        self.hyps.push(lo.sub(&var));
                    }
                    if let Some(hi) = bounds.hi_exclusive.and_then(|e| lin_of(&e)) {
                        self.hyps.push(var.sub(&hi).add(&LinExpr::constant(1)));
                    }
                } else {
                    self.hyps.push(var.neg());
                }
            }
            "u8" | "u16" | "u32" | "u64" | "usize" | "c_size_t" | "c_uint" | "c_ulong" => {
                self.hyps.push(var.neg())
            }
            _ => {}
        }
    }

    fn make_goal(
        &self,
        conclusion: LinExpr,
        extra: &[LinExpr],
        statement: impl Into<String>,
    ) -> Goal {
        let statement = statement.into();
        let attachment = self.relevant_context(std::iter::once(&conclusion).chain(extra.iter()));
        let mut g = Goal::new(statement);
        for h in &attachment.facts {
            g = g.assume(h.clone(), "context");
        }
        if let Some(pool) = attachment.summaries {
            g = g.with_summary_pool(pool, attachment.summaries_len);
        }
        g = g.with_summary_roots(attachment.summary_roots);
        for (variable, range) in attachment.ranges {
            g = g.with_range(variable, range);
        }
        for h in extra {
            g = g.assume(h.clone(), "context");
        }
        g = g.with_conclusion(conclusion);
        g
    }

    fn make_product_goal(
        &self,
        product: ProductGoal,
        extra: &[LinExpr],
        statement: impl Into<String>,
    ) -> Goal {
        let attachment = self.relevant_context(product.factors.iter().chain(extra.iter()));
        let mut g = Goal::new(statement).with_product(product);
        for h in &attachment.facts {
            g = g.assume(h.clone(), "context");
        }
        if let Some(pool) = attachment.summaries {
            g = g.with_summary_pool(pool, attachment.summaries_len);
        }
        g = g.with_summary_roots(attachment.summary_roots);
        for (variable, range) in attachment.ranges {
            g = g.with_range(variable, range);
        }
        for h in extra {
            g = g.assume(h.clone(), "context");
        }
        g
    }

    /// The part of the accumulated context an obligation can use: the facts that
    /// share a variable with the goal, transitively, plus any constant
    /// contradiction (which closes any goal).
    ///
    /// Attachment is decided here, when the obligation is built, instead of being
    /// left to the solver to rediscover from the whole prefix. Dropping an
    /// assumption can only strengthen the obligation, so the filter cannot make a
    /// proof unsound; what it can do is fail to prove something a dropped fact
    /// would have decided, which the TCB then rejects rather than accepts.
    ///
    /// A variable with a spine entry contributes its summary *instead of* its
    /// definition: the definition is dropped in the same step that attaches the
    /// summary, and the walk continues from the summary's root instead of from the
    /// intermediate variables of the chain. Dropping and attaching are one
    /// decision on purpose — a dropped definition without a summary is a lost fact,
    /// and a summary next to its own definition is what makes the reduction
    /// expensive again.
    ///
    /// A variable whose summary cannot be represented keeps its definitions and is
    /// walked like any other, so the fallback is the previous behaviour rather than
    /// a hole.
    fn relevant_context<'e>(&self, seeds: impl Iterator<Item = &'e LinExpr>) -> Attachment {
        let mut attachment = Attachment::default();
        if self.hyps.is_empty() {
            return attachment;
        }
        let seeds: Vec<&str> = seeds
            .flat_map(|seed| seed.coeffs.keys().map(String::as_str))
            .collect();
        let (attached, kept) = self.walk_context(&seeds);
        // A constant contradiction closes any goal, so it is kept for every
        // obligation; the rest of the context is the walk's result.
        let mut carried: Vec<usize> = kept;
        carried.extend(
            self.hyps
                .constants()
                .iter()
                .copied()
                .filter(|position| self.hyps[*position].constant > 0),
        );
        carried.sort_unstable();
        carried.dedup();
        for position in &carried {
            attachment.facts.push(self.hyps[*position].clone());
        }
        // An obligation carries a prefix of the function's summary table — the
        // entries recorded so far — and names the ones it uses as roots. Sharing
        // the entries keeps a goal's summaries independent of the chain length.
        let mut roots: Vec<usize> = Vec::new();
        for variable in &attached {
            if let Some(entry) = self.spine.get(variable) {
                roots.push(entry.summaries.0);
                roots.push(entry.summaries.1);
            }
        }
        if let Some(last) = roots.iter().max() {
            let len = *last + 1;
            attachment.summaries = Some(self.summary_pool(len));
            attachment.summaries_len = len;
        }
        roots.sort_unstable();
        attachment.summary_roots = roots;
        let mut variables = attached.clone();
        variables.extend(seeds.iter().map(|seed| seed.to_string()));
        for position in &carried {
            variables.extend(self.hyps[*position].coeffs.keys().cloned());
        }
        for variable in &variables {
            attachment.variables.insert(variable.clone());
            if let Some(range) = self.ranges.get(variable) {
                attachment.ranges.push((variable.clone(), range.clone()));
                continue;
            }
            // A summarised variable inherits the range its summary implies: the
            // definition that used to give it one is not in the context any more,
            // and the box fragment needs a bound per variable to decide at all.
            if let Some(range) = self.implied_range(variable) {
                attachment.ranges.push((variable.clone(), range));
            }
        }
        attachment
    }

    /// One walk of the context. Returns the variables whose summaries this walk
    /// attaches, and which hypotheses it keeps.
    fn walk_context(&self, seeds: &[&str]) -> (HashSet<String>, Vec<usize>) {
        // `kept` is the set of positions in the neighbourhood, and it is small:
        // a vector as long as the *whole* hypothesis list made attachment cost
        // the program prefix again, which is exactly what it exists to avoid
        // (D-72).
        let mut keep: std::collections::HashSet<usize> = std::collections::HashSet::new();
        let mut kept: Vec<usize> = Vec::new();
        let mut summaries: HashSet<String> = HashSet::new();
        let mut visited: HashSet<&str> = HashSet::new();
        let mut queue: Vec<&str> = seeds.to_vec();
        while let Some(variable) = queue.pop() {
            if !visited.insert(variable) {
                continue;
            }
            if let Some(entry) = self.spine.get(variable) {
                // A summarised variable stands for its summary: the root joins the
                // walk, the intermediate variables of the chain do not. What the
                // summary replaces is the *definition*, not every fact about the
                // name: a bound or range stated about the variable itself is still
                // a fact of this point of the program, and dropping it loses
                // whatever the definition-chain would have said about it (that is
                // how `mid(lo, hi)` bounds disappeared behind a summary).
                summaries.insert(variable.to_string());
                if entry.root.as_str() != variable {
                    queue.push(entry.root.as_str());
                }
                for position in self.hyps.positions(variable) {
                    let position = *position;
                    if !keep.insert(position) {
                        continue;
                    }
                    if entry.holds_definition(&self.hyps[position]) {
                        continue;
                    }
                    kept.push(position);
                }
                continue;
            }
            for position in self.hyps.positions(variable) {
                let position = *position;
                if !keep.insert(position) {
                    continue;
                }
                // A definition of a summarised variable is replaced by that
                // variable's summary, and the summary's root joins the walk. Both
                // halves happen in this one place, so a dropped definition always
                // has its summary attached instead.
                if let Some(defined) = self.replaced_definition(&self.hyps[position]) {
                    if let Some(entry) = self.spine.get(&defined) {
                        summaries.insert(defined.clone());
                        if entry.root.as_str() != defined {
                            queue.push(entry.root.as_str());
                        }
                    }
                    continue;
                }
                kept.push(position);
                queue.extend(self.hyps[position].coeffs.keys().map(String::as_str));
            }
        }
        (summaries, kept)
    }

    /// The summarised variable whose definition `hypothesis` is, if any.
    fn replaced_definition(&self, hypothesis: &LinExpr) -> Option<String> {
        hypothesis.coeffs.keys().find_map(|name| {
            self.spine
                .get(name)
                .filter(|entry| entry.holds_definition(hypothesis))
                .map(|_| name.clone())
        })
    }

    /// The range `x = scale*root + offset` implies for `x`, when `x` has no range
    /// of its own and the root has one. `scale` is non-negative by construction, so
    /// the interval maps monotonically.
    fn implied_range(&self, variable: &str) -> Option<VarRange> {
        let entry = self.spine.get(variable)?;
        let root = self.ranges.get(&entry.root)?;
        let map = |bound: i128| bound.checked_mul(entry.scale)?.checked_add(entry.offset);
        Some(VarRange {
            lo: match root.lo {
                Some(lo) => Some(map(lo)?),
                None => None,
            },
            hi: match root.hi {
                Some(hi) => Some(map(hi)?),
                None => None,
            },
            integer: true,
        })
    }

    /// Run a loop-step obligation with the hypotheses and ranges from the
    /// iteration's incoming state. Assignments in the body may legitimately
    /// invalidate the current post-state facts; the induction step still needs
    /// the pre-state guard and invariant.
    fn with_hypothesis_context<T>(
        &mut self,
        context: &(Vec<LinExpr>, BTreeMap<String, VarRange>),
        f: impl FnOnce(&mut Self) -> T,
    ) -> T {
        let old_hyps = std::mem::take(&mut self.hyps);
        self.hyps.assign(context.0.clone());
        let old_ranges = std::mem::replace(&mut self.ranges, context.1.clone());
        let result = f(self);
        self.hyps = old_hyps;
        self.ranges = old_ranges;
        result
    }

    /// An unsupported contract is not a successful proof.  Keep the solver's
    /// existing `E2002/UNPROVABLE` convention for contract goals, but make the
    /// reason visible instead of recording a silent skip.
    fn reject_unsupported_contract(&mut self, span: Span, clause: String) {
        self.diags.push(
            Diagnostic::new(
                ErrorCode::NotCopy,
                span,
                format!("contract is outside the supported linear fragment: {clause}"),
            )
            .with_subcode("UNPROVABLE"),
        );
    }

    fn report_quantified_require_error(&mut self, req: &Expr) {
        if self.quantified_error_reported {
            return;
        }
        self.quantified_error_reported = true;
        self.reject_unsupported_contract(req.span, format!("requires: {}", expr_text(req)));
    }

    fn report_quantified_loop_error(&mut self, inv: &Expr) {
        if self.quantified_error_reported {
            return;
        }
        self.quantified_error_reported = true;
        self.reject_unsupported_contract(inv.span, format!("loop invariant: {}", expr_text(inv)));
    }

    /// Run a closure with one loop invariant in the assumption context.  The
    /// saved vector is restored even when lowering returns an error, and a
    /// nested loop therefore retains its outer induction context.
    fn with_loop_invariant<T>(&mut self, inv: Option<&Expr>, f: impl FnOnce(&mut Self) -> T) -> T {
        let saved = self.loop_invariants.clone();
        if let Some(inv) = inv.filter(|inv| loop_invariant_supported(inv)) {
            self.loop_invariants.push(inv.clone());
        }
        let result = f(self);
        self.loop_invariants = saved;
        result
    }

    /// Extract only conjunctive linear facts from an invariant.  Disjunctive
    /// and quantified components remain in `loop_invariants` and are handled
    /// by `require_cases_for_goal`; dropping an unsupported component here is
    /// conservative, not an assumption.
    fn loop_linear_hyps(&self, inv: &Expr) -> Vec<LinExpr> {
        let mut out = Vec::new();
        for component in loop_invariant_components(inv) {
            if matches!(component.kind, ExprKind::Quantified { .. }) {
                continue;
            }
            if let Some(cs) = constraints_of(&component, true) {
                out.extend(cs);
            }
        }
        out
    }

    /// Names occurring in the current linear context.  They provide both
    /// relevance filtering and a fallback for compiler-generated ghost
    /// variables, which have no corresponding source `let` expression.
    fn quantifier_context_names(&self, goal: &Goal) -> BTreeSet<String> {
        let mut names = BTreeSet::new();
        let mut add = |expr: &LinExpr| {
            names.extend(expr.coeffs.keys().cloned());
        };
        for constraint in goal.context_constraints() {
            add(&constraint.expr);
        }
        for hyp in self.hyps.iter() {
            add(hyp);
        }
        for case in &self.require_cases {
            for hyp in case {
                add(hyp);
            }
        }
        names.extend(self.ranges.keys().cloned());
        names
    }

    fn quantifier_candidate_relevant(candidate: &Expr, names: &BTreeSet<String>) -> bool {
        let text = expr_text(candidate);
        if text.is_empty() {
            return false;
        }
        names
            .iter()
            .any(|name| name == &text || ghost_mentions(name, &text))
    }

    fn quantifier_candidates_for_goal(&self, goal: &Goal) -> Vec<Expr> {
        let names = self.quantifier_context_names(goal);
        let mut candidates = self.quantifier_candidates.clone();
        // A fresh quantifier variable or a ghost expression can occur in a
        // goal without having been recorded by `record_value_facts`.
        for name in &names {
            let simple = !name.is_empty() && name.chars().all(|c| c.is_alphanumeric() || c == '_')
                || name.starts_with("#qc");
            if simple || name.parse::<i128>().is_ok() {
                candidates.push(contract_path(name.clone(), Span::dummy()));
            }
        }
        for literal in [0, 1] {
            candidates.push(Expr::new(
                ExprKind::Lit(Lit::Int {
                    value: literal,
                    suffix: None,
                }),
                Span::dummy(),
            ));
        }
        let mut seen = BTreeSet::new();
        candidates.retain(|candidate| {
            let text = expr_text(candidate);
            Self::quantifier_candidate_relevant(candidate, &names) && seen.insert(text)
        });
        candidates.sort_by_key(expr_text);
        candidates
    }

    /// Whether a candidate occurs in the actual linear goal context.  This is
    /// deliberately narrower than the function-wide candidate relevance used
    /// for the fallback: an unrelated comparison must not acquire new proof
    /// cases merely because it occurs elsewhere in the function.
    fn quantifier_candidate_in_goal(&self, goal: &Goal, candidate: &Expr) -> bool {
        let mut names = BTreeSet::new();
        for constraint in goal.context_constraints() {
            names.extend(constraint.expr.coeffs.keys().cloned());
        }
        names.extend(goal.conclusion.expr.coeffs.keys().cloned());
        let text = expr_text(candidate);
        if names
            .iter()
            .any(|name| name == &text || ghost_mentions(name, &text))
        {
            return true;
        }
        lin_of(candidate)
            .is_some_and(|linear| linear.coeffs.keys().any(|name| names.contains(name)))
    }

    /// Check for a hypothesis of the form `left <= right` (or the integer
    /// strict form `left < right`).  Contract guards use these canonical
    /// linear forms, so this selects an instantiation without asking the
    /// solver to guess which orientation is useful.
    fn goal_has_ordered_pair(goal: &Goal, left: &LinExpr, right: &LinExpr) -> bool {
        let Some(diff) = left.clone().checked_sub(right) else {
            return false;
        };
        [-1, 0, 1].into_iter().any(|constant| {
            diff.clone()
                .checked_add(&LinExpr::constant(constant))
                .is_some_and(|expected| goal.hypotheses.iter().any(|hyp| hyp.expr == expected))
        })
    }

    /// Choose a finite set of values for a universal requirement.  Most
    /// goals retain the historical diagonal instance.  For a two-binder
    /// index ordering requirement, a fresh index and a comparison index with
    /// an explicit order in this goal need the corresponding off-diagonal
    /// instance (for example `sorted[k] <= sorted[mid]`).  Only that one
    /// instance is added; adding arbitrary pairs would create unhelpful
    /// vacuous solver cases and would make proof search needlessly explosive.
    fn quantified_instantiation_tuples(
        &self,
        params: &[lattice_ast::surface::Param],
        goal: &Goal,
        candidates: &[Expr],
    ) -> Vec<Vec<Expr>> {
        let fallback = || vec![vec![candidates[0].clone(); params.len()]];
        if params.len() != 2 || candidates.is_empty() {
            return fallback();
        }
        let Some(fresh) = candidates.iter().find(|candidate| {
            contract_path_name(candidate).is_some_and(|name| name.starts_with("#qc"))
        }) else {
            return fallback();
        };
        // If the goal itself contains two fresh indices and an ordering
        // between them, instantiate a universal two-binder assumption with
        // that same ordered pair.  The diagonal fallback would only prove
        // `P(i, i)` and could not use the assumption to prove `P(i, j)`.
        let fresh_indices: Vec<Expr> = candidates
            .iter()
            .filter(|candidate| {
                contract_path_name(candidate).is_some_and(|name| name.starts_with("#qc"))
            })
            .cloned()
            .collect();
        for (index, left) in fresh_indices.iter().enumerate() {
            for right in fresh_indices.iter().skip(index + 1) {
                let (Some(left_lin), Some(right_lin)) = (lin_of(left), lin_of(right)) else {
                    continue;
                };
                if Self::goal_has_ordered_pair(goal, &left_lin, &right_lin) {
                    return vec![vec![left.clone(), right.clone()]];
                }
                if Self::goal_has_ordered_pair(goal, &right_lin, &left_lin) {
                    return vec![vec![right.clone(), left.clone()]];
                }
            }
        }
        let lets = self.expanded_lets();
        let mut indices = Vec::new();
        let mut seen = BTreeSet::new();
        for (recv, _) in self.comparison_sources.values() {
            let ExprKind::Index {
                index,
                range_end: None,
                ..
            } = &recv.kind
            else {
                continue;
            };
            for selection in [(**index).clone(), subst(index, &lets)] {
                let Some(value) = self.normalize_contract_expr_versioned(&selection) else {
                    continue;
                };
                if lin_of(&selection).is_none()
                    || lin_of(&value).is_none()
                    || !self.quantifier_candidate_in_goal(goal, &selection)
                    || !self.quantifier_candidate_in_goal(goal, &value)
                    || !seen.insert(format!("{}|{}", expr_text(&selection), expr_text(&value)))
                {
                    continue;
                }
                indices.push((selection, value));
            }
        }
        for (selection, value) in indices {
            let (Some(a), Some(b)) = (lin_of(fresh), lin_of(&selection)) else {
                continue;
            };
            if Self::goal_has_ordered_pair(goal, &a, &b) {
                return vec![vec![fresh.clone(), value]];
            }
            if Self::goal_has_ordered_pair(goal, &b, &a) {
                return vec![vec![value, fresh.clone()]];
            }
        }
        fallback()
    }

    /// Expand universal requirements only at source expressions relevant to
    /// this goal.  Instantiations are combined conjunctively: choosing one
    /// alternative per instantiation is sound, whereas taking a disjunction
    /// of different instantiations would not be.
    fn require_cases_for_goal(&mut self, goal: &Goal) -> Vec<Vec<LinExpr>> {
        let mut cases = self.require_cases.clone();

        // Plain conjuncts of an active loop invariant are ordinary hypotheses.
        // Quantified components are instantiated below; in particular, do not
        // flatten a disequality into both of its alternatives.
        for inv in self.loop_invariants.clone() {
            for component in loop_invariant_components(&inv) {
                if matches!(component.kind, ExprKind::Quantified { .. }) {
                    continue;
                }
                let Some(next) = linear_condition_cases(&component, true) else {
                    self.report_quantified_loop_error(&inv);
                    return cases;
                };
                cases = cartesian_cases(&cases, &next);
                cases.retain(|case| !linear_case_contradictory(case));
            }
        }

        let mut quantified: Vec<(Expr, bool)> = self
            .quantified_requires
            .iter()
            .cloned()
            .map(|req| (req, false))
            .collect();
        quantified.extend(
            self.loop_invariants
                .iter()
                .flat_map(loop_invariant_components)
                .filter(|component| matches!(component.kind, ExprKind::Quantified { .. }))
                .map(|req| (req, true)),
        );
        if quantified.is_empty() {
            return cases;
        }
        let candidates = self.quantifier_candidates_for_goal(goal);
        for (req, is_loop_invariant) in quantified {
            let Some((params, _)) = quantified_parts(&req) else {
                if is_loop_invariant {
                    self.report_quantified_loop_error(&req);
                } else {
                    self.report_quantified_require_error(&req);
                }
                return cases;
            };
            let tuples = if params.is_empty() {
                // `forall() => P` is just `P`; it must not disappear merely
                // because there are no witnesses to choose.
                vec![Vec::<Expr>::new()]
            } else {
                if candidates.is_empty() {
                    continue;
                }
                self.quantified_instantiation_tuples(params, goal, &candidates)
            };
            let mut instantiated_cases = vec![Vec::new()];
            for values in tuples {
                let Some(body) = instantiate_quantified_with_values(&req, &values) else {
                    if is_loop_invariant {
                        self.report_quantified_loop_error(&req);
                    } else {
                        self.report_quantified_require_error(&req);
                    }
                    return cases;
                };
                let Some(bounds) = quantified_range_conditions(&req, &values) else {
                    if is_loop_invariant {
                        self.report_quantified_loop_error(&req);
                    } else {
                        self.report_quantified_require_error(&req);
                    }
                    return cases;
                };
                // A typed binder restricts the domain; it does not license
                // assuming that an arbitrary candidate is in that domain.
                // Instantiate the claim as `bounds -> body`, so an out-of-range
                // candidate takes the vacuous branch instead of acquiring a
                // fabricated range fact.
                let condition = if bounds.is_empty() {
                    body
                } else {
                    let mut lhs = bounds[0].clone();
                    for bound in bounds.iter().skip(1) {
                        lhs = Expr::new(
                            ExprKind::Binary {
                                op: BinOp::And,
                                lhs: Box::new(lhs),
                                rhs: Box::new(bound.clone()),
                            },
                            req.span,
                        );
                    }
                    Expr::new(
                        ExprKind::Implies {
                            lhs: Box::new(lhs),
                            rhs: Box::new(body),
                            iff: false,
                        },
                        req.span,
                    )
                };
                let simplified = self.simplify_contract_constructors(&condition);
                let Some(mut one) = linear_condition_cases(&simplified, true) else {
                    if is_loop_invariant {
                        self.report_quantified_loop_error(&req);
                    } else {
                        self.report_quantified_require_error(&req);
                    }
                    return cases;
                };
                one.retain(|case| !linear_case_contradictory(case));
                if one.is_empty() {
                    // This witness is outside the binder's range or
                    // contradictory with the current context.  It contributes
                    // no usable fact; other witnesses are still considered.
                    continue;
                }
                instantiated_cases = cartesian_cases(&instantiated_cases, &one);
            }
            if instantiated_cases.is_empty() {
                continue;
            }
            cases = cartesian_cases(&cases, &instantiated_cases);
            cases.retain(|case| !linear_case_contradictory(case));
        }
        cases
    }

    /// The enclosing construct an obligation is stated in, for the diagnostic
    /// that says where to split (D-72). A reduction body is its own context —
    /// its obligations are about one step of the reduction, not about the whole
    /// sequence.
    fn obligation_scope(&self) -> Option<&'static str> {
        if !self.loop_invariants.is_empty() || !self.fold_specs.is_empty() {
            // A loop and a `fold` reduction state the same kind of obligation:
            // one step, over the state the loop keeps.
            Some("loop")
        } else {
            None
        }
    }

    fn obligation(
        &mut self,
        kind: ObligationKind,
        goal: Goal,
        span: Span,
        tactic: &str,
        site: Option<CertSite>,
    ) -> String {
        let cases = self.require_cases_for_goal(&goal);
        let mut last = String::new();
        for case in cases {
            self.obligations += 1;
            let tag = format!("{}#{}", kind.name(), self.obligations);
            let mut goal = goal.clone();
            for hypothesis in case {
                goal = goal.assume(hypothesis, "requires");
            }
            let facts = goal.hypotheses.len();
            let scope = self.obligation_scope();
            self.reqs.push(ObligationRequest {
                function: self.fn_name.clone(),
                id: self.obligations,
                tag: tag.clone(),
                kind,
                goal,
                tactic: tactic.to_string(),
                span,
                site,
                proof: None,
                facts,
                scope,
            });
            last = tag;
        }
        last
    }
}

impl<'a> Lowerer<'a> {
    /// Add both directions of a ghost equality.  Keeping the two inequalities
    /// separate is intentional: the solver's certificates are built from
    /// linear hypotheses, not from a special equality atom.
    fn add_ghost_eq(&mut self, a: LinExpr, b: LinExpr) {
        // Keep both directions together.  If either subtraction overflows,
        // omit the equality rather than storing one wrapped direction and
        // accidentally treating an inequality as an equality.
        let Some((ab, ba)) = a.clone().checked_sub(&b).zip(b.clone().checked_sub(&a)) else {
            return;
        };
        self.hyps.push(ab.clone());
        self.hyps.push(ba.clone());
        self.record_spine(&a, &b, &ab, &ba);
    }

    /// State what a view's length is, in one place.
    ///
    /// Both places that can know a slice view's length go through here — the
    /// binding that names it and the call argument that passes it — so the fact
    /// cannot be stated one way in one place and another way in the other. A
    /// length is also a non-negative integer, which an indexing obligation needs
    /// before it can compare it with an index (D-82).
    fn state_view_length(&mut self, atom: String, len: LinExpr) {
        self.add_ghost_eq(LinExpr::var(atom.clone()), len);
        self.ranges.insert(
            atom,
            VarRange {
                lo: Some(0),
                hi: None,
                integer: true,
            },
        );
    }

    /// Record the telescoped form of a definition `a = b`, when `a` is a plain
    /// variable and `b` is affine in a single variable.
    ///
    /// The summary is composed from this definition and the parent's summary, so
    /// its derivation is a two-term Farkas combination with the parent's weights
    /// scaled by this step's coefficient. Anything that does not fit that shape
    /// (several variables, a negative multiple, overflow, a definition that
    /// mentions its own variable) gets no summary: the raw facts stay and the
    /// obligation keeps carrying them.
    fn record_spine(&mut self, a: &LinExpr, b: &LinExpr, ab: &LinExpr, ba: &LinExpr) {
        // The equality arrives in both argument orders from different paths;
        // normalise to the plain-variable side so every copy lands in one entry.
        let (var, definition) = if is_plain_variable(a) {
            let Some(name) = a.coeffs.keys().next().cloned() else {
                return;
            };
            (name, ab.clone())
        } else if is_plain_variable(b) {
            // The other argument order: `ba = b - a` is exactly the shape the
            // composition wants, and this is the copy that used to escape.
            let Some(name) = b.coeffs.keys().next().cloned() else {
                return;
            };
            (name, ba.clone())
        } else {
            return;
        };
        let Some((source, coefficient, constant)) = affine_step(&definition, &var) else {
            self.spine.remove(&var);
            return;
        };
        if !b_is_single_variable(&definition, &var) || coefficient < 0 {
            self.spine.remove(&var);
            return;
        }
        // `x = y` is an alias: the composed summary states `x = root` and the
        // root joins the walk, so the alias is not *hidden*, it is one step of the
        // same chain. Keeping aliases uncompressed instead made every alias chain
        // — and a chain of `a * 1` is a chain of aliases — carry its whole length
        // in each obligation's neighbourhood, which is the cost D-72 removes.
        let previous = self.spine.remove(&var);
        // Compose with the *source's* summary, not with this variable's previous
        // one: the chain is `x = k*y + c` over `y = k'*root + c'`.
        let parent = self.spine.get(&source);
        // An alias whose source is not summarised stays walkable. Summarising it
        // would state `x = y` *instead of* the definition, and every later fact
        // about `x` — a bound, a range, another alias — would then hang off a name
        // whose own facts are no longer attached. That is how `mid(lo, hi)`'s
        // bounds disappeared; a chain of `a = b` on top of a summarised base is
        // still compressed, which is the case that matters for a product chain.
        if parent.is_none() && coefficient == 1 && constant == 0 {
            self.spine.remove(&var);
            return;
        }
        let (root, scale, offset, inherited) = match parent {
            Some(parent) => {
                let Some(scale) = parent.scale.checked_mul(coefficient) else {
                    return;
                };
                let Some(shift) = parent.offset.checked_mul(coefficient) else {
                    return;
                };
                let Some(offset) = shift.checked_add(constant) else {
                    return;
                };
                (parent.root.clone(), scale, offset, Some(parent.summaries))
            }
            None => (source, coefficient, constant, None),
        };
        let definition = (
            definition.clone(),
            definition
                .clone()
                .checked_neg()
                .unwrap_or_else(|| definition.clone()),
        );
        let mut entry = SpineEntry {
            root,
            scale,
            offset,
            definition,
            step: coefficient,
            summaries: (0, 0),
        };
        // An unrepresentable summary must leave the definitions alone.
        if entry.forward_fact(&var).is_none() || entry.backward_fact(&var).is_none() {
            return;
        }
        if let Some(mut old) = previous {
            if old.root == entry.root && old.scale == entry.scale && old.offset == entry.offset {
                old.definition = entry.definition;
                self.spine.insert(var, old);
                return;
            }
        }
        // One step per direction: this definition, plus the parent's fact scaled by
        // the step. The parent is cited by index, so its own derivation is not
        // copied — the chain lives in the citation order, not in the premises.
        let (Some(forward_fact), Some(backward_fact)) =
            (entry.forward_fact(&var), entry.backward_fact(&var))
        else {
            return;
        };
        let step = Fraction::from_int(entry.step);
        let mut forward = Summary {
            fact: forward_fact,
            premises: vec![entry.definition.0.clone()],
            support: Vec::new(),
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()]))),
        };
        let mut backward = Summary {
            fact: backward_fact,
            premises: vec![entry.definition.1.clone()],
            support: Vec::new(),
            derivation: ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one()]))),
        };
        if let Some((parent_forward, parent_backward)) = inherited {
            forward.support = vec![parent_forward];
            forward.derivation =
                ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one(), step])));
            backward.support = vec![parent_backward];
            backward.derivation =
                ProofCert::FarkasLia(LiaTree::Leaf(Farkas::plain(vec![Fraction::one(), step])));
        }
        let forward_index = self.summary_table.len();
        self.summary_table.push(std::rc::Rc::new(forward));
        let backward_index = self.summary_table.len();
        self.summary_table.push(std::rc::Rc::new(backward));
        entry.summaries = (forward_index, backward_index);
        self.spine.insert(var, entry);
    }

    /// The function's summary table, of which `len` entries are visible to the
    /// obligation being stated.
    ///
    /// The table is shared, not copied: publishing an immutable snapshot instead
    /// copied the whole prefix into almost every obligation, because the table
    /// grows by a couple of entries per statement and so is rarely at a power of
    /// two — the last quadratic term of the attachment (D-72). `len` travels on
    /// the goal as `summary_len`, which is what bounds what it may cite.
    fn summary_pool(&self, _len: usize) -> SummaryPool {
        std::rc::Rc::clone(&self.summary_table)
    }

    fn normalize_contract_expr_versioned(&self, e: &Expr) -> Option<Expr> {
        let defs = self.contract_defs.clone();
        let mut inline = |block: &Block| self.inline_contract_block_versioned(block);
        normalize_contract_expr(e, &defs, &mut BTreeSet::new(), 64, &mut inline)
    }

    /// Keep entry-value facts available when a branch introduces the first
    /// fresh identity for an entry parameter.  The other arm may still use
    /// the source name for its current value, so add renamed copies rather
    /// than replacing the arm's current facts.  Current-value definitions
    /// are deliberately not included: they are intersected separately.
    fn preserve_entry_facts_for_join(
        &self,
        saved_hyps: &[LinExpr],
        saved_ranges: &BTreeMap<String, VarRange>,
        saved_quantified_requires: &[Expr],
        saved_entry_ghost: &BTreeMap<String, String>,
        contexts: &mut [ContractJoinContext],
    ) {
        let replacements: BTreeMap<String, String> = self
            .entry_ghost
            .iter()
            .filter(|(name, old)| saved_entry_ghost.get(*name) != Some(*old))
            .map(|(name, old)| (name.clone(), old.clone()))
            .collect();
        if replacements.is_empty() {
            return;
        }
        let expr_replacements: BTreeMap<String, Expr> = replacements
            .iter()
            .map(|(name, old)| (name.clone(), contract_path(old.clone(), Span::dummy())))
            .collect();
        for context in contexts {
            let mut entry_hyps = saved_hyps.to_vec();
            let mut entry_ranges = saved_ranges.clone();
            for (name, old) in &replacements {
                entry_hyps = entry_hyps
                    .iter()
                    .map(|hyp| rename_ghost_expr(hyp, name, old))
                    .collect();
                entry_ranges = entry_ranges
                    .into_iter()
                    .map(|(key, range)| (rename_ghost_symbol(&key, name, old), range))
                    .collect();
            }
            for hyp in entry_hyps {
                if !context.0.contains(&hyp) {
                    context.0.push(hyp);
                }
            }
            for (key, range) in entry_ranges {
                context.1.entry(key).or_insert(range);
            }
            let entry_quantified: Vec<Expr> = saved_quantified_requires
                .iter()
                .map(|expr| subst(expr, &expr_replacements))
                .collect();
            for expr in entry_quantified {
                if !context.3.iter().any(|old| same_contract_expr(old, &expr)) {
                    context.3.push(expr);
                }
            }
        }
    }

    /// Inline a pure contract branch without capturing an older binding when
    /// a later `let` shadows it.  The shadowing sites are the same ones used by
    /// ordinary ghost-fact retirement, so entry parameters and their `#shadow`
    /// names continue to denote the same values.
    fn inline_contract_block_versioned(&self, block: &Block) -> Option<Expr> {
        let mut current = BTreeMap::new();
        for (name, old) in &self.entry_ghost {
            current.insert(name.clone(), contract_path(old.clone(), block.span));
        }
        let mut defs = BTreeMap::new();
        for stmt in &block.stmts {
            let Stmt::Let { pattern, value, .. } = stmt else {
                return None;
            };
            let name = match pattern {
                Pattern::Bind(id) | Pattern::Own(id) | Pattern::Ref(id) => id,
                _ => return None,
            };
            let mut value = subst(value, &current);
            let shadow_key = (name.name.clone(), name.span.start);
            if let Some(old) = self.shadow_names.get(&shadow_key) {
                let old_current = current
                    .get(&name.name)
                    .cloned()
                    .unwrap_or_else(|| contract_path(name.name.clone(), name.span));
                let old_current_name = contract_path_name(&old_current)?;
                let replacement = BTreeMap::from([(
                    old_current_name.clone(),
                    contract_path(old.clone(), name.span),
                )]);
                value = subst(&value, &replacement);
                defs = defs
                    .into_iter()
                    .map(|(key, value)| {
                        let key = if key == old_current_name {
                            old.clone()
                        } else {
                            key
                        };
                        (key, subst(&value, &replacement))
                    })
                    .collect();
                for current_value in current.values_mut() {
                    *current_value = subst(current_value, &replacement);
                }
            }
            defs.insert(name.name.clone(), value);
            current.insert(
                name.name.clone(),
                contract_path(name.name.clone(), name.span),
            );
        }
        let tail = subst(block.tail.as_deref()?, &current);
        expand_contract_defs(&tail, &defs, 64)
    }

    fn emit_contract_goal(
        &mut self,
        conclusion: LinExpr,
        axioms: &[LinExpr],
        conditions: &[Expr],
        span: Span,
        statement: &str,
        tactic: &str,
    ) -> bool {
        let Some(guards) = self.contract_guard_cases(conditions) else {
            return false;
        };
        for guard in guards {
            let mut extra = axioms.to_vec();
            extra.extend(guard);
            let goal = self.make_goal(conclusion.clone(), &extra, statement);
            self.obligation(ObligationKind::Contract, goal, span, tactic, None);
        }
        true
    }

    fn emit_product_goal(
        &mut self,
        product: ProductGoal,
        axioms: &[LinExpr],
        conditions: &[Expr],
        span: Span,
        statement: &str,
        _tactic: &str,
    ) -> bool {
        let Some(guards) = self.contract_guard_cases(conditions) else {
            return false;
        };
        for guard in guards {
            let mut extra = axioms.to_vec();
            extra.extend(guard);
            let goal = self.make_product_goal(product.clone(), &extra, statement);
            self.obligation(ObligationKind::Contract, goal, span, "cong", None);
        }
        true
    }

    fn emit_constraint_goals(
        &mut self,
        constraints: Vec<ContractConstraint>,
        axioms: &[LinExpr],
        span: Span,
        statement: &str,
        tactic: &str,
    ) {
        for constraint in constraints {
            let (goal, tactic) = match constraint {
                ContractConstraint::Linear(constraint) => {
                    (self.make_goal(constraint, axioms, statement), tactic)
                }
                ContractConstraint::Product(product) => {
                    (self.make_product_goal(product, axioms, statement), "cong")
                }
            };
            self.obligation(ObligationKind::Contract, goal, span, tactic, None);
        }
    }

    /// Instantiate a universal quantifier with a fresh ghost variable.  LIA
    /// goals are universally quantified over their free variables, so this is
    /// a proof of the body for an arbitrary element, not an existential witness.
    /// Existential positive goals are deliberately left unsupported.
    fn instantiate_contract_quantifier(
        &mut self,
        params: &[lattice_ast::surface::Param],
        body: &Expr,
    ) -> Option<(Expr, Vec<Expr>)> {
        let mut map = BTreeMap::new();
        let mut conditions = Vec::new();
        for param in params {
            let ParamKind::Named { name, .. } = &param.kind else {
                return None;
            };
            let fresh = format!("#qc{}", self.next_quantifier);
            self.next_quantifier += 1;
            let fresh_expr = contract_path(fresh.clone(), body.span);
            conditions.extend(quantified_param_range_conditions(
                param,
                &fresh_expr,
                &map,
                body.span,
            )?);
            map.insert(name.name.clone(), fresh_expr);
        }
        Some((subst(body, &map), conditions))
    }

    /// Recognize a source-level enum constructor in a contract.  Keeping this
    /// syntactic (rather than guessing from a printed `#expr`) lets equality of
    /// two constructors reduce to their tags and payloads without inventing a
    /// numeric representation for an enum.
    fn contract_variant_parts(&self, e: &Expr) -> Option<(String, String, Vec<Expr>)> {
        let (path, args) = match &e.kind {
            ExprKind::Path { path, args } if args.is_empty() => (path, Vec::new()),
            ExprKind::Call { callee, args } => {
                let ExprKind::Path {
                    path,
                    args: type_args,
                } = &callee.kind
                else {
                    return None;
                };
                if !type_args.is_empty() {
                    return None;
                }
                (path, args.clone())
            }
            _ => return None,
        };
        if path.segments.len() == 1 && self.lookup(&path.segments[0].name).is_some() {
            return None;
        }
        let (en, vn) = self.variant_of(path)?;
        Some((en, vn, args))
    }

    /// Rewrite constructor equalities in a contract condition without giving
    /// enums a fictitious integer representation.  Non-constructor atoms are
    /// retained so the ordinary linear-fragment check can reject them.
    fn simplify_contract_constructors(&self, e: &Expr) -> Expr {
        match &e.kind {
            ExprKind::Binary {
                op: op @ (BinOp::Eq | BinOp::Ne),
                lhs,
                rhs,
            } => {
                if let (Some(left), Some(right)) = (
                    self.contract_variant_parts(lhs),
                    self.contract_variant_parts(rhs),
                ) {
                    if left.0 == right.0 {
                        if left.1 != right.1 {
                            return Expr::new(ExprKind::Lit(Lit::Bool(*op == BinOp::Ne)), e.span);
                        }
                        if left.2.len() != right.2.len() {
                            return e.clone();
                        }
                        let mut equality = if left.2.is_empty() {
                            Expr::new(ExprKind::Lit(Lit::Bool(true)), e.span)
                        } else {
                            let mut parts = left.2.iter().zip(right.2.iter()).map(|(a, b)| {
                                let a = self.simplify_contract_constructors(a);
                                let b = self.simplify_contract_constructors(b);
                                contract_cmp(BinOp::Eq, &a, &b, e.span)
                            });
                            let Some(mut equality) = parts.next() else {
                                return e.clone();
                            };
                            for part in parts {
                                equality = Expr::new(
                                    ExprKind::Binary {
                                        op: BinOp::And,
                                        lhs: Box::new(equality),
                                        rhs: Box::new(part),
                                    },
                                    e.span,
                                );
                            }
                            equality
                        };
                        if *op == BinOp::Ne {
                            equality = contract_not(&equality);
                        }
                        return equality;
                    }
                }
                let mut out = e.clone();
                if let ExprKind::Binary { lhs, rhs, .. } = &mut out.kind {
                    **lhs = self.simplify_contract_constructors(lhs);
                    **rhs = self.simplify_contract_constructors(rhs);
                }
                out
            }
            ExprKind::Binary { .. } => {
                let mut out = e.clone();
                if let ExprKind::Binary { lhs, rhs, .. } = &mut out.kind {
                    **lhs = self.simplify_contract_constructors(lhs);
                    **rhs = self.simplify_contract_constructors(rhs);
                }
                out
            }
            ExprKind::Unary { .. } => {
                let mut out = e.clone();
                if let ExprKind::Unary { expr, .. } = &mut out.kind {
                    **expr = self.simplify_contract_constructors(expr);
                }
                out
            }
            ExprKind::Implies { .. } => {
                let mut out = e.clone();
                if let ExprKind::Implies { lhs, rhs, .. } = &mut out.kind {
                    **lhs = self.simplify_contract_constructors(lhs);
                    **rhs = self.simplify_contract_constructors(rhs);
                }
                out
            }
            _ => e.clone(),
        }
    }

    fn contract_guard_cases(&self, conditions: &[Expr]) -> Option<Vec<Vec<LinExpr>>> {
        let simplified: Vec<Expr> = conditions
            .iter()
            .map(|condition| self.simplify_contract_constructors(condition))
            .collect();
        linear_guard_cases(&simplified)
    }

    /// Complete hypothesis sets for a contract leaf.  Entry `requires` and
    /// local branch guards are alternative cases, so keep their cartesian
    /// product rather than combining incompatible alternatives.
    fn contract_division_contexts(&self, conditions: &[Expr]) -> Option<Vec<Vec<LinExpr>>> {
        let guards = self.contract_guard_cases(conditions)?;
        let mut contexts = Vec::new();
        for required in &self.require_cases {
            for guard in &guards {
                let mut context = self.hyps.clone();
                context.extend(required.iter().cloned());
                context.extend(guard.iter().cloned());
                contexts.push(context);
            }
        }
        Some(contexts)
    }

    /// Prove a boolean contract expression by structural case splitting.  The
    /// transformations are equivalences, not assumptions:
    ///
    /// * `A || B` is proved by proving `B` under `!A`;
    /// * `A -> B` is proved by proving `B` under `A`;
    /// * `a != b` is `(a < b) || (a > b)` over the integers;
    /// * a positive `forall` introduces an arbitrary fresh element.
    ///
    /// Every leaf is still an ordinary linear obligation and is re-checked by
    /// the certificate checker.  Unsupported leaves make the whole clause fail.
    fn prove_contract_expr(
        &mut self,
        e: &Expr,
        positive: bool,
        conditions: &[Expr],
        span: Span,
        statement: &str,
        tactic: &str,
    ) -> bool {
        if self.proof_depth == 0 {
            // A return path has one hypothesis/range/require-case context.
            // Give that context a new generation, rather than putting all of
            // its (potentially large) contents in every recursive cache key.
            self.proof_context = self.proof_context.wrapping_add(1);
            self.proof_memo.clear();
        }
        self.proof_depth += 1;
        // `expr_text` is deliberately lossy for diagnostics (for example it
        // renders both safe and unsafe blocks identically).  A proof cache key
        // must instead distinguish the complete syntax tree, the proof
        // context, and the obligation being emitted.  Spans already occur in
        // the structural expression key; no separate span-sensitive guard key
        // is needed.
        let key = format!(
            "{:?}|{}|{:?}|{}|{}|{}|{}",
            e, positive, conditions, span.start, statement, tactic, self.proof_context
        );
        let cached = match self.proof_memo.get(&key) {
            Some(Some(result)) => Some(*result),
            Some(None) => Some(false),
            None => None,
        };
        if let Some(result) = cached {
            self.proof_depth -= 1;
            return result;
        }
        self.proof_memo.insert(key.clone(), None);
        let result =
            self.prove_contract_expr_uncached(e, positive, conditions, span, statement, tactic);
        self.proof_depth -= 1;
        self.proof_memo.insert(key, Some(result));
        result
    }

    /// Prove a bounded universal index case split for literal static arrays.
    /// The negative and out-of-range branches retain their guards; valid
    /// positions are substituted and normalized to their actual bytes.  The
    /// bound is deliberately small: an unbounded or large array remains
    /// outside this proof fragment instead of causing unbounded expansion.
    fn prove_static_index_cases(
        &mut self,
        e: &Expr,
        positive: bool,
        conditions: &[Expr],
        span: Span,
        statement: &str,
        tactic: &str,
    ) -> Option<bool> {
        let mut reads = Vec::new();
        collect_fresh_index_reads(e, &mut reads);
        for read in reads {
            let Some((recv, name)) = fresh_index_read(&read) else {
                continue;
            };
            let Some(bytes) = static_array_bytes(&recv) else {
                continue;
            };
            if bytes.len() > 8
                || conditions.iter().any(|condition| {
                    has_index_bound_guard(condition, &name, BinOp::Lt, 0)
                        || has_index_bound_guard(condition, &name, BinOp::Ge, bytes.len() as i128)
                })
            {
                continue;
            }
            let index = contract_path(name.clone(), span);
            let len = bytes.len() as i128;

            // An integer index is negative, one of the valid positions, or
            // at least the array length.  Nat's non-negativity guard makes
            // the first branch vacuous, but retaining it also makes the split
            // valid for a signed index and fail closed if it is not vacuous.
            let negative = contract_cmp(BinOp::Lt, &index, &quantified_int(0, span), span);
            let mut negative_conditions = conditions.to_vec();
            negative_conditions.push(negative);
            if !self.prove_contract_expr(e, positive, &negative_conditions, span, statement, tactic)
            {
                return Some(false);
            }

            for value in 0..bytes.len() {
                let value = quantified_int(value as i128, span);
                let replacement = BTreeMap::from([(name.clone(), value.clone())]);
                let next = subst(e, &replacement);
                let next_conditions: Vec<Expr> = conditions
                    .iter()
                    .map(|condition| subst(condition, &replacement))
                    .collect();
                let Some(next) = self.normalize_contract_expr_versioned(&next) else {
                    return Some(false);
                };
                if !self.prove_contract_expr(
                    &next,
                    positive,
                    &next_conditions,
                    span,
                    statement,
                    tactic,
                ) {
                    return Some(false);
                }
            }

            let outside = contract_cmp(BinOp::Ge, &index, &quantified_int(len, span), span);
            let mut outside_conditions = conditions.to_vec();
            outside_conditions.push(outside);
            return Some(self.prove_contract_expr(
                e,
                positive,
                &outside_conditions,
                span,
                statement,
                tactic,
            ));
        }
        None
    }

    fn prove_contract_expr_uncached(
        &mut self,
        e: &Expr,
        positive: bool,
        conditions: &[Expr],
        span: Span,
        statement: &str,
        tactic: &str,
    ) -> bool {
        // Keep constructor equalities in path guards in the same structural
        // form as the goal.  Besides making the guards solvable, this lets
        // `rewrite_contract_equalities` use `mid == k` for congruence.
        let simplified_conditions: Vec<Expr> = conditions
            .iter()
            .map(|condition| self.simplify_contract_constructors(condition))
            .collect();
        let conditions = simplified_conditions.as_slice();
        if conditions_contradictory(conditions) {
            return true;
        }
        // Instantiate a quantifier before looking for value-form `if`s in its
        // body.  Otherwise branch guards mention the source binder (for
        // example `k`) while the instantiated body mentions `#qcN`.
        if let ExprKind::Quantified {
            forall,
            params,
            body,
        } = &e.kind
        {
            let universal = (*forall && positive) || (!*forall && !positive);
            if !universal {
                return false;
            }
            let Some((body, mut next)) = self.instantiate_contract_quantifier(params, body) else {
                return false;
            };
            next.extend_from_slice(conditions);
            return self.prove_contract_expr(&body, positive, &next, span, statement, tactic);
        }
        // A local static-array binding is a pure definition even though it is
        // not a linear scalar.  Normalize it before looking for reads, but
        // only recurse when this actually exposes a static-array read; ordinary
        // indexed contracts retain their existing proof path.
        if contains_index_expr(e) {
            if let Some(normalized) = self.normalize_contract_expr_versioned(e) {
                if normalized != *e
                    && (contains_static_array_read(e) || contains_static_array_read(&normalized))
                {
                    return self.prove_contract_expr(
                        &normalized,
                        positive,
                        conditions,
                        span,
                        statement,
                        tactic,
                    );
                }
            }
        }
        // Constructor equality is structural.  In particular, after a fold
        // `done Some(mid)` is substituted into `ans == Some(k)`, this becomes
        // `mid == k`; treating the constructor as an uninterpreted atom would
        // make the otherwise valid postcondition unprovable.
        if let ExprKind::Binary {
            op: op @ (BinOp::Eq | BinOp::Ne),
            lhs,
            rhs,
        } = &e.kind
        {
            if let (Some(left), Some(right)) = (
                self.contract_variant_parts(lhs),
                self.contract_variant_parts(rhs),
            ) {
                if left.0 != right.0 {
                    return false;
                }
                if left.1 != right.1 {
                    let value = *op == BinOp::Ne;
                    let literal = Expr::new(ExprKind::Lit(Lit::Bool(value)), e.span);
                    return self.prove_contract_expr(
                        &literal, positive, conditions, span, statement, tactic,
                    );
                }
                if left.2.len() != right.2.len() {
                    return false;
                }
                let mut equality = if left.2.is_empty() {
                    Expr::new(ExprKind::Lit(Lit::Bool(true)), e.span)
                } else {
                    let mut parts = left
                        .2
                        .iter()
                        .zip(right.2.iter())
                        .map(|(a, b)| contract_cmp(BinOp::Eq, a, b, e.span));
                    let Some(mut equality) = parts.next() else {
                        return false;
                    };
                    for part in parts {
                        equality = Expr::new(
                            ExprKind::Binary {
                                op: BinOp::And,
                                lhs: Box::new(equality),
                                rhs: Box::new(part),
                            },
                            e.span,
                        );
                    }
                    equality
                };
                if *op == BinOp::Ne {
                    equality = contract_not(&equality);
                }
                return self
                    .prove_contract_expr(&equality, positive, conditions, span, statement, tactic);
            }
        }
        // A literal outer branch needs no case split at all.  Besides being
        // cheaper, this avoids manufacturing an impossible guard and asking
        // the arithmetic solver to discharge a vacuous branch.
        if let ExprKind::If {
            cond,
            then_block,
            else_block,
        } = &e.kind
        {
            if let ExprKind::Lit(Lit::Bool(value)) = cond.kind {
                let selected = if value {
                    Some(Expr {
                        kind: ExprKind::Block(then_block.clone()),
                        span: then_block.span,
                    })
                } else {
                    else_block.as_deref().cloned()
                };
                let Some(selected) = selected else {
                    return false;
                };
                let selected = match selected.kind {
                    ExprKind::Block(block) => {
                        let Some(expr) = self.inline_contract_block_versioned(&block) else {
                            return false;
                        };
                        expr
                    }
                    _ => selected,
                };
                let Some(selected) = self.normalize_contract_expr_versioned(&selected) else {
                    return false;
                };
                return self
                    .prove_contract_expr(&selected, positive, conditions, span, statement, tactic);
            }
        }
        // Split a value-form `if` anywhere in the goal, not only when it is
        // the outermost node.  Both resulting goals carry the same guard, so
        // repeated copies cannot independently choose incompatible branches.
        let split = {
            let mut inline = |block: &Block| self.inline_contract_block_versioned(block);
            let then_branch = expand_one_contract_branch(e, true, &mut inline);
            let else_branch = expand_one_contract_branch(e, false, &mut inline);
            match (then_branch, else_branch) {
                (Some(then_branch), Some(else_branch)) => Some((then_branch, else_branch)),
                _ => None,
            }
        };
        if let Some(((then_expr, then_guard), (else_expr, else_guard))) = split {
            let Some(then_expr) = self.normalize_contract_expr_versioned(&then_expr) else {
                return false;
            };
            let Some(else_expr) = self.normalize_contract_expr_versioned(&else_expr) else {
                return false;
            };
            // `if c { a } else { a }` is just `a`; do not create two proof
            // trees for an identical read-over-write residual.
            if then_expr == else_expr {
                return self.prove_contract_expr(
                    &then_expr, positive, conditions, span, statement, tactic,
                );
            }
            let mut then_conditions = conditions.to_vec();
            then_conditions.push(then_guard);
            let mut else_conditions = conditions.to_vec();
            else_conditions.push(else_guard);
            let then_ok = self.prove_contract_expr(
                &then_expr,
                positive,
                &then_conditions,
                span,
                statement,
                tactic,
            );
            let else_ok = self.prove_contract_expr(
                &else_expr,
                positive,
                &else_conditions,
                span,
                statement,
                tactic,
            );
            return then_ok && else_ok;
        }
        match &e.kind {
            ExprKind::Lit(Lit::Bool(value)) => {
                if *value == positive {
                    return true;
                }
                return self.emit_contract_goal(
                    LinExpr::constant(1),
                    &[],
                    conditions,
                    span,
                    statement,
                    tactic,
                );
            }
            ExprKind::Unary {
                op: UnOp::Not,
                expr,
            } => {
                return self
                    .prove_contract_expr(expr, !positive, conditions, span, statement, tactic);
            }
            ExprKind::Block(block) => {
                // Parentheses and pure `let` chains are represented as blocks
                // in the surface AST.  Inline only the same pure forms accepted
                // by the branch inliner; unsafe/effectful blocks stay rejected.
                let Some(expr) = self.inline_contract_block_versioned(block) else {
                    return false;
                };
                let Some(expr) = self.normalize_contract_expr_versioned(&expr) else {
                    return false;
                };
                return self
                    .prove_contract_expr(&expr, positive, conditions, span, statement, tactic);
            }
            ExprKind::Binary { op, lhs, rhs } => match op {
                BinOp::And => {
                    if positive {
                        let left = self
                            .prove_contract_expr(lhs, true, conditions, span, statement, tactic);
                        let right = self
                            .prove_contract_expr(rhs, true, conditions, span, statement, tactic);
                        return left && right;
                    }
                    // !(A && B) = !A || !B.
                    let mut next = conditions.to_vec();
                    next.push((**lhs).clone());
                    return self.prove_contract_expr(rhs, false, &next, span, statement, tactic);
                }
                BinOp::Or => {
                    if positive {
                        // A || B, with the A-true case already discharged.
                        let mut next = conditions.to_vec();
                        next.push(contract_not(lhs));
                        return self.prove_contract_expr(rhs, true, &next, span, statement, tactic);
                    }
                    let left =
                        self.prove_contract_expr(lhs, false, conditions, span, statement, tactic);
                    let right =
                        self.prove_contract_expr(rhs, false, conditions, span, statement, tactic);
                    return left && right;
                }
                BinOp::Eq | BinOp::Ne => {
                    let prove_inequality =
                        matches!((op, positive), (BinOp::Eq, false) | (BinOp::Ne, true));
                    if prove_inequality {
                        // a != b = (a < b) || (a > b).  Prove the second
                        // disjunct under the negation of the first; the first
                        // disjunct already proves the case a < b.
                        let lt = contract_cmp(BinOp::Lt, lhs, rhs, e.span);
                        let gt = contract_cmp(BinOp::Gt, lhs, rhs, e.span);
                        let mut next = conditions.to_vec();
                        next.push(contract_not(&lt));
                        return self.prove_contract_expr(&gt, true, &next, span, statement, tactic);
                    }
                    if *op == BinOp::Ne {
                        // The remaining case is !(a != b), i.e. a == b.
                        let equality = contract_cmp(BinOp::Eq, lhs, rhs, e.span);
                        return self.prove_contract_expr(
                            &equality, true, conditions, span, statement, tactic,
                        );
                    }
                }
                _ => {}
            },
            ExprKind::Implies { lhs, rhs, iff } => {
                if *iff {
                    if positive {
                        // A <-> B is (A -> B) && (B -> A).  Each implication
                        // is proved in the case where its antecedent holds.
                        let mut forward_conditions = conditions.to_vec();
                        forward_conditions.push((**lhs).clone());
                        let forward = self.prove_contract_expr(
                            rhs,
                            true,
                            &forward_conditions,
                            span,
                            statement,
                            tactic,
                        );
                        let mut backward_conditions = conditions.to_vec();
                        backward_conditions.push((**rhs).clone());
                        let backward = self.prove_contract_expr(
                            lhs,
                            true,
                            &backward_conditions,
                            span,
                            statement,
                            tactic,
                        );
                        return forward && backward;
                    }
                    // !(A <-> B) = (A && !B) || (!A && B).  Keeping this as
                    // a positive XOR is important: proving !A under !B alone
                    // would not prove the negated equivalence.
                    let left = Expr::new(
                        ExprKind::Binary {
                            op: BinOp::And,
                            lhs: lhs.clone(),
                            rhs: Box::new(contract_not(rhs)),
                        },
                        e.span,
                    );
                    let right = Expr::new(
                        ExprKind::Binary {
                            op: BinOp::And,
                            lhs: Box::new(contract_not(lhs)),
                            rhs: rhs.clone(),
                        },
                        e.span,
                    );
                    let xor = Expr::new(
                        ExprKind::Binary {
                            op: BinOp::Or,
                            lhs: Box::new(left),
                            rhs: Box::new(right),
                        },
                        e.span,
                    );
                    return self
                        .prove_contract_expr(&xor, true, conditions, span, statement, tactic);
                }
                if positive {
                    let mut next = conditions.to_vec();
                    next.push((**lhs).clone());
                    return self.prove_contract_expr(rhs, true, &next, span, statement, tactic);
                }
                // !(A -> B) = A && !B.
                let left = self.prove_contract_expr(lhs, true, conditions, span, statement, tactic);
                let right =
                    self.prove_contract_expr(rhs, false, conditions, span, statement, tactic);
                return left && right;
            }
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => {
                let Some(then_expr) = self.inline_contract_block_versioned(then_block) else {
                    return false;
                };
                let Some(then_expr) = self.normalize_contract_expr_versioned(&then_expr) else {
                    return false;
                };
                let Some(else_expr) = (match else_block.as_deref() {
                    Some(Expr {
                        kind: ExprKind::Block(block),
                        ..
                    }) => self.inline_contract_block_versioned(block),
                    Some(other) => Some(other.clone()),
                    None => None,
                }) else {
                    return false;
                };
                let Some(else_expr) = self.normalize_contract_expr_versioned(&else_expr) else {
                    return false;
                };
                let mut then_conditions = conditions.to_vec();
                then_conditions.push((**cond).clone());
                let mut else_conditions = conditions.to_vec();
                else_conditions.push(contract_not(cond));
                let then_ok = self.prove_contract_expr(
                    &then_expr,
                    positive,
                    &then_conditions,
                    span,
                    statement,
                    tactic,
                );
                let else_ok = self.prove_contract_expr(
                    &else_expr,
                    positive,
                    &else_conditions,
                    span,
                    statement,
                    tactic,
                );
                return then_ok && else_ok;
            }
            _ => {}
        }
        if let Some(result) =
            self.prove_static_index_cases(e, positive, conditions, span, statement, tactic)
        {
            return result;
        }
        // Two independent fresh indices may be equal in a solver
        // counterexample.  Without congruence, reads at those indices are
        // unrelated atoms and can produce a spurious counterexample (or hide a
        // real one).  Split only the bounded, same-array/two-fresh-index case;
        // the equal branch carries both the index and read equalities, while
        // the unequal branch carries just the index disequality.  The empty
        // block guards keep these facts intact through equality rewriting.
        let mut reads = Vec::new();
        collect_fresh_index_reads(e, &mut reads);
        let fresh: BTreeSet<String> = reads
            .iter()
            .filter_map(|read| fresh_index_read(read).map(|(_, name)| name))
            .collect();
        if fresh.len() == 2 {
            let (a, b) = {
                let mut names = fresh.into_iter();
                (names.next().unwrap(), names.next().unwrap())
            };
            if !conditions
                .iter()
                .any(|condition| has_path_equality_guard(condition, &a, &b))
            {
                let index_equality = contract_cmp(
                    BinOp::Eq,
                    &contract_path(a.clone(), span),
                    &contract_path(b.clone(), span),
                    span,
                );
                let mut equal_conditions = conditions.to_vec();
                equal_conditions.push(contract_guard_block(index_equality.clone()));
                let mut read_equalities = 0;
                for left in &reads {
                    let Some((left_recv, left_index)) = fresh_index_read(left) else {
                        continue;
                    };
                    if left_index != a {
                        continue;
                    }
                    for right in &reads {
                        let Some((right_recv, right_index)) = fresh_index_read(right) else {
                            continue;
                        };
                        if right_index != b || left_recv != right_recv {
                            continue;
                        }
                        let read_equality = contract_cmp(BinOp::Eq, left, right, span);
                        if !equal_conditions
                            .iter()
                            .any(|condition| expr_text(condition) == expr_text(&read_equality))
                        {
                            equal_conditions.push(read_equality);
                            read_equalities += 1;
                        }
                    }
                }
                if read_equalities > 0 {
                    let equal = self.prove_contract_expr(
                        e,
                        positive,
                        &equal_conditions,
                        span,
                        statement,
                        tactic,
                    );
                    let mut different_conditions = conditions.to_vec();
                    different_conditions.push(contract_guard_block(contract_not(&index_equality)));
                    let different = self.prove_contract_expr(
                        e,
                        positive,
                        &different_conditions,
                        span,
                        statement,
                        tactic,
                    );
                    return equal && different;
                }
            }
        }
        let rewritten = rewrite_contract_equalities(e, conditions);
        let rewritten_conditions: Vec<Expr> = conditions
            .iter()
            .map(|condition| rewrite_contract_equalities(condition, conditions))
            .collect();
        let conditions = rewritten_conditions.as_slice();
        let Some(contexts) = self.contract_division_contexts(conditions) else {
            return false;
        };
        let Some((constraints, axioms)) =
            constraint_goals_of_div_with_contexts(&rewritten, positive, &contexts)
        else {
            return false;
        };
        for constraint in constraints {
            let emitted = match constraint {
                ContractConstraint::Linear(constraint) => self
                    .emit_contract_goal(constraint, &axioms, conditions, span, statement, tactic),
                ContractConstraint::Product(product) => {
                    self.emit_product_goal(product, &axioms, conditions, span, statement, tactic)
                }
            };
            if !emitted {
                return false;
            }
        }
        true
    }

    /// Instantiate `ensures` at one actual function exit.  A named result is
    /// substituted with the expression returned on this path; checking the
    /// clause once after the whole body would incorrectly mix different return
    /// paths and would also leave `ret` as an unrelated ghost variable.
    fn check_return_ensures(&mut self, values: &[Expr], span: Span) {
        let ensures = self.fn_ensures.clone();
        if ensures.is_empty() {
            return;
        }
        // The clause names `ret`, and the value substituted for it is the
        // returned expression as written. If that expression is an integer
        // constant, its *value* has to stand there, or the obligation talks about
        // a symbol nothing constrains (D-74).
        let substituted: Vec<Expr> = values
            .iter()
            .map(|value| {
                const_substituted(value, self.table, &self.module, &self.entry_names)
                    .unwrap_or_else(|| value.clone())
            })
            .collect();
        let values = substituted.as_slice();
        // A proof state is only comparable within the same return-path
        // context.  In particular, do not reuse a proof from an earlier exit
        // whose hypotheses or returned values were different.
        self.proof_memo.clear();
        let names = self.fn_return_names.clone();
        let whole_result = if values.len() == 1 {
            Some(values[0].clone())
        } else if names.len() > 1 && values.len() == names.len() {
            Some(Expr::new(ExprKind::Tuple(values.to_vec()), span))
        } else {
            None
        };
        let values = return_value_exprs(values, names.len());
        let mut map = BTreeMap::new();
        for (name, value) in names.iter().zip(values.iter()) {
            if let Some(name) = name {
                map.insert(name.clone(), value.clone());
            }
        }
        // `ret` denotes the whole result even when the return type is an
        // unnamed tuple.  Component names, when present, are installed above;
        // this alias is what makes `ret.0`/`ret.1` meaningful there.
        if let Some(whole_result) = whole_result {
            map.entry("ret".to_string()).or_insert(whole_result);
        }
        for ens in ensures {
            let instantiated = subst(&ens, &map);
            let statement = format!("ensures of {}: {}", self.fn_name, expr_text(&instantiated));
            let Some(instantiated) = self.normalize_contract_expr_versioned(&instantiated) else {
                self.reject_unsupported_contract(
                    span,
                    format!("ensures: {}", expr_text(&instantiated)),
                );
                continue;
            };
            if !self.prove_contract_expr(&instantiated, true, &[], span, &statement, "auto") {
                self.reject_unsupported_contract(
                    span,
                    format!("ensures: {}", expr_text(&instantiated)),
                );
            }
        }
    }

    /// Retire the ghost identity of a binding that is about to be shadowed.
    /// The old facts remain available to the initializer under a fresh name,
    /// but can no longer be confused with facts about the new binding.
    fn retire_value_facts(&mut self, name: &str, span: Span) -> String {
        self.retire_value_facts_inner(name, span, true, true)
    }

    fn retire_value_facts_inner(
        &mut self,
        name: &str,
        span: Span,
        version_fold_specs: bool,
        record_shadow: bool,
    ) -> String {
        let old = format!("#shadow{}", self.next_shadow);
        self.next_shadow += 1;
        if record_shadow {
            self.shadow_names
                .insert((name.to_string(), span.start), old.clone());
        }
        let replacement = BTreeMap::from([(
            name.to_string(),
            Expr::new(
                ExprKind::Path {
                    path: Path::single(Ident::new(old.clone(), span)),
                    args: Vec::new(),
                },
                span,
            ),
        )]);
        if record_shadow {
            self.shadow_contract_defs
                .insert((name.to_string(), span.start), self.contract_defs.clone());
        }
        self.contract_defs = std::mem::take(&mut self.contract_defs)
            .into_iter()
            .map(|(key, value)| {
                let key = if key == name { old.clone() } else { key };
                (key, subst(&value, &replacement))
            })
            .collect();
        // Fold clauses are declared outside the body's local scope.  Keep
        // their source expressions attached to the binding they denoted when
        // a body `let` shadows that name.  Slot and let *keys* stay source
        // names: a later definition must replace the current let, while the
        // old ghost identity remains available in the clause itself.
        if version_fold_specs {
            for spec in &mut self.fold_specs {
                if let Some(inv) = &mut spec.inv {
                    *inv = subst(inv, &replacement);
                }
                if let Some((measure, _)) = &mut spec.meas {
                    *measure = subst(measure, &replacement);
                }
                for (_, value, _) in &mut spec.lets {
                    *value = subst(value, &replacement);
                }
                for value in spec.step.values_mut() {
                    *value = subst(value, &replacement);
                }
                for update in &mut spec.updates {
                    update.value = subst(&update.value, &replacement);
                }
            }
        }
        // Clauses and candidates are source expressions, not linear
        // hypotheses.  They must be versioned too: otherwise a quantified
        // `requires ... a[i] ...` silently starts denoting the new binding
        // after `let a = ...`.  `subst` respects quantifier binders.
        self.quantified_requires = std::mem::take(&mut self.quantified_requires)
            .into_iter()
            .map(|expr| subst(&expr, &replacement))
            .collect();
        self.loop_invariants = std::mem::take(&mut self.loop_invariants)
            .into_iter()
            .map(|expr| subst(&expr, &replacement))
            .collect();
        self.quantifier_candidates = std::mem::take(&mut self.quantifier_candidates)
            .into_iter()
            .map(|expr| subst(&expr, &replacement))
            .collect();
        for (left, right) in self.comparison_sources.values_mut() {
            *left = subst(left, &replacement);
            *right = subst(right, &replacement);
        }
        for ensures in &mut self.fn_ensures {
            *ensures = subst(ensures, &replacement);
        }
        let taken = std::mem::take(&mut self.hyps).to_vec();
        self.hyps = taken
            .into_iter()
            .map(|h| rename_ghost_expr(&h, name, &old))
            .collect();
        self.require_cases = std::mem::take(&mut self.require_cases)
            .into_iter()
            .map(|case| {
                case.into_iter()
                    .map(|h| rename_ghost_expr(&h, name, &old))
                    .collect()
            })
            .collect();
        self.ranges = std::mem::take(&mut self.ranges)
            .into_iter()
            .map(|(key, range)| (rename_ghost_symbol(&key, name, &old), range))
            .collect();
        if record_shadow {
            self.rebound_ghost.insert(name.to_string(), old.clone());
        }
        if self.entry_names.contains(name) {
            let contract_name = self
                .entry_ghost
                .entry(name.to_string())
                .or_insert_with(|| old.clone())
                .clone();
            let replacement = BTreeMap::from([(name.to_string(), contract_name)]);
            for ensures in &mut self.fn_ensures {
                *ensures = retired_value_expr(ensures, &replacement);
            }
        }
        old
    }

    fn function_contract_mentions(&self, name: &str) -> bool {
        let names = BTreeSet::from([name.to_string()]);
        self.quantified_requires
            .iter()
            .any(|expr| expr_mentions_any(expr, &names))
            || self
                .require_cases
                .iter()
                .flatten()
                .any(|hyp| hyp.coeffs.keys().any(|key| ghost_mentions(key, name)))
            || (self.entry_names.contains(name)
                && self
                    .fn_ensures
                    .iter()
                    .any(|expr| expr_mentions_any(expr, &names)))
    }

    fn loop_contract_mentions(&self, name: &str) -> bool {
        if self.fold_specs.is_empty() && self.loop_invariants.is_empty() {
            return false;
        }
        let names = BTreeSet::from([name.to_string()]);
        if self
            .loop_invariants
            .iter()
            .any(|expr| expr_mentions_any(expr, &names))
        {
            return true;
        }
        if self.fold_specs.iter().any(|spec| {
            spec.inv
                .as_ref()
                .is_some_and(|expr| expr_mentions_any(expr, &names))
                || spec
                    .meas
                    .as_ref()
                    .is_some_and(|(expr, _)| expr_mentions_any(expr, &names))
                || spec
                    .lets
                    .iter()
                    .any(|(_, expr, _)| expr_mentions_any(expr, &names))
                || spec
                    .step
                    .values()
                    .any(|expr| expr_mentions_any(expr, &names))
                || spec
                    .updates
                    .iter()
                    .any(|update| expr_mentions_any(&update.value, &names))
        }) {
            return true;
        }
        if !self.quantified_requires.is_empty() || !self.loop_invariants.is_empty() {
            if self
                .quantifier_candidates
                .iter()
                .any(|expr| expr_mentions_any(expr, &names))
            {
                return true;
            }
            if self.comparison_sources.values().any(|(left, right)| {
                expr_mentions_any(left, &names) || expr_mentions_any(right, &names)
            }) {
                return true;
            }
        }
        false
    }

    /// Drop facts about the old value of a binding before an assignment.  A
    /// hypothesis can mention a binding through a ghost expression (`#len`,
    /// `#field`, or `#mid`), so match names on token boundaries rather than
    /// relying only on the plain source name.
    fn invalidate_value_facts(&mut self, name: &str) {
        // Assignment invalidates the induction hypothesis on the current path
        // as well as the ordinary value facts.  `FoldSpec.inv` retains the
        // declared invariant for the later back-edge proof; it must not be
        // assumed again by `require_cases_for_goal` after the state changed.
        let fold_state = self.lookup(name).is_some_and(|binding| binding.is_state)
            && self
                .fold_specs
                .iter()
                .any(|spec| spec.kind == "fold" && spec.slots.iter().any(|slot| slot == name));
        if fold_state {
            let names = BTreeSet::from([name.to_string()]);
            self.loop_invariants
                .retain(|inv| !expr_mentions_any(inv, &names));
        }
        self.hyps.retain(|h| {
            !h.coeffs
                .keys()
                .any(|key| ghost_mentions(key, &ghost_name(name)))
        });
        self.ranges
            .retain(|key, _| !ghost_mentions(key, &ghost_name(name)));
        self.contract_defs.retain(|key, value| {
            key != name && !expr_mentions_any(value, &BTreeSet::from([name.to_string()]))
        });
    }

    /// Drop what an element store changes, and keep what it does not (D-98).
    ///
    /// `v[i] = e` rewrites one element inside the block: the handle is the same
    /// value, the capacity is the same and the *length* is untouched, so a fact
    /// about the length stays true — and it is exactly the fact that proves the
    /// next `v[j]`. Everything else phrased about the vector described the
    /// elements as they were before the store, so it goes.
    fn invalidate_element_facts(&mut self, name: &str) {
        let len = format!("#len({name})");
        let root = ghost_name(name);
        self.hyps.retain(|h| {
            !h.coeffs
                .keys()
                .any(|key| key != &len && ghost_mentions(key, &root))
        });
        self.ranges
            .retain(|key, _| key == &len || !ghost_mentions(key, &root));
        // A definition of the length is the same length; a definition phrased
        // over the old contents is not.
        self.contract_defs.retain(|key, value| {
            key != name && !expr_mentions_any(value, &BTreeSet::from([name.to_string()]))
        });
    }

    /// Record the numeric fields of a pure struct construction under the
    /// source-level field symbols used by later projections.
    fn record_struct_literal_facts(&mut self, name: &str, value: &Expr) {
        if let ExprKind::StructLit { fields, .. } = &value.kind {
            for field in fields {
                if let Some(lin) = lin_of(&field.value) {
                    self.add_ghost_eq(
                        LinExpr::var(format!("#field({name}, {})", field.name.name)),
                        lin,
                    );
                }
            }
        }
    }

    /// Record an assignment only when its value does not refer to the old
    /// binding.  For `x = x + 1`, using the same ghost name on both sides would
    /// assume `x = x + 1`; leaving the value unconstrained is sound, whereas
    /// that equality is not.  Pure source definitions are retained as well so
    /// aggregate reads can use the assigned value; ordinary invalidation and
    /// control-flow joins remove them when the value is not known on every
    /// path.  Derived facts for calls and slices are kept on `let` bindings,
    /// where the new name is distinct from its initializer.  Struct literals
    /// are also recorded field by field after invalidation.
    fn record_assignment_value_facts(&mut self, name: &str, value: &Expr) {
        if expr_mentions_any(value, &BTreeSet::from([name.to_string()])) {
            return;
        }
        if matches!(value.kind, ExprKind::StructLit { .. }) {
            self.record_struct_literal_facts(name, value);
            return;
        }
        // A loop body's definitions belong to its explicit step obligations;
        // installing one here could make it visible after a possibly empty
        // loop.  Keep those cases fail-closed instead of exporting the alias.
        if self.fold_specs.is_empty() && self.loop_invariants.is_empty() && contract_def_expr(value)
        {
            self.contract_defs.insert(name.to_string(), value.clone());
        }
        let Some(lin) = lin_of(value) else {
            return;
        };
        if lin
            .coeffs
            .keys()
            .any(|key| ghost_mentions(key, &ghost_name(name)))
        {
            return;
        }
        self.add_ghost_eq(LinExpr::var(ghost_name(name)), lin);
    }

    /// Link a source binding to the SSA value returned by a direct call.  The
    /// equality is true by construction; it is not an inferred fact about the
    /// callee's body.  Aggregate values are linked field by field so their
    /// numeric projections can use the same ghost symbols as source field
    /// accesses.
    fn link_call_result_pattern(&mut self, pattern: &Pattern, ty: &Type, result_symbol: String) {
        match pattern {
            Pattern::Bind(id) | Pattern::Ref(id) | Pattern::Own(id) => {
                self.link_value_symbols(&ghost_name(&id.name), ty, &result_symbol);
            }
            Pattern::Tuple(patterns, _) => {
                let TypeKind::Tuple(elements) = &ty.kind else {
                    return;
                };
                for (index, pattern) in patterns.iter().enumerate() {
                    let Some(element_ty) = elements.get(index) else {
                        continue;
                    };
                    self.link_call_result_pattern(
                        pattern,
                        element_ty,
                        format!("#field({result_symbol}, {index})"),
                    );
                }
            }
            Pattern::Struct { fields, .. } => {
                let Some(info) = self.table.struct_for(ty, &self.module).cloned() else {
                    return;
                };
                for (name, pattern) in fields {
                    let Some((_, field_ty)) = info.fields.iter().find(|(n, _)| n == &name.name)
                    else {
                        continue;
                    };
                    let pattern = pattern
                        .clone()
                        .unwrap_or_else(|| Pattern::Bind(name.clone()));
                    self.link_call_result_pattern(
                        &pattern,
                        field_ty,
                        format!("#field({result_symbol}, {})", name.name),
                    );
                }
            }
            _ => {}
        }
    }

    fn link_value_symbols(&mut self, source: &str, ty: &Type, result: &str) {
        if fixed_integer_bounds(ty).is_some()
            || matches!(head_name(ty).as_str(), "Fin" | "Nat" | "Int")
        {
            self.push_value_range_facts(source.to_string(), ty);
            self.push_value_range_facts(result.to_string(), ty);
            self.add_ghost_eq(
                LinExpr::var(source.to_string()),
                LinExpr::var(result.to_string()),
            );
            return;
        }
        match &ty.kind {
            TypeKind::Own(inner) => self.link_value_symbols(source, inner, result),
            TypeKind::Tuple(elements) => {
                for (index, element_ty) in elements.iter().enumerate() {
                    self.link_value_symbols(
                        &format!("#field({source}, {index})"),
                        element_ty,
                        &format!("#field({result}, {index})"),
                    );
                }
            }
            TypeKind::Path { .. } => {
                let Some(info) = self.table.struct_for(ty, &self.module).cloned() else {
                    return;
                };
                for (name, field_ty) in info.fields {
                    self.link_value_symbols(
                        &format!("#field({source}, {name})"),
                        &field_ty,
                        &format!("#field({result}, {name})"),
                    );
                }
            }
            _ => {}
        }
    }

    /// Link a source pattern to the SSA result of a direct call.  Contract
    /// proofs are recorded at call lowering; this separate step runs after
    /// binding so it cannot accidentally prove them in the new scope.
    fn link_call_result_for_value(&mut self, pattern: &Pattern, value: &Expr, typed: &Typed) {
        let ExprKind::Call { callee, .. } = &value.kind else {
            return;
        };
        let ExprKind::Path { path, .. } = &callee.kind else {
            return;
        };
        if self.table.function(&self.module, path).is_none()
            && self.table.standard_in(&self.module, path).is_none()
        {
            return;
        }
        let Operand::Value(result) = typed.op.clone() else {
            return;
        };
        self.link_call_result_pattern(pattern, &typed.ty, format!("#v{result}"));
    }

    /// Instantiate the resolved contract of a direct call.  Preconditions are
    /// proved in the caller before any postcondition is assumed.  The call's
    /// SSA id is used as the result ghost, so both an immediate arithmetic use
    /// and a later `let` binding refer to the same value.
    fn record_call_contract_facts(
        &mut self,
        pattern: &Pattern,
        value: &Expr,
        typed: &Typed,
        rebound: &BTreeMap<String, String>,
    ) {
        let ExprKind::Call { callee, .. } = &value.kind else {
            return;
        };
        let ExprKind::Path { path, .. } = &callee.kind else {
            return;
        };
        let Some(sig) = self
            .table
            .function(&self.module, path)
            .or_else(|| self.table.standard_in(&self.module, path))
            .cloned()
        else {
            return;
        };
        let Operand::Value(result) = typed.op.clone() else {
            return;
        };
        let result_symbol = format!("#v{result}");
        self.push_value_range_facts(result_symbol.clone(), &typed.ty);
        self.link_call_result_pattern(pattern, &typed.ty, result_symbol.clone());
        if sig.clauses.requires.is_empty() && sig.clauses.ensures.is_empty() {
            return;
        }

        let value = retired_value_expr(value, rebound);
        let ExprKind::Call { args, .. } = &value.kind else {
            return;
        };
        let mut map = BTreeMap::new();
        let mut arg_index = 0;
        for param in &sig.params {
            if matches!(param.kind, ParamKind::AttrOnly(_)) {
                continue;
            }
            if let Some(name) = param.named() {
                if let Some(arg) = args.get(arg_index) {
                    map.insert(name.name.clone(), arg.clone());
                }
            }
            arg_index += 1;
        }
        // Const generics occur in clauses as ordinary expressions (`n > 0`),
        // while type inference stores them as type arguments.  Reuse the
        // exact arguments inferred for this call instead of leaving `n` as an
        // unrelated ghost variable.
        if let Some(generic_args) = self.call_generic_args.get(&result).cloned() {
            for (name, arg) in generic_args {
                if let Some(expr) = type_arg_expr(&arg) {
                    map.insert(name, retired_value_expr(&expr, rebound));
                }
            }
        }
        let result_expr = contract_path(result_symbol.clone(), value.span);
        let return_exprs = if sig.return_names.is_empty() {
            vec![result_expr.clone()]
        } else {
            return_value_exprs(std::slice::from_ref(&result_expr), sig.return_names.len())
        };
        for (name, expr) in sig.return_names.iter().zip(return_exprs.iter()) {
            if let Some(name) = name {
                map.insert(name.clone(), expr.clone());
            }
        }
        map.entry("ret".to_string()).or_insert(result_expr);

        // A view handed straight to a callee carries its own length: the atom a
        // precondition talks about is the text of this very argument, so the fact
        // is stated here — after the result is bound, where the proof context is
        // rebuilt, and while the bounds still mean what they meant where the view
        // was formed (D-82).
        for arg in args {
            if let Some(len) = slice_view_length(arg) {
                self.state_view_length(format!("#len({})", expr_text(arg)), len);
            }
        }
        for req in &sig.clauses.requires {
            let instantiated = subst(req, &map);
            let statement = format!("requires of {}: {}", sig.symbol, expr_text(&instantiated));
            let Some(normalized) = self.normalize_contract_expr_versioned(&instantiated) else {
                self.reject_unsupported_contract(
                    value.span,
                    format!("requires: {}", expr_text(&instantiated)),
                );
                continue;
            };
            if !self.prove_contract_expr(&normalized, true, &[], value.span, &statement, "auto") {
                self.reject_unsupported_contract(
                    value.span,
                    format!("requires: {}", expr_text(&instantiated)),
                );
            }
        }
        for ens in &sig.clauses.ensures {
            let instantiated = subst(ens, &map);
            let Some(normalized) = self.normalize_contract_expr_versioned(&instantiated) else {
                self.reject_unsupported_contract(
                    value.span,
                    format!("ensures: {}", expr_text(&instantiated)),
                );
                continue;
            };
            let Some(constraints) = constraints_of(&normalized, true) else {
                self.reject_unsupported_contract(
                    value.span,
                    format!("ensures: {}", expr_text(&instantiated)),
                );
                continue;
            };
            self.hyps.extend(constraints);
        }
    }

    /// Record source-level facts for the destination of a `par` expression.
    ///
    /// This runs after `bind_pattern`, so `rebound` has the same shadowing
    /// treatment as an ordinary `let`.  Only simple destination bindings are
    /// handled here; more complex patterns retain the existing conservative
    /// behaviour.  Lane-only names are declared by `lower_par`, so an
    /// initializer that mentions one is skipped rather than risking a circular
    /// equality with the new binding.
    fn record_par_binding_facts(
        &mut self,
        pattern: &Pattern,
        value: &Expr,
        typed: &Typed,
        rebound: &BTreeMap<String, String>,
    ) {
        let ExprKind::Par { lanes, .. } = &value.kind else {
            return;
        };
        let Operand::Value(joined) = typed.op.clone() else {
            return;
        };
        let Some(components) = self.par_components(joined) else {
            return;
        };
        let mut destination_names = BTreeSet::new();
        pattern_binding_names(pattern, &mut destination_names);
        let lane_only_names: BTreeSet<String> = lanes
            .iter()
            .filter(|lane| !destination_names.contains(&lane.name.name))
            .map(|lane| lane.name.name.clone())
            .collect();
        let joined_symbol = format!("#v{joined}");
        for (index, lane) in lanes.iter().enumerate() {
            let Some((component_op, component_ty)) = components.get(index).cloned() else {
                continue;
            };
            if !matches!(&component_op, Operand::Value(_)) {
                continue;
            }
            let destination_component = if lanes.len() == 1 {
                Some(pattern)
            } else if let Pattern::Tuple(patterns, _) = pattern {
                patterns.get(index)
            } else {
                None
            };
            let Some(destination_component) = destination_component else {
                continue;
            };
            let Some(id) = (match destination_component {
                Pattern::Bind(id) | Pattern::Ref(id) | Pattern::Own(id) => Some(id),
                _ => None,
            }) else {
                continue;
            };
            if self.lookup(&id.name).is_none() || expr_mentions_any(&lane.value, &lane_only_names) {
                continue;
            }
            let result_symbol = if lanes.len() == 1 {
                joined_symbol.clone()
            } else {
                format!("#field({joined_symbol}, {index})")
            };
            let rewritten = retired_value_expr(&lane.value, rebound);
            if let Some(lin) = lin_of(&rewritten) {
                self.add_ghost_eq(LinExpr::var(result_symbol), lin);
            }
            self.record_value_facts(destination_component, &lane.value, &component_ty, rebound);
            let lane_typed = Typed {
                op: component_op,
                ty: component_ty,
                label: typed.label,
            };
            self.link_call_result_for_value(destination_component, &lane.value, &lane_typed);
        }
    }

    fn remember_quantifier_candidates(&mut self, value: &Expr) {
        let mut found = Vec::new();
        collect_quantifier_candidates(value, &mut found);
        for candidate in found {
            // Deduplicated by text through an index, not by re-rendering every
            // candidate stored so far: the previous scan rendered the whole list
            // for every new candidate, which made recording a `let` cost the
            // number of `let`s before it (D-72).
            let text = expr_text(&candidate);
            if self.quantifier_candidate_texts.insert(text) {
                self.quantifier_candidates.push(candidate);
            }
        }
    }

    /// Record a shared-borrow alias as a source-level contract definition.
    /// Unlike a numeric equality, this says that reads through the alias and
    /// reads through its referent have the same meaning.  Ordinary assignment
    /// invalidation removes the definition when either side is invalidated.
    fn record_contract_alias(&mut self, name: &str, value: &Expr) -> bool {
        let Some(alias) = contract_borrow_alias(value) else {
            return false;
        };
        self.contract_defs.insert(name.to_string(), alias);
        true
    }

    /// Facts for a simple source-level binding.  In particular, `.len()` is
    /// not an uninterpreted result: it is the length of its receiver, and a
    /// slice binding carries the length of that slice for later indexing.
    fn record_value_facts(
        &mut self,
        pattern: &Pattern,
        value: &Expr,
        ty: &Type,
        rebound: &BTreeMap<String, String>,
    ) {
        let value = retired_value_expr(value, rebound);
        let value = &value;
        self.remember_quantifier_candidates(value);
        let Some(name) = (match pattern {
            Pattern::Bind(id) | Pattern::Own(id) | Pattern::Ref(id) => Some(id.name.clone()),
            _ => None,
        }) else {
            return;
        };
        if self.record_contract_alias(&name, value) {
            // A shared borrow is an alias for reads, not an integer value.
        } else if contract_def_expr(value) {
            self.contract_defs.insert(name.clone(), value.clone());
        } else {
            self.contract_defs.remove(&name);
        }
        if let ExprKind::MethodCall {
            recv,
            name: method,
            call_args,
            ..
        } = &value.kind
        {
            if method.name == "len" && call_args.is_empty() {
                let receiver_ty = self.receiver_type(recv);
                let len = receiver_ty
                    .as_ref()
                    .and_then(bound_of)
                    .unwrap_or_else(|| LinExpr::var(format!("#len({})", expr_text(recv))));
                self.add_ghost_eq(LinExpr::var(name.clone()), len.clone());
                if matches!(
                    head_name(ty).as_str(),
                    "Arr" | "Bytes" | "Slice" | "Vec" | "StringBuf" | "ByteBuf"
                ) || matches!(ty.kind, TypeKind::Slice(_))
                {
                    self.add_ghost_eq(LinExpr::var(format!("#len({name})")), len);
                }
                return;
            }
        }
        // A view of a buffer's bytes is as long as the buffer is: without this
        // the view's length is a free atom and every index into it is
        // unprovable (DEVIATIONS D-01.4).
        if let ExprKind::MethodCall {
            recv,
            name: method,
            call_args,
            ..
        } = &value.kind
        {
            if matches!(
                method.name.as_str(),
                "as_bytes" | "as_mut_bytes" | "as_slice" | "as_str"
            ) && call_args.is_empty()
            {
                let len = LinExpr::var(format!("#len({})", expr_text(recv)));
                self.state_view_length(format!("#len({name})"), len);
                return;
            }
        }
        // A binding of a view names its length, so `let v = x[a..b]; v[i]` is
        // proved the same way an indexing into the array is (D-82).
        if let Some(len) = slice_view_length(value) {
            self.state_view_length(format!("#len({name})"), len);
        }
        if let Some(lin) = lin_of(value) {
            self.add_ghost_eq(LinExpr::var(name.clone()), lin);
        }
        // Later shadowing and assignment invalidate these facts through the
        // ordinary ghost-fact machinery.
        self.record_struct_literal_facts(&name, value);
    }

    /// The ghost name of `mid(a,b)` is derived from the two linear forms, not
    /// from an SSA id.  Thus the same expression has the same name in a `let`,
    /// an index obligation, and a fold measure.
    fn record_mid_call(&mut self, args: &[Expr], span: Span) {
        if args.len() != 2 {
            return;
        }
        let (Some(a), Some(b)) = (lin_of(&args[0]), lin_of(&args[1])) else {
            return;
        };
        let m = LinExpr::var(mid_ghost_name(&a, &b));
        // §5: mid has the precondition a <= b.  If even the precondition
        // cannot be represented exactly, reject it instead of wrapping it.
        let Some(precondition) = a.clone().checked_sub(&b) else {
            self.reject_unsupported_contract(span, "mid precondition overflowed".into());
            return;
        };
        let g = self.make_goal(
            precondition,
            &[],
            "mid requires its first argument <= its second".to_string(),
        );
        self.obligation(ObligationKind::Contract, g, span, "lia", None);
        // For integers and a <= b, mid is floor((a+b)/2).  These are linear
        // facts (the coefficient two is not nonlinear arithmetic), and imply
        // a <= mid <= b and, when a < b, mid < b.  Each fact is checked
        // independently; overflow drops that fact, never wraps it.
        if let Some(fact) = a.clone().checked_sub(&m) {
            self.hyps.push(fact);
        }
        if let Some(fact) = m.clone().checked_sub(&b) {
            self.hyps.push(fact);
        }
        if let (Some(twice_m), Some(sum)) = (m.clone().checked_scale(2), a.clone().checked_add(&b))
        {
            if let Some(fact) = twice_m.clone().checked_sub(&sum) {
                self.hyps.push(fact);
            }
            if let Some(fact) = sum
                .checked_sub(&twice_m)
                .and_then(|e| e.checked_sub(&LinExpr::constant(1)))
            {
                self.hyps.push(fact);
            }
        }
    }

    fn ensure_open(&mut self) {
        let idx = self.cur;
        if !matches!(self.regions[idx].term, Terminator::Unreachable) {
            let dead = self.new_region("dead");
            self.cur = self.index_of(dead);
        }
    }

    fn current_term(&self) -> &Terminator {
        &self.regions[self.cur].term
    }

    /// True once the current region has a terminator that leaves the function
    /// (`return`, `stop`, `yield`): the value path can no longer fall through.
    fn diverges(&self) -> bool {
        matches!(
            self.current_term(),
            Terminator::Ret(_, _) | Terminator::Stop(_) | Terminator::Yield(_)
        )
    }

    fn push_scope(&mut self) {
        self.push_scope_inner(false);
    }

    fn push_scope_preserving_hyps(&mut self) {
        self.push_scope_inner(true);
    }

    fn push_scope_inner(&mut self, preserve_hyps: bool) {
        self.scope_snapshots.push(ScopeSnapshot {
            hyps: self.hyps.clone(),
            ranges: self.ranges.clone(),
            env: self.env.clone(),
            preserve_hyps,
            quantified_requires: self.quantified_requires.clone(),
            loop_invariants: self.loop_invariants.clone(),
            quantifier_candidates: self.quantifier_candidates.clone(),
            comparison_sources: self.comparison_sources.clone(),
            shadow_names: self.shadow_names.clone(),
            shadow_contract_defs: self.shadow_contract_defs.clone(),
            contract_defs: self.contract_defs.clone(),
        });
        self.env.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        if self.env.len() > 1 {
            if let Some(scope) = self.env.last().cloned() {
                self.check_leaks(&scope);
            }
            let local = self.env.last().cloned().unwrap_or_default();
            let local_names: BTreeSet<String> = local.keys().cloned().collect();
            self.env.pop();
            let depth = self.env.len();
            if let Some(snapshot) = self.scope_snapshots.pop() {
                let mut changed = BTreeSet::new();
                for (i, scope) in snapshot.env.iter().enumerate() {
                    for (name, before) in scope {
                        let after = self.env.get(i).and_then(|s| s.get(name));
                        if after.is_some_and(|after| {
                            after.op != before.op || after.generation != before.generation
                        }) {
                            changed.insert(name.clone());
                        }
                    }
                }
                if !snapshot.preserve_hyps {
                    // A shadow introduced in a nested lexical scope must not
                    // permanently rename the parent's contract clauses.  The
                    // function body is the exception: its entry-value renaming
                    // is needed by the postcondition after this scope closes.
                    // An assignment to an outer binding is different: its
                    // versioned requirements must survive this scope exit.
                    if changed.is_empty() {
                        self.quantified_requires = snapshot.quantified_requires.clone();
                    }
                    self.loop_invariants = snapshot.loop_invariants.clone();
                    self.quantifier_candidates = snapshot.quantifier_candidates.clone();
                    self.comparison_sources = snapshot.comparison_sources.clone();
                    let mut retired: Vec<(String, u32, String)> = self
                        .shadow_names
                        .iter()
                        .filter(|(key, _)| !snapshot.shadow_names.contains_key(*key))
                        .map(|((name, site), old)| (name.clone(), *site, old.clone()))
                        .collect();
                    retired.sort_by_key(|a| std::cmp::Reverse(a.1));
                    for (name, site, old) in &retired {
                        let names = BTreeSet::from([name.clone(), old.clone()]);
                        self.contract_defs.retain(|key, value| {
                            key != name && key != old && !expr_mentions_any(value, &names)
                        });
                        let before = self
                            .shadow_contract_defs
                            .get(&(name.clone(), *site))
                            .cloned()
                            .unwrap_or_else(|| snapshot.contract_defs.clone());
                        for (key, value) in &before {
                            if key == name || key == old || expr_mentions_any(value, &names) {
                                self.contract_defs.insert(key.clone(), value.clone());
                            }
                        }
                    }
                    // Fold clauses are lexical too, unlike the function's
                    // entry postcondition.  Undo only their source-expression
                    // versioning for shadows introduced in this scope.  Keep
                    // state-update records themselves: assignments in a
                    // straight-line nested block still belong to the back edge.
                    let fold_replacement: BTreeMap<String, Expr> = retired
                        .iter()
                        .map(|(name, _, old)| {
                            (old.clone(), contract_path(name.clone(), Span::dummy()))
                        })
                        .collect();
                    if !fold_replacement.is_empty() {
                        for spec in &mut self.fold_specs {
                            if let Some(inv) = &mut spec.inv {
                                *inv = subst(inv, &fold_replacement);
                            }
                            if let Some((measure, _)) = &mut spec.meas {
                                *measure = subst(measure, &fold_replacement);
                            }
                            for (_, value, _) in &mut spec.lets {
                                *value = subst(value, &fold_replacement);
                            }
                            for value in spec.step.values_mut() {
                                *value = subst(value, &fold_replacement);
                            }
                            for update in &mut spec.updates {
                                update.value = subst(&update.value, &fold_replacement);
                            }
                        }
                    }
                    // Entry identities belong to the function contract, not
                    // to the nested lexical scope.  Keep mappings introduced
                    // here so an ensures clause can still name the entry value.
                    self.shadow_names = snapshot.shadow_names.clone();
                    self.shadow_contract_defs = snapshot.shadow_contract_defs.clone();
                    let mentions_changed = |h: &LinExpr| {
                        h.coeffs.keys().any(|key| {
                            changed
                                .iter()
                                .any(|name| ghost_mentions(key, &ghost_name(name)))
                        })
                    };
                    let mentions_local = |key: &String| {
                        local_names
                            .iter()
                            .any(|name| ghost_mentions(key, &ghost_name(name)))
                    };
                    let entry_ghosts: BTreeSet<String> =
                        self.entry_ghost.values().cloned().collect();
                    let mentions_entry = |h: &LinExpr| {
                        h.coeffs
                            .keys()
                            .any(|key| entry_ghosts.iter().any(|entry| ghost_mentions(key, entry)))
                    };
                    let current_hyps = std::mem::take(&mut self.hyps);
                    let current_ranges = std::mem::take(&mut self.ranges);
                    self.hyps = snapshot
                        .hyps
                        .into_iter()
                        .filter(|h| !mentions_changed(h))
                        .collect();
                    self.ranges = snapshot.ranges;
                    self.ranges.retain(|key, _| {
                        !changed
                            .iter()
                            .any(|name| ghost_mentions(key, &ghost_name(name)))
                    });
                    // Restore the entry context for bindings that did not
                    // change, but retain the new facts for outer bindings
                    // assigned in this straight-line scope.  Facts mentioning
                    // a local binding are deliberately dropped: that local
                    // does not exist at the scope exit.
                    let current_hyps: Vec<LinExpr> = current_hyps.to_vec();
                    self.hyps.extend(current_hyps.into_iter().filter(|h| {
                        (mentions_changed(h) || mentions_entry(h))
                            && !h.coeffs.keys().any(mentions_local)
                    }));
                    self.ranges
                        .extend(current_ranges.into_iter().filter(|(key, _)| {
                            (changed
                                .iter()
                                .any(|name| ghost_mentions(key, &ghost_name(name)))
                                || entry_ghosts.iter().any(|entry| ghost_mentions(key, entry)))
                                && !mentions_local(key)
                        }));
                }
            }
            if let Some(spec) = self.fold_specs.last_mut() {
                spec.lets.retain(|(_, _, d)| *d < depth);
            }
        }
    }

    fn check_leaks(&mut self, scope: &BTreeMap<String, Bind>) {
        for (name, b) in scope {
            if !b.owns || !b.live || b.is_state {
                continue;
            }
            if self.leaked.insert((name.clone(), b.span.start, b.span.end)) {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Leak,
                        b.span,
                        format!("own binding `{name}` is not consumed on this path"),
                    )
                    .with_subcode("LEAK"),
                );
            }
        }
    }

    fn check_exit_leaks(&mut self) {
        let scopes = self.env.clone();
        for scope in scopes {
            self.check_leaks(&scope);
        }
    }

    /// Lower a function declaration into Core.
    /// `Self` in a parameter type, replaced by the impl's self type (D-46).
    /// Only the positions a parameter type can hold it are rewritten.
    fn subst_self(&self, ty: &Type) -> Type {
        let Some(self_ty) = &self.self_ty else {
            return ty.clone();
        };
        match &ty.kind {
            TypeKind::Path { path, args }
                if args.is_empty()
                    && path.segments.len() == 1
                    && path.segments[0].name == "Self" =>
            {
                self_ty.clone()
            }
            TypeKind::Own(inner) => {
                Type::new(TypeKind::Own(Box::new(self.subst_self(inner))), ty.span)
            }
            TypeKind::Borrow {
                lifetime,
                mutable,
                inner,
            } => Type::new(
                TypeKind::Borrow {
                    lifetime: lifetime.clone(),
                    mutable: *mutable,
                    inner: Box::new(self.subst_self(inner)),
                },
                ty.span,
            ),
            _ => ty.clone(),
        }
    }

    /// Declare the enclosing impl's self type (D-46).
    pub fn set_self_ty(&mut self, ty: Type) {
        self.self_ty = Some(ty);
    }

    pub fn set_impl_generics(&mut self, generics: &lattice_ast::surface::Generics) {
        for g in &generics.params {
            self.generic_names.insert(g.name());
            if let lattice_ast::surface::GenericParam::Type(n, bounds) = g {
                self.generic_bounds.insert(
                    n.name.clone(),
                    bounds
                        .iter()
                        .filter_map(|b| b.path.segments.last().map(|i| i.name.clone()))
                        .collect(),
                );
            }
        }
    }

    /// The body a `derived` function does not write.
    ///
    /// A contract *defines* the result when it says `ensures ret == e`: then `e`
    /// is a term the body can be. Anything else is a statement *about* a result,
    /// and turning that into a program would be inventing one — which is why the
    /// only thing accepted here is a definition, exactly one of them, written in
    /// terms a body may use.
    fn derived_body(&mut self, decl: &FnDecl) -> Option<Block> {
        let mut defined = None;
        for clause in &decl.clauses.ensures {
            let Some(term) = defined_result(clause) else {
                continue;
            };
            if let Some(problem) = specification_only(&term) {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Contract,
                        term.span,
                        format!(
                            "`{}` is derived, but the expression that defines its result is a specification, not a body: {problem}",
                            decl.name.name
                        ),
                    )
                    .with_subcode("DERIVED_BODY"),
                );
                return None;
            }
            if defined.is_some() {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Contract,
                        decl.span,
                        format!(
                            "`{}` is derived, but more than one `ensures ret == <expr>` clause defines its result; which one is the body would be a choice, and a derived body is not chosen",
                            decl.name.name
                        ),
                    )
                    .with_subcode("DERIVED_AMBIGUOUS"),
                );
                return None;
            }
            defined = Some(term);
        }
        let Some(term) = defined else {
            self.diags.push(
                Diagnostic::new(
                    ErrorCode::Contract,
                    decl.span,
                    format!(
                        "`{}` is derived, but no clause defines its result: state the body as `ensures ret == <expr>` (the compiler has nothing else to build it from)",
                        decl.name.name
                    ),
                )
                .with_subcode("DERIVED_UNDEFINED"),
            );
            return None;
        };
        let consts: BTreeSet<String> = decl
            .generics
            .params
            .iter()
            .filter_map(|param| match param {
                GenericParam::Const(id, _) => Some(id.name.clone()),
                _ => None,
            })
            .collect();
        if let Some(name) = const_parameter(&term, &consts) {
            self.diags.push(
                Diagnostic::new(
                    ErrorCode::Contract,
                    term.span,
                    format!(
                        "`{}` is derived, but the expression that defines its result names the const parameter `{name}`, which is a type-level quantity: a body has no binding for it. State the result in terms the body can compute, or write the body",
                        decl.name.name
                    ),
                )
                .with_subcode("DERIVED_BODY"),
            );
            return None;
        }
        let span = term.span;
        Some(Block {
            stmts: Vec::new(),
            tail: Some(Box::new(term)),
            span,
        })
    }

    /// A primitive boundary written as a number is rejected: the constant says
    /// which type it bounds, and it cannot drift from that type.
    fn reject_magic_bounds(&mut self, decl: &FnDecl) {
        let mut env = BTreeMap::new();
        for param in &decl.params {
            if let ParamKind::Named { name, ty, .. } = &param.kind {
                env.insert(name.name.clone(), ty.clone());
            }
        }
        if let Some(ret) = &decl.ret {
            if let [component] = ret.components.as_slice() {
                env.insert("ret".to_string(), component.ty.clone());
            }
        }
        let mut terms: Vec<&Expr> = Vec::new();
        terms.extend(decl.clauses.requires.iter());
        terms.extend(decl.clauses.ensures.iter());
        terms.extend(decl.clauses.cost.iter().map(|bound| &bound.expr));
        if let Some((meas, _)) = &decl.clauses.meas {
            terms.push(meas);
        }
        for term in terms {
            if let Some((value, spelling, span)) = magic_bound(term, &env) {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Contract,
                        span,
                        format!(
                            "`{value}` is the boundary of the type it is compared with, written as a number; write `{spelling}` instead — the constant names the type and cannot drift from it"
                        ),
                    )
                    .with_subcode("MAGIC_BOUND"),
                );
            }
        }
    }

    /// The function's clauses with integer constants replaced by their values.
    ///
    /// `None` when no clause mentions one: the substitution is for constants, and
    /// an ordinary contract is not rewritten at all.
    fn const_clauses(&self, decl: &FnDecl) -> Option<Clauses> {
        let bound: BTreeSet<String> = decl
            .params
            .iter()
            .filter_map(|param| match &param.kind {
                ParamKind::Named { name, .. } => Some(name.name.clone()),
                _ => None,
            })
            .collect();
        let table = self.table;
        let module = self.module.as_slice();
        let mut changed = false;
        let mut rewrite = |term: &Expr| {
            let new = const_substituted(term, table, module, &bound);
            changed |= new.is_some();
            new.unwrap_or_else(|| term.clone())
        };
        let requires: Vec<Expr> = decl.clauses.requires.iter().map(&mut rewrite).collect();
        let ensures: Vec<Expr> = decl.clauses.ensures.iter().map(&mut rewrite).collect();
        let cost: Vec<CostBound> = decl
            .clauses
            .cost
            .iter()
            .map(|bound| {
                let expr = rewrite(&bound.expr);
                CostBound {
                    expr,
                    ..bound.clone()
                }
            })
            .collect();
        let meas = decl.clauses.meas.as_ref().map(|(expr, why)| {
            let expr = rewrite(expr);
            (Box::new(expr), why.clone())
        });
        if !changed {
            return None;
        }
        Some(Clauses {
            requires,
            ensures,
            cost,
            meas,
            ..decl.clauses.clone()
        })
    }

    /// Whether the VM has storage this type can be written through: a handle in
    /// both executors (`Arr`, `String`, `Vec`, a buffer), or an aggregate image
    /// in the arena, which the VM materialises for every `repr(C)` aggregate
    /// (DEVIATIONS D-79). A scalar and an enum are values on both sides of a
    /// call and have no address to borrow.
    /// Why a projection borrow has no address, said as the fix rather than as a
    /// fact: an aggregate without `repr("C")` has no layout to address, while a
    /// scalar element has no address in LIR at all (there is no instruction that
    /// forms a pointer to a sub-object).
    fn projection_borrow_hint(&self, ty: &Type) -> String {
        let name = head_name(ty);
        if self.table.struct_for_name(&name, &self.module).is_some() {
            return "An aggregate needs a layout to have an address: annotate it \
                    `#[repr(\"C\")]`, take the borrow of a whole `mut` value, or write the field \
                    inside the callee and return the value (DEVIATIONS D-79)"
                .to_string();
        }
        if self.table.enum_for_name(&name, &self.module).is_some() {
            return "An enum is carried as a value in both executors: take the borrow of a whole \
                    `mut` value, or write the field inside the callee and return the value \
                    (DEVIATIONS D-79)"
                .to_string();
        }
        "A scalar element has no address to borrow: LIR has no instruction that forms a \
         pointer to a sub-object, so pass the whole `mut` value or have the callee return the \
         new element (DEVIATIONS D-82)"
            .to_string()
    }

    fn value_has_address(&self, ty: &Type) -> bool {
        if is_addressable_at_runtime(ty) {
            return true;
        }
        self.table
            .struct_for(ty, &self.module)
            .map(|info| info.repr_c)
            .unwrap_or(false)
    }

    /// What the exit must carry back for `&mut` parameters the caller holds no
    /// address for. A `&mut Arr`, `&mut String`, `&mut Vec` or buffer is a
    /// pointer in both executors, so writing through it already reaches the
    /// owner. A `&mut` of an *aggregate* (struct, enum, tuple) is a copy in the
    /// VM's frame: the native side writes through the pointer, so the update has
    /// to travel back through the exit terminator or the two executors would
    /// disagree (DEVIATIONS D-79). The value recorded is the one the binding
    /// holds at *this* exit, which is why the snapshot is taken here and not
    /// once per function.
    fn ret_writebacks(&self) -> Vec<(u32, ValueId)> {
        let mut out = Vec::new();
        for (index, param) in self.params.iter().enumerate() {
            let TypeKind::Borrow {
                mutable: true,
                inner,
                ..
            } = &param.ty.kind
            else {
                continue;
            };
            if self.value_has_address(inner) {
                continue;
            }
            if let Some(bind) = self.lookup(&param.name) {
                if let Operand::Value(id) = bind.op {
                    out.push((index as u32, id));
                }
            }
        }
        out
    }

    pub fn lower_fn(&mut self, decl: &FnDecl, kind: FnKind) -> Option<CoreFn> {
        self.reject_magic_bounds(decl);
        // A constant named in a clause reaches the solver as its value; this is
        // the only rewrite, and everything after it sees an ordinary contract.
        let substituted;
        let decl = match self.const_clauses(decl) {
            Some(clauses) => {
                substituted = FnDecl {
                    clauses,
                    ..decl.clone()
                };
                &substituted
            }
            None => decl,
        };
        // A derived function has no body in the source; the body is the term its
        // contract defines the result by. Everything below — typing, effects,
        // cost, both executors, the obligations — sees an ordinary function.
        let synthesized;
        let decl = if decl.derived {
            let body = self.derived_body(decl)?;
            synthesized = FnDecl {
                body,
                derived: false,
                ..decl.clone()
            };
            &synthesized
        } else {
            decl
        };
        let entry = self.new_region("entry");
        self.cur = self.index_of(entry);
        self.ctx = vec![match kind {
            FnKind::Stream => Ctx::Stream,
            FnKind::Chor => Ctx::Chor,
            _ => Ctx::Fn,
        }];
        self.fn_ensures = decl.clauses.ensures.clone();
        self.fn_ensures_checked_at_fold_exit = false;
        self.function_tail_fold = false;
        self.entry_names.clear();
        self.entry_ghost.clear();
        self.contract_defs.clear();
        self.comparison_sources.clear();
        self.fold_done_paths.clear();
        self.fold_results.clear();
        self.require_cases = vec![Vec::new()];
        self.quantified_requires.clear();
        self.loop_invariants.clear();
        self.quantifier_candidates.clear();
        self.quantifier_candidate_texts.clear();
        self.quantified_error_reported = false;
        self.next_quantifier = 0;
        self.shadow_names.clear();
        self.shadow_contract_defs.clear();
        for p in &decl.params {
            if let Some(name) = p.named() {
                self.entry_names.insert(name.name.clone());
            } else if matches!(&p.kind, ParamKind::SelfRef { .. } | ParamKind::SelfValue) {
                self.entry_names.insert("self".to_string());
            }
        }
        self.fn_return_names = decl
            .ret
            .as_ref()
            .map(|r| {
                r.components
                    .iter()
                    .map(|c| {
                        c.name
                            .as_ref()
                            .map(|name| name.name.clone())
                            .or_else(|| (r.components.len() == 1).then(|| "ret".to_string()))
                    })
                    .collect()
            })
            .unwrap_or_default();
        self.rets = decl
            .ret
            .as_ref()
            .map(|r| {
                r.components
                    .iter()
                    .map(|c| self.subst_self(&c.ty))
                    .collect()
            })
            .unwrap_or_default();
        self.ret_ty = self.rets.clone();
        for g in &decl.generics.params {
            self.generic_names.insert(g.name());
            if let lattice_ast::surface::GenericParam::Type(n, bounds) = g {
                self.generic_bounds.insert(
                    n.name.clone(),
                    bounds
                        .iter()
                        .filter_map(|b| b.path.segments.last().map(|i| i.name.clone()))
                        .collect(),
                );
            }
        }
        for p in &decl.params {
            let ty = match p.ty() {
                Some(t) => self.subst_self(t),
                None => self.self_ty.clone().unwrap_or_else(|| Type::unit(p.span)),
            };
            // `Cap[k]` elaboration: the binding, the Core parameter type
            // and therefore the content hash all carry the concrete
            // provider type of this instantiation, never the family name
            // (`docs/TESTABILITY.md` §2 rule 4).
            let ty = self.table.elaborate(&ty);
            let name = match p.named() {
                Some(n) => n.name.clone(),
                None => match &p.kind {
                    lattice_ast::surface::ParamKind::SelfRef { mutable } => {
                        // The Ghost result *is* the parameter value (D-46).
                        let v = self.emit_to(
                            entry,
                            Op::Ghost {
                                note: "self".into(),
                            },
                            vec![],
                            vec![],
                        );
                        // `&self` is a borrow of the impl's self type (D-46).
                        let ty_self = match &self.self_ty {
                            Some(t) => Type::new(
                                TypeKind::Borrow {
                                    lifetime: None,
                                    mutable: *mutable,
                                    inner: Box::new(t.clone()),
                                },
                                p.span,
                            ),
                            None => Type::unit(p.span),
                        };
                        let mode = if *mutable {
                            Mode::BorrowMut
                        } else {
                            Mode::Borrow
                        };
                        self.params.push(CoreParam {
                            name: "self".into(),
                            ty: ty_self.clone(),
                            mode,
                        });
                        self.declare("self", ty_self, Operand::Value(v), Label::Public, false);
                        self.mark_param("self");
                        self.binding_span("self", p.span);
                        self.mark_declared("self");
                        continue;
                    }
                    lattice_ast::surface::ParamKind::SelfValue => "self".to_string(),
                    lattice_ast::surface::ParamKind::AttrOnly(_) => continue,
                    lattice_ast::surface::ParamKind::Named { name, .. } => name.name.clone(),
                },
            };
            let mode = Mode::Elided;
            self.params.push(CoreParam {
                name: name.clone(),
                ty: ty.clone(),
                mode,
            });
            // The Ghost result *is* the parameter value, so erasure can find
            // the parameter by id (D-46).
            let v = self.emit_to(
                entry,
                Op::Ghost {
                    note: format!("param {name}"),
                },
                vec![],
                vec![],
            );
            self.declare(&name, ty.clone(), Operand::Value(v), Label::Public, false);
            self.mark_param(&name);
            self.binding_span(&name, p.span);
            self.mark_declared(&name);
            self.push_binding_facts(&name, &ty);
        }
        for p in &decl.state {
            if let Some(name) = p.named() {
                let ty = p
                    .ty()
                    .map(|t| self.subst_self(t))
                    .unwrap_or_else(|| path_type("?", p.span));
                let v = self.emit_to(
                    entry,
                    Op::Ghost {
                        note: format!("state {}", name.name),
                    },
                    vec![],
                    vec![],
                );
                self.declare(
                    &name.name,
                    ty.clone(),
                    Operand::Value(v),
                    Label::Public,
                    true,
                );
                self.binding_span(&name.name, p.span);
                self.mark_declared(&name.name);
                self.push_binding_facts(&name.name, &ty);
            }
        }
        for param in &decl.params {
            if let Some(name) = param.named() {
                self.quantifier_candidates
                    .push(contract_path(name.name.clone(), param.span));
            }
        }
        for state in &decl.state {
            if let Some(name) = state.named() {
                self.quantifier_candidates
                    .push(contract_path(name.name.clone(), state.span));
            }
        }
        // Keep every alternative hypothesis set for a `requires` clause.  In
        // particular, `i != j` means `i < j || j < i`; assuming both would be
        // unsound.  Each emitted obligation is proved once per alternative.
        let mut require_cases = vec![Vec::new()];
        for req in &decl.clauses.requires {
            if let ExprKind::Quantified { forall, .. } = &req.kind {
                if !forall || !quantified_clause_supported(req) {
                    self.reject_unsupported_contract(
                        req.span,
                        format!("requires: {}", expr_text(req)),
                    );
                    continue;
                }
                self.quantified_requires.push(req.clone());
                continue;
            }
            let Some(next) = linear_condition_cases(req, true) else {
                self.reject_unsupported_contract(req.span, format!("requires: {}", expr_text(req)));
                continue;
            };
            require_cases = cartesian_cases(&require_cases, &next);
        }
        self.require_cases = require_cases;
        // D-44: a negative constant tail for an unsigned result is rejected.
        if let Some(tail) = &decl.body.tail {
            if let Some(ret) = self.rets.first().cloned() {
                if self.rets.len() == 1 {
                    if let Err(d) = check_literal_against(&ret, tail) {
                        self.diags.push(d);
                    }
                }
            }
        }
        self.fn_body_ret = match (&decl.body.tail, self.rets.as_slice()) {
            (Some(_), [ret]) => Some(ret.clone()),
            (Some(_), many) if !many.is_empty() => {
                Some(Type::new(TypeKind::Tuple(many.to_vec()), decl.span))
            }
            _ => None,
        };
        let body_result = self.lower_block_scoped(&decl.body, true);
        match body_result {
            Ok(v) => {
                if !matches!(v.ty.kind, TypeKind::Never) {
                    if let Some(tail) = decl.body.tail.as_deref() {
                        // A direct result-producing fold checks its `done`
                        // values at the actual exits.  Explicit `return`
                        // statements have already been checked as well; do
                        // not substitute the opaque fold expression a second
                        // time and manufacture an unrelated `#expr` goal.
                        let checked_at_fold_exit = self.fn_ensures_checked_at_fold_exit
                            && matches!(
                                &tail.kind,
                                ExprKind::Fold { .. }
                                    | ExprKind::For { .. }
                                    | ExprKind::While { .. }
                            );
                        if !checked_at_fold_exit {
                            let values = return_value_exprs(
                                std::slice::from_ref(tail),
                                self.fn_return_names.len(),
                            );
                            self.check_return_ensures(&values, tail.span);
                        }
                    }
                    self.check_exit_leaks();
                }
                if decl.body.tail.is_none()
                    && !self.rets.is_empty()
                    && matches!(self.current_term(), Terminator::Unreachable)
                    && !matches!(v.ty.kind, TypeKind::Never)
                {
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Type,
                            decl.body.span,
                            format!(
                                "function `{}` has no value for its declared return type",
                                self.fn_name
                            ),
                        )
                        .with_subcode("TYPE_MISMATCH"),
                    );
                }
                if !matches!(v.ty.kind, TypeKind::Never) && !self.diverges() {
                    let args = self.value_list(&v);
                    let cur = self.regions[self.cur].id;
                    let writebacks = self.ret_writebacks();
                    self.set_term(cur, Terminator::Ret(args, writebacks));
                }
            }
            Err(d) => {
                self.diags.push(d);
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Ret(vec![], Vec::new()));
            }
        }
        let eff = decl
            .clauses
            .eff
            .as_ref()
            .map(|e| e.caps.iter().map(|c| c.name.clone()).collect())
            .unwrap_or_default();
        let mut f = CoreFn {
            hash: lattice_ast::hash::Hash::zero(),
            name: self.fn_name.clone(),
            params: self.params.clone(),
            // Return types elaborate with the parameters: two
            // instantiations differing only in a provider must not share
            // a `#H` (`docs/TESTABILITY.md` §2 rule 4).
            rets: self.rets.iter().map(|t| self.table.elaborate(t)).collect(),
            entry,
            regions: std::mem::take(&mut self.regions),
            kind,
            eff,
            cost: decl
                .clauses
                .cost
                .iter()
                .map(|c| (format!("{:?}", c.dim).to_lowercase(), expr_text(&c.expr)))
                .collect(),
        };
        if lattice_ast::debug::dump("PRE") {
            for r in &f.regions {
                eprintln!(
                    "PRE R{} params {:?}",
                    r.id,
                    r.params
                        .iter()
                        .map(|(v, t)| (*v, tyname(t)))
                        .collect::<Vec<_>>()
                );
                for ins in &r.instrs {
                    eprintln!(
                        "  {:?} = {:?} {:?} lits {}",
                        ins.result,
                        ins.op,
                        ins.operands,
                        ins.lits.len()
                    );
                }
                eprintln!("  term {:?}", r.term);
            }
        }
        crate::sew::thread_region_params(&mut f, &self.value_ty);
        self.finalize_metadata(&mut f);
        if lattice_ast::debug::dump("CORE") {
            eprintln!(
                "fn {} params {:?}",
                f.name,
                f.params
                    .iter()
                    .map(|p| (p.name.clone(), tyname(&p.ty)))
                    .collect::<Vec<_>>()
            );
            for r in &f.regions {
                eprintln!(
                    "  R{} params {:?}",
                    r.id,
                    r.params
                        .iter()
                        .map(|(v, t)| (*v, tyname(t)))
                        .collect::<Vec<_>>()
                );
                for ins in &r.instrs {
                    eprintln!(
                        "    {:?} = {:?} {:?} lits {}",
                        ins.result,
                        ins.op,
                        ins.operands,
                        ins.lits.len()
                    );
                }
                eprintln!("    term {:?}", r.term);
            }
        }
        f.hash = lattice_ast::hash::canonical_fn(&f);
        Some(f)
    }

    fn value_list(&mut self, v: &Typed) -> Vec<ValueId> {
        if self.rets.len() > 1 && matches!(v.ty.kind, TypeKind::Tuple(_)) {
            let base = self.materialise(v);
            return (0..self.rets.len())
                .map(|i| {
                    let field_ty = self.rets.get(i).cloned().unwrap_or_else(|| v.ty.clone());
                    self.emit_typed(
                        Op::Field {
                            index: i as u32,
                            ty: type_key(&v.ty),
                        },
                        vec![base],
                        vec![],
                        field_ty,
                    )
                })
                .collect();
        }
        match v.op.clone() {
            Operand::Value(x) => vec![x],
            Operand::Lit(LitVal::Unit) => vec![],
            Operand::Lit(_) => {
                // Terminators carry SSA values only, so a literal tail expression
                // has to become a ghost-const value first: otherwise
                // `fn seven() -> u64 { 7 }` ends in `ret` with no operand and the
                // caller sees nothing (D-23).
                vec![self.materialise(v)]
            }
        }
    }

    /// A symbol constant (variant tag) as a value.
    fn sym_operand(&mut self, s: &str, span: Span) -> ValueId {
        let t = Typed {
            op: Operand::Lit(LitVal::Sym(s.to_string())),
            ty: Type::unit(span),
            label: Label::Public,
        };
        self.materialise(&t)
    }

    /// Canonical runtime variant name.  The historical §14.2 spelling uses
    /// `Lt`/`Eq`/`Gt`, while the core `Ordering` declaration uses
    /// `Less`/`Equal`/`Greater`; these are source aliases, not extra tags.
    fn canonical_variant_name(&self, enum_name: &str, variant: &str) -> Option<String> {
        self.canonical_variant_name_segs(&[enum_name.to_string()], variant)
    }

    fn canonical_variant_name_segs(&self, segs: &[String], variant: &str) -> Option<String> {
        let info = self.table.enum_for_segments(segs, &self.module)?;
        let core_ordering = segs.len() == 1
            && segs[0] == "Ordering"
            && info.variants.len() == 3
            && ["Less", "Equal", "Greater"]
                .iter()
                .all(|name| info.variants.iter().any(|(actual, _)| actual == name));
        if core_ordering {
            return match variant {
                "Lt" | "Less" => Some("Less".to_string()),
                "Eq" | "Equal" => Some("Equal".to_string()),
                "Gt" | "Greater" => Some("Greater".to_string()),
                _ => None,
            };
        }
        info.variants
            .iter()
            .any(|(name, _)| name == variant)
            .then(|| variant.to_string())
    }

    /// Resolve `E::V` (or a prelude `Some`/`None`/`Ok`/`Err`) to its enum and variant.
    fn variant_of(&self, path: &Path) -> Option<(String, String)> {
        let segs: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
        let v = segs.last()?.clone();
        if segs.len() >= 2 {
            // `E::V` and `inner::E::V`: the full enum path first, then its
            // head as seen from this module (D-119).
            let prefix = &segs[..segs.len() - 1];
            for cand in [prefix.to_vec(), vec![segs[segs.len() - 2].clone()]] {
                if let Some(variant) = self.canonical_variant_name_segs(&cand, &v) {
                    return Some((cand.join("::"), variant));
                }
            }
            return None;
        }
        for name in ["Option", "Result", "Either", "Ordering"] {
            if let Some(variant) = self.canonical_variant_name(name, &v) {
                return Some((name.to_string(), variant));
            }
        }
        // A bare variant name: the unique declared enum (qualified keys
        // included) that has it. Two enums with that variant is ambiguous,
        // never a guess.
        let mut found: Option<(String, String)> = None;
        for key in self.table.qualified_enums.keys() {
            let ksegs: Vec<String> = key.split("::").map(str::to_string).collect();
            if let Some(variant) = self.canonical_variant_name_segs(&ksegs, &v) {
                if found.is_some() {
                    return None;
                }
                found = Some((key.clone(), variant));
            }
        }
        found
    }

    /// Build `Agg([tag, payload...])` for a variant of `en`.
    fn construct_variant(
        &mut self,
        en: &str,
        vn: &str,
        payload: Vec<ValueId>,
        label: Label,
        span: Span,
    ) -> Typed {
        self.construct_variant_typed(en, vn, path_type(en, span), payload, label, span)
    }

    /// Build a variant whose complete type is already known. In particular,
    /// `?` must retain `Result[T, E]`'s arguments: dropping them makes the
    /// error payload impossible to lay out during erasure.
    fn construct_variant_typed(
        &mut self,
        en: &str,
        vn: &str,
        result_ty: Type,
        payload: Vec<ValueId>,
        label: Label,
        span: Span,
    ) -> Typed {
        let mut ops = vec![self.sym_operand(vn, span)];
        ops.extend(payload);
        let v = self.emit_typed(
            Op::Construct {
                ty: en.to_string(),
                variant: Some(vn.to_string()),
                arity: ops.len() as u32,
            },
            ops,
            vec![],
            result_ty.clone(),
        );
        Typed {
            op: Operand::Value(v),
            ty: result_ty,
            label,
        }
    }

    /// Branch to `then` when the variant tag of `scrut` equals `tag`.
    /// Branch to `yes` when `pat` matches the value `val`, else to `no`.
    /// Tests the variant tag, then each refutable payload sub-pattern (the
    /// payload is projected as `bind_pattern` does). Bindings are not made
    /// here; `bind_pattern` binds them in the arm.
    fn test_pattern(
        &mut self,
        pat: &Pattern,
        val: ValueId,
        enum_name: &str,
        span: Span,
        yes: RegionId,
        no: RegionId,
    ) {
        match pat {
            Pattern::Path { path, args, .. } => {
                let tag = path
                    .segments
                    .last()
                    .map(|i| i.name.clone())
                    .unwrap_or_default();
                let tag = self.canonical_variant_name(enum_name, &tag).unwrap_or(tag);
                let subs: Vec<(usize, &Pattern)> = args
                    .iter()
                    .flatten()
                    .enumerate()
                    .filter(|(_, p)| matches!(p, Pattern::Path { .. } | Pattern::Lit(_, _)))
                    .collect();
                if subs.is_empty() {
                    self.tag_branch(val, &tag, span, yes, no);
                    return;
                }
                let mid = self.new_region("pat.payload");
                self.tag_branch(val, &tag, span, mid, no);
                self.cur = self.index_of(mid);
                let n = subs.len();
                for (k, (i, sub)) in subs.into_iter().enumerate() {
                    let projected = self.emit(
                        Op::Project {
                            index: i as u32,
                            variants: 2,
                        },
                        vec![val],
                        vec![LitVal::Sym(tag.clone())],
                    );
                    let next = if k + 1 == n {
                        yes
                    } else {
                        self.new_region("pat.payload")
                    };
                    self.test_pattern(sub, projected, enum_name, span, next, no);
                    if k + 1 < n {
                        self.cur = self.index_of(next);
                    }
                }
            }
            Pattern::Lit(lit, _) => {
                let lv = self.lower_lit(lit, span);
                let lval = self.materialise(&lv);
                let cond = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Eq),
                    vec![val, lval],
                    vec![],
                );
                let cur = self.regions[self.cur].id;
                self.set_term(
                    cur,
                    Terminator::Br {
                        cond,
                        then_args: vec![],
                        then_region: yes,
                        else_args: vec![],
                        else_region: no,
                    },
                );
            }
            _ => {
                let cur = self.regions[self.cur].id;
                self.set_term(
                    cur,
                    Terminator::Jmp {
                        target: yes,
                        args: vec![],
                    },
                );
            }
        }
    }

    fn tag_branch(&mut self, scrut: ValueId, tag: &str, span: Span, then: RegionId, els: RegionId) {
        let tagv = self.emit(
            Op::Field {
                index: 0,
                ty: "variant".to_string(),
            },
            vec![scrut],
            vec![],
        );
        let symv = self.sym_operand(tag, span);
        let cond = self.emit(
            Op::Cmp(lattice_ast::core::CmpPred::Eq),
            vec![tagv, symv],
            vec![],
        );
        let cur = self.regions[self.cur].id;
        self.set_term(
            cur,
            Terminator::Br {
                cond,
                then_args: vec![],
                then_region: then,
                else_args: vec![],
                else_region: els,
            },
        );
    }

    /// The source-level operands of a valued `par` join. During lowering the
    /// join still names every lane, including lanes whose runtime representation
    /// is erased. Destructuring must use these operands directly: projecting the
    /// constructed tuple by the original lane index is invalid when an earlier
    /// lane was unit/never and therefore has no field.
    fn par_components(&self, value: ValueId) -> Option<Vec<(Operand, Type)>> {
        let ins = self
            .regions
            .iter()
            .flat_map(|r| r.instrs.iter())
            .find(|ins| ins.result == Some(value) && matches!(ins.op, Op::ParJoin { .. }))?;
        if !matches!(ins.op, Op::ParJoin { lanes } if lanes as usize == ins.operands.len()) {
            return None;
        }
        ins.operands
            .iter()
            .map(|operand| {
                Some((
                    Operand::Value(*operand),
                    self.value_ty.get(operand)?.clone(),
                ))
            })
            .collect()
    }

    /// Whether an SSA value is an enum payload projection.  Such a projection
    /// has a well-defined source value even when the aggregate itself has no
    /// linear arithmetic representation.
    fn is_enum_projection(&self, value: ValueId) -> bool {
        // By producer, not by scanning the function: this runs for every binding,
        // and a scan per binding was quadratic in the function's size (D-72).
        self.instruction_of(value)
            .is_some_and(|ins| matches!(ins.op, Op::Project { .. }))
    }

    /// Materialise an operand in a named region instead of the current one.
    ///
    /// A join parameter needs a value on *every* incoming edge, so the arm that
    /// only bound a constant — the arm that did not assign the variable — has to
    /// carry that constant into the join.  Emitting the `Ghost` that holds it in
    /// the other region is what gives the phi a real second argument.
    fn materialise_in(&mut self, region: RegionId, op: &Operand, ty: &Type) -> ValueId {
        let saved = self.cur;
        self.cur = self.index_of(region);
        let value = self.materialise(&Typed {
            op: op.clone(),
            ty: ty.clone(),
            label: Label::Public,
        });
        self.cur = saved;
        value
    }

    fn materialise(&mut self, v: &Typed) -> ValueId {
        match v.op.clone() {
            Operand::Value(x) => {
                // The threading pass needs the type of a captured value; this is
                // the one point where every value passes through with its type.
                self.value_ty.entry(x).or_insert_with(|| v.ty.clone());
                self.set_result_ty(x, v.ty.clone());
                x
            }
            Operand::Lit(l) => {
                let x = self.emit(
                    Op::Ghost {
                        note: format!("const {}", l.describe()),
                    },
                    vec![],
                    vec![l],
                );
                self.set_result_ty(x, v.ty.clone());
                x
            }
        }
    }

    // -- statements ---------------------------------------------------------

    fn lower_block(&mut self, block: &Block) -> Result<Typed, Diagnostic> {
        self.lower_block_scoped(block, false)
    }

    fn lower_block_scoped(
        &mut self,
        block: &Block,
        preserve_hyps: bool,
    ) -> Result<Typed, Diagnostic> {
        // The function body's own tail is checked against the declared result
        // while its bindings are still in scope (D-47).
        let fn_ret = self.fn_body_ret.take();
        if preserve_hyps {
            self.push_scope_preserving_hyps();
        } else {
            self.push_scope();
        }
        let mut last = Typed::unit(block.span);
        let mut diverged = false;
        for stmt in &block.stmts {
            self.ensure_open();
            last = self.lower_stmt(stmt)?;
            diverged |= matches!(last.ty.kind, TypeKind::Never);
        }
        let result = match &block.tail {
            Some(t) => {
                let r = match fn_ret.as_ref() {
                    Some(ret) => {
                        let old_function_tail = self.function_tail_fold;
                        self.function_tail_fold = preserve_hyps
                            && matches!(
                                t.kind,
                                ExprKind::Fold { .. }
                                    | ExprKind::For { .. }
                                    | ExprKind::While { .. }
                            );
                        let result = self.lower_expr_expected(t, Some(ret));
                        self.function_tail_fold = old_function_tail;
                        result?
                    }
                    None => self.lower_expr(t)?,
                };
                if let Some(ret) = &fn_ret {
                    if let Err(d) = self.check_typed(ret, &r, t) {
                        self.diags.push(d);
                    }
                }
                r
            }
            None => last,
        };
        self.pop_scope();
        if diverged {
            Ok(Typed::never(block.span))
        } else {
            Ok(result)
        }
    }

    fn lower_stmt(&mut self, stmt: &Stmt) -> Result<Typed, Diagnostic> {
        match stmt {
            Stmt::Let {
                pattern,
                ty,
                value,
                by,
                mutable,
                span,
            } => {
                if let Some(t) = ty {
                    check_literal_against(t, value)?;
                }
                let declared_mutable = *mutable;
                // A `par` introduces its lane names in the enclosing scope. If
                // this `let` pattern binds those same names, let the pattern do
                // the binding instead of declaring each name a second time.
                self.destination_pattern = Some(pattern.clone());
                let lowered = self.lower_expr_expected(value, ty.as_ref());
                self.destination_pattern = None;
                let v = lowered?;
                if let Some(t) = ty {
                    self.check_typed(t, &v, value)?;
                }
                let annotated = ty.is_some();
                let ty = ty.clone().or_else(|| {
                    if matches!(v.ty.kind, TypeKind::Unit) {
                        None
                    } else {
                        Some(v.ty.clone())
                    }
                });
                let ty = ty.unwrap_or_else(|| Type::unit(*span));
                self.bind_pattern(pattern, ty.clone(), v.op.clone(), v.label)?;
                // A view keeps its owner's bytes, so the owner's death is the view's
                // death. Recorded at the binding because that is where a place gets a
                // name to expire (D-67).
                if let (Pattern::Bind(name), Some(owner)) =
                    (pattern, Self::view_owner_of(value, &ty))
                {
                    self.mark_view(&name.name, &owner);
                }
                if let Pattern::Bind(name) = pattern {
                    if declared_mutable {
                        self.mark_mutable(&name.name, true);
                    }
                }
                let rebound = self.rebound_ghost.clone();
                self.record_value_facts(pattern, value, &ty, &rebound);
                self.link_call_result_for_value(pattern, value, &v);
                self.record_par_binding_facts(pattern, value, &v, &rebound);
                if let (true, Pattern::Bind(name)) = (annotated, pattern) {
                    self.mark_declared(&name.name);
                }
                self.record_fold_let(pattern, value, &ty, &rebound);
                self.record_fold_result_facts(pattern, &v);
                if let Some(proof) = by {
                    self.record_proof(proof);
                }
                Ok(Typed::unit(*span))
            }
            Stmt::AssignPlace {
                place,
                op,
                value,
                span,
            } => self.lower_place_assign(place, *op, value, *span),
            Stmt::Assign { name, value, span } => {
                if self.fixed.contains(&name.name) {
                    return Err(Diagnostic::new(
                        ErrorCode::Borrow,
                        *span,
                        format!("`{}` is a loop index and is not assignable", name.name),
                    )
                    .with_subcode("NOT_ASSIGNABLE"));
                }
                let existing = self.lookup(&name.name).cloned();
                // §3.4: `p = e` needs a `mut` root, and a bare local is a place
                // as much as `p.f` or `p[i]` is — the rule cannot depend on the
                // shape of the enclosing body, which is exactly how it used to
                // be missed (D-90).  Two bindings are outside its reach: a loop
                // slot the compiler declared (it is assigned by contract) and a
                // parameter (a parameter list has no `mut` position, so asking
                // for one is not something a program could satisfy).
                if let Some(b) = existing.as_ref() {
                    if !b.mutable && !b.param {
                        return Err(Diagnostic::new(
                            ErrorCode::MutBorrow,
                            name.span,
                            format!(
                                "`{}` is not declared `mut`, so it cannot be reassigned (§3.4); \
                                 declare it as `let mut {} = …`",
                                name.name, name.name
                            ),
                        )
                        .with_subcode("IMMUTABLE_PLACE"));
                    }
                    check_literal_against(&b.ty, value)?;
                }
                let v = self.lower_expr_expected(value, existing.as_ref().map(|b| &b.ty))?;
                if let Some(b) = existing.as_ref() {
                    self.check_typed(&b.ty, &v, value)?;
                }
                // Reassigning an owner replaces the storage its views point into.
                if existing.as_ref().is_some_and(|b| b.owns) {
                    self.expire_views_of(&name.name, "reassigned");
                }
                let existing = self.lookup(&name.name).cloned();
                match existing {
                    Some(b) => {
                        if b.linear && !b.moved && !b.is_state {
                            return Err(Diagnostic::new(
                                ErrorCode::Leak,
                                *span,
                                format!(
                                    "assignment replaces live own binding `{}`; consume it first",
                                    name.name
                                ),
                            )
                            .with_subcode("LEAK"));
                        }
                        let state_update = self
                            .lookup(&name.name)
                            .is_some_and(|binding| binding.is_state)
                            && self.fold_specs.last().is_some_and(|spec| {
                                spec.slots.iter().any(|slot| slot == &name.name)
                            });
                        let function_contract = self.function_contract_mentions(&name.name);
                        let loop_contract = self.loop_contract_mentions(&name.name);
                        let in_loop =
                            !self.fold_specs.is_empty() || !self.loop_invariants.is_empty();
                        if (function_contract && in_loop)
                            || (loop_contract && !state_update && !function_contract)
                        {
                            self.reject_unsupported_contract(
                                *span,
                                format!(
                                    "assignment to a binding used by a contract is outside the supported proof fragment: {}",
                                    name.name
                                ),
                            );
                            return Ok(Typed::unit(*span));
                        }
                        if function_contract || self.entry_names.contains(&name.name) {
                            // Preserve the entry/old value before invalidating
                            // the assigned name.  Entry parameters need this
                            // even when no current clause mentions them: a
                            // later branch or shadow may introduce the ghost
                            // identity used by a join.  This is not a lexical
                            // shadow and must not add a scope snapshot or a
                            // fold update record.
                            self.retire_value_facts_inner(&name.name, *span, false, false);
                        }
                        self.invalidate_value_facts(&name.name);
                        self.next_binding_generation += 1;
                        let generation = self.next_binding_generation;
                        for scope in self.env.iter_mut().rev() {
                            if let Some(entry) = scope.get_mut(&name.name) {
                                entry.generation = generation;
                                entry.op = v.op;
                                entry.ty = if entry.declared {
                                    entry.ty.clone()
                                } else {
                                    v.ty.clone()
                                };
                                entry.linear = self.table.is_linear(&entry.ty)
                                    && head_name(&entry.ty) != "?"
                                    && head_name(&entry.ty) != "FnPtr";
                                entry.owns = self.table.owns(&entry.ty);
                                entry.moved = false;
                                entry.live = entry.linear;
                                entry.label = v.label;
                                break;
                            }
                        }
                        if let Some(ty) = self.lookup(&name.name).map(|b| b.ty.clone()) {
                            self.record_assignment_value_facts(&name.name, value);
                            self.push_binding_facts(&name.name, &ty);
                        }
                        self.record_state_assign(&name.name, value, *span);
                        self.preserve_inv_at_assign(&name.name, value, *span);
                    }
                    None => {
                        return Err(self.unknown_name(&name.name, *span));
                    }
                }
                Ok(Typed::unit(*span))
            }
            Stmt::Assert { cond, by, span } => {
                let c = self.lower_expr(cond)?;
                self.check_typed(&path_type("bool", *span), &c, cond)?;
                let cond_val = self.materialise(&c);
                let tactic = by
                    .as_ref()
                    .map(|p| {
                        p.steps
                            .first()
                            .map(|s| s.name.name.clone())
                            .unwrap_or_else(|| "auto".into())
                    })
                    .unwrap_or_else(|| "auto".into());
                let conn = self.regions[self.cur].id;
                let idx = self.regions[self.index_of(conn)].instrs.len();
                self.emit_void(
                    Op::Assert {
                        tactic: tactic.clone(),
                    },
                    vec![cond_val],
                    vec![],
                );
                // Prove the asserted predicate before assuming it for the
                // rest of the region.  Passing `cs` as extra hypotheses while
                // proving `0 <= 0` would make every assertion vacuous.
                if let Some(cs) = constraints_of(cond, true) {
                    for c in &cs {
                        let g = self.make_goal(
                            c.clone(),
                            &[],
                            format!("assert at source offset {}", span.start),
                        );
                        self.obligation(
                            ObligationKind::Assert,
                            g,
                            *span,
                            &tactic,
                            Some(CertSite {
                                region: conn,
                                instr: idx,
                            }),
                        );
                    }
                    self.hyps.extend(cs);
                } else {
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Assert,
                            *span,
                            format!("assert is outside the linear fragment: {}", expr_text(cond)),
                        )
                        .with_subcode("NONLINEAR"),
                    );
                }
                Ok(Typed::unit(*span))
            }
            Stmt::Return { values, by, span } => {
                if self.ctx.last() == Some(&Ctx::Fold) || self.ctx.last() == Some(&Ctx::Loop) {
                    // `return` still exits the function, which is legal.
                }
                if let Some(p) = by {
                    self.record_proof(p);
                }
                let tuple_ret = if self.rets.len() > 1 && values.len() == 1 {
                    Some(Type::new(TypeKind::Tuple(self.rets.clone()), *span))
                } else {
                    None
                };
                let mut args = Vec::new();
                for (i, v) in values.iter().enumerate() {
                    let ret = tuple_ret.clone().or_else(|| self.rets.get(i).cloned());
                    if let Some(ret) = &ret {
                        check_literal_against(ret, v)?;
                    }
                    let t = self.lower_expr_expected(v, ret.as_ref())?;
                    if let Some(ret) = ret {
                        self.check_typed(&ret, &t, v)?;
                    }
                    if tuple_ret.is_some() && matches!(t.ty.kind, TypeKind::Tuple(_)) {
                        args.extend(self.value_list(&t));
                    } else {
                        args.push(self.materialise(&t));
                    }
                }
                if self.rets.len() != values.len()
                    && tuple_ret.is_none()
                    && !(self.rets.len() == 1 && values.len() == 1)
                    && !(self.rets.is_empty()
                        && values.len() == 1
                        && matches!(values[0].kind, ExprKind::Tuple(ref es) if es.is_empty()))
                {
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Type,
                            *span,
                            format!(
                                "return has {} value(s), but {} are declared",
                                values.len(),
                                self.rets.len()
                            ),
                        )
                        .with_subcode("TYPE_MISMATCH"),
                    );
                }
                self.check_return_ensures(values, *span);
                self.check_exit_leaks();
                let cur = self.regions[self.cur].id;
                let writebacks = self.ret_writebacks();
                self.set_term(cur, Terminator::Ret(args, writebacks));
                Ok(Typed::never(*span))
            }
            Stmt::Break { values, span } => {
                if !self.ctx.contains(&Ctx::Loop) && !self.ctx.contains(&Ctx::Fold) {
                    return Err(
                        Diagnostic::new(ErrorCode::Name, *span, "`break` outside a loop")
                            .with_subcode("TERMINATOR_CONTEXT"),
                    );
                }
                let target = match self.loop_exit {
                    Some(r) => r,
                    None => {
                        return Err(Diagnostic::new(
                            ErrorCode::Name,
                            *span,
                            "`break` has no enclosing loop region",
                        )
                        .with_subcode("TERMINATOR_CONTEXT"))
                    }
                };
                let mut args = Vec::new();
                for v in values {
                    let t = self.lower_expr(v)?;
                    args.push(self.materialise(&t));
                }
                // A `fold` exit carries its result first and the body's
                // assignments to outer bindings after it; a `break` out of the
                // body owes the same tail or the exit parameters stay unbound.
                if self.fold_specs.last().is_some_and(|s| s.kind == "fold") {
                    args.extend(self.carried_args());
                }
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Jmp { target, args });
                Ok(Typed::never(*span))
            }
            Stmt::Continue { span } => {
                if !self.ctx.contains(&Ctx::Loop) {
                    return Err(Diagnostic::new(
                        ErrorCode::Name,
                        *span,
                        "`continue` outside a loop",
                    )
                    .with_subcode("TERMINATOR_CONTEXT"));
                }
                let target = self.loop_head.ok_or_else(|| {
                    Diagnostic::new(ErrorCode::Name, *span, "`continue` has no loop head")
                        .with_subcode("TERMINATOR_CONTEXT")
                })?;
                let args = self.loop_state_args.clone();
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Jmp { target, args });
                Ok(Typed::never(*span))
            }
            Stmt::Next { assigns, span } => {
                if self.ctx.last() != Some(&Ctx::Fold) {
                    return Err(Diagnostic::new(
                        ErrorCode::Name,
                        *span,
                        "`next` outside a `fold` body",
                    )
                    .with_subcode("TERMINATOR_CONTEXT"));
                }
                let head = self.loop_head.ok_or_else(|| {
                    Diagnostic::new(ErrorCode::Name, *span, "`next` has no fold head")
                        .with_subcode("TERMINATOR_CONTEXT")
                })?;
                let slots = self
                    .fold_specs
                    .last()
                    .map(|spec| spec.slots.clone())
                    .unwrap_or_default();
                // Lower every right-hand side before selecting any state slot.
                // The environment still contains the pre-`next` values, so
                // `next x = y, y = x` is a swap even when the names are
                // reordered relative to the fold's declared state.
                let mut explicit = BTreeMap::new();
                for a in assigns {
                    let t = self.lower_expr(&a.value)?;
                    let value = self.materialise(&t);
                    explicit.insert(a.name.name.clone(), value);
                }
                let mut args = Vec::new();
                for name in &slots {
                    if let Some(value) = explicit.get(name) {
                        args.push(*value);
                        continue;
                    }
                    let Some(binding) = self.lookup(name).cloned() else {
                        continue;
                    };
                    let value = match binding.op.clone() {
                        Operand::Value(value) => value,
                        Operand::Lit(_) => self.materialise(&Typed {
                            op: binding.op,
                            ty: binding.ty,
                            label: binding.label,
                        }),
                    };
                    args.push(value);
                }
                self.fold_step(assigns, *span);
                args.extend(self.carried_args());
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Jmp { target: head, args });
                Ok(Typed::never(*span))
            }
            Stmt::Done { value, span } => {
                if self.ctx.last() != Some(&Ctx::Fold) {
                    return Err(Diagnostic::new(
                        ErrorCode::Name,
                        *span,
                        "`done` outside a `fold` body",
                    )
                    .with_subcode("TERMINATOR_CONTEXT"));
                }
                let exit = self.loop_exit.ok_or_else(|| {
                    Diagnostic::new(ErrorCode::Name, *span, "`done` has no fold exit")
                        .with_subcode("TERMINATOR_CONTEXT")
                })?;
                let expected = self.expected.clone();
                let v = self.lower_expr_expected(value, expected.as_ref())?;
                if let Some(want) = expected {
                    self.check_typed(&want, &v, value)?;
                }
                let arg = self.materialise(&v);
                let body_depth = self
                    .fold_specs
                    .last()
                    .map(|spec| spec.body_depth)
                    .unwrap_or(self.env.len());
                let local_names = self
                    .env
                    .iter()
                    .skip(body_depth.saturating_sub(1))
                    .flat_map(|scope| scope.keys().cloned())
                    .collect();
                self.fold_done_paths
                    .entry(exit)
                    .or_default()
                    .push(FoldDone {
                        value: value.clone(),
                        hyps: self.hyps.clone(),
                        ranges: self.ranges.clone(),
                        loop_invariants: self.loop_invariants.clone(),
                        local_names,
                    });
                let function_result = self
                    .fold_specs
                    .last()
                    .is_some_and(|spec| spec.function_result);
                if let Some(spec) = self.fold_specs.last_mut() {
                    spec.done_ty = Some(v.ty.clone());
                }
                if function_result {
                    // `done` is the actual function result on this path.  Check
                    // the postcondition before leaving the path's hypotheses
                    // (loop invariant and branch guards) behind.
                    self.fn_ensures_checked_at_fold_exit = true;
                    self.check_return_ensures(std::slice::from_ref(value), *span);
                }
                let cur = self.regions[self.cur].id;
                let mut args = vec![arg];
                args.extend(self.carried_args());
                self.set_term(cur, Terminator::Jmp { target: exit, args });
                Ok(Typed::never(*span))
            }
            Stmt::Yield { value, span } => {
                if self.ctx.last() != Some(&Ctx::Stream) {
                    return Err(Diagnostic::new(
                        ErrorCode::Name,
                        *span,
                        "`yield` outside a `stream fn`",
                    )
                    .with_subcode("TERMINATOR_CONTEXT"));
                }
                let expected = self.rets.first().cloned();
                let v = self.lower_expr_expected(value, expected.as_ref())?;
                if let Some(want) = expected {
                    self.check_typed(&want, &v, value)?;
                }
                let arg = self.materialise(&v);
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Yield(vec![arg]));
                Ok(Typed::never(*span))
            }
            Stmt::Stop { value, span } => {
                if self.ctx.last() != Some(&Ctx::Stream) {
                    return Err(Diagnostic::new(
                        ErrorCode::Name,
                        *span,
                        "`stop` outside a `stream fn`",
                    )
                    .with_subcode("TERMINATOR_CONTEXT"));
                }
                let expected = self.rets.first().cloned();
                let v = self.lower_expr_expected(value, expected.as_ref())?;
                if let Some(want) = expected {
                    self.check_typed(&want, &v, value)?;
                }
                let arg = self.materialise(&v);
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Stop(vec![arg]));
                Ok(Typed::never(*span))
            }
            Stmt::SendTag {
                tag,
                src,
                dst,
                span,
            } => {
                if self.ctx.last() != Some(&Ctx::Chor) {
                    return Err(Diagnostic::new(
                        ErrorCode::Name,
                        *span,
                        "`send_tag` outside a `chor fn`",
                    )
                    .with_subcode("TERMINATOR_CONTEXT"));
                }
                let s = self.lower_expr(&Expr::new(
                    ExprKind::Path {
                        path: lattice_ast::surface::Path {
                            segments: vec![src.clone()],
                            span: *span,
                        },
                        args: vec![],
                    },
                    *span,
                ))?;
                let d = self.lower_expr(&Expr::new(
                    ExprKind::Path {
                        path: lattice_ast::surface::Path {
                            segments: vec![dst.clone()],
                            span: *span,
                        },
                        args: vec![],
                    },
                    *span,
                ))?;
                let (a, b) = (self.materialise(&s), self.materialise(&d));
                self.emit_void(
                    Op::SendTag {
                        tag: tag.name.clone(),
                        src: src.name.clone(),
                        dst: dst.name.clone(),
                    },
                    vec![a, b],
                    vec![],
                );
                Ok(Typed::unit(*span))
            }
            Stmt::Expr(e) => {
                let v = self.lower_expr(e)?;
                // §4.6.5: a statement-position `par` may discard only unit
                // lane results. The tuple of all-unit lanes is also a valid
                // discard; a tuple containing a runtime value is not.
                if matches!(e.kind, ExprKind::Par { .. }) && !par_result_is_unit(&v.ty) {
                    self.par_discards.push((e.span, v.ty.describe()));
                }
                // A discarded non-unit expression is the `E7002` policy case;
                // record the fact so the gate can report it.
                if !matches!(v.ty.kind, TypeKind::Unit | TypeKind::Never)
                    && !self.in_policy_probe(e)
                {
                    self.policy_notes
                        .push((self.fn_name.clone(), "unused value".into()));
                }
                if matches!(v.ty.kind, TypeKind::Never) {
                    Ok(v)
                } else {
                    Ok(Typed::unit(e.span))
                }
            }
            Stmt::Value(e) => {
                // §3.1 (a): a block-like expression in statement position
                // without `;` is a statement whose type must be `()` or `!`.
                // A value-producing `if`/`match`/block here is a mistake the
                // spec names, so it is diagnosed rather than discarded: the
                // author almost certainly meant the value to be used.
                let v = self.lower_expr(e)?;
                match v.ty.kind {
                    TypeKind::Unit | TypeKind::Never => Ok(v),
                    _ => Err(Diagnostic::new(
                        ErrorCode::Type,
                        e.span,
                        format!(
                            "a block-like expression used as a statement must have type `()` or `!`, not `{}`",
                            v.ty.describe()
                        ),
                    )
                    .with_subcode("VALUE_STMT")),
                }
            }
        }
    }

    fn in_policy_probe(&self, _e: &Expr) -> bool {
        false
    }

    fn bind_pattern(
        &mut self,
        pattern: &Pattern,
        ty: Type,
        op: Operand,
        label: Label,
    ) -> Result<(), Diagnostic> {
        self.rebound_ghost.clear();
        self.bind_pattern_inner(pattern, ty, op, label)
    }

    fn bind_pattern_inner(
        &mut self,
        pattern: &Pattern,
        ty: Type,
        op: Operand,
        label: Label,
    ) -> Result<(), Diagnostic> {
        match pattern {
            Pattern::Bind(name) | Pattern::Ref(name) | Pattern::Own(name) => {
                if matches!(pattern, Pattern::Bind(_))
                    && self.variant_of(&Path::single(name.clone())).is_some()
                {
                    return Ok(());
                }
                let projected = match &op {
                    Operand::Value(value) if self.is_enum_projection(*value) => Some(*value),
                    _ => None,
                };
                let ty =
                    if matches!(pattern, Pattern::Own(_)) && !matches!(ty.kind, TypeKind::Own(_)) {
                        Type::new(TypeKind::Own(Box::new(ty.clone())), ty.span)
                    } else {
                        ty.clone()
                    };
                if self.lookup(&name.name).is_some() {
                    self.retire_value_facts(&name.name, name.span);
                }
                let value_ghost = match &op {
                    Operand::Value(value) => Some(format!("#v{value}")),
                    _ => None,
                };
                self.declare(&name.name, ty.clone(), op, label, false);
                self.binding_span(&name.name, name.span);
                self.push_binding_facts(&name.name, &ty);
                if let Some(projected) = projected {
                    self.add_ghost_eq(
                        LinExpr::var(ghost_name(&name.name)),
                        LinExpr::var(format!("#v{projected}")),
                    );
                }
                // A binding of a computed value *is* that value, and when the
                // value's ghost carries a bound narrower than its type's — the
                // `x & m <= m` fact (D-114) — both the equality and the bound
                // move to the name, so `let y = x & m; y as u32` and `a[y]` are
                // provable. The equality is an ordinary ghost fact, so an
                // assignment to the name retires it with everything else.
                if let Some(symbol) = value_ghost {
                    let propagated = self.ranges.get(&symbol).cloned();
                    if let (Some((type_lo, type_hi)), Some(range)) =
                        (fixed_integer_bounds(&ty), propagated)
                    {
                        let narrower = range.lo.is_some_and(|lo| lo > type_lo)
                            || range.hi.is_some_and(|hi| hi < type_hi);
                        if narrower {
                            self.add_ghost_eq(
                                LinExpr::var(ghost_name(&name.name)),
                                LinExpr::var(symbol),
                            );
                            self.ranges.insert(ghost_name(&name.name), range);
                        }
                    }
                }
            }
            Pattern::Wild(_) | Pattern::Range { .. } | Pattern::PathRange { .. } => {}
            Pattern::Lit(_, _) => {}
            Pattern::Tuple(ps, _) => {
                // A par join is not necessarily represented as a runtime tuple
                // after erasure. Keep its lane operands for source-level
                // destructuring instead of manufacturing field projections.
                let par_components = match op {
                    Operand::Value(value) => self.par_components(value),
                    Operand::Lit(_) => None,
                };
                let base = if par_components.is_some() {
                    None
                } else {
                    Some(self.materialise(&Typed {
                        op: op.clone(),
                        ty: ty.clone(),
                        label,
                    }))
                };
                // Each element is bound to *its* component type, never to the
                // tuple type: `let (rc, st, db) = f();` with `f` returning
                // `(c_int, Option[Stmt], own Db)` must not make `rc` an owned
                // `Db`-carrying tuple (that turned an `i32` into a linear value
                // and made the second use of `rc` a "double consume").
                let comps = match &ty.kind {
                    TypeKind::Tuple(ts) if ts.len() == ps.len() => Some(ts.clone()),
                    _ => None,
                };
                for (i, p) in ps.iter().enumerate() {
                    let elem_ty = comps
                        .as_ref()
                        .map(|ts| ts[i].clone())
                        .unwrap_or_else(|| ty.clone());
                    if let Some((component_op, component_ty)) = par_components
                        .as_ref()
                        .and_then(|components| components.get(i))
                        .cloned()
                    {
                        let component_ty =
                            if matches!(elem_ty.kind, TypeKind::Unit | TypeKind::Never) {
                                elem_ty
                            } else {
                                component_ty
                            };
                        self.bind_pattern_inner(p, component_ty, component_op, label)?;
                        continue;
                    }
                    // Unit/never fields have no runtime representation. Keep
                    // the source-level binding as a ghost value instead of
                    // emitting a projection into an empty aggregate.
                    if matches!(elem_ty.kind, TypeKind::Unit | TypeKind::Never) {
                        self.bind_pattern_inner(p, elem_ty, Operand::Lit(LitVal::Unit), label)?;
                        continue;
                    }
                    let v = self.emit(
                        Op::Field {
                            index: i as u32,
                            ty: type_key(&ty),
                        },
                        vec![base.ok_or_else(|| {
                            Diagnostic::new(
                                ErrorCode::Erasure,
                                ty.span,
                                "par lane component has no runtime operand".to_string(),
                            )
                            .with_subcode("PAR_COMPONENT")
                        })?],
                        vec![],
                    );
                    self.set_result_ty(v, elem_ty.clone());
                    self.bind_pattern_inner(p, elem_ty, Operand::Value(v), label)?;
                }
            }
            Pattern::Path { path, args, .. } => {
                let variant = path
                    .segments
                    .last()
                    .map(|i| i.name.clone())
                    .unwrap_or_default();
                if let Some(ps) = args {
                    let base = self.materialise(&Typed {
                        op,
                        ty: ty.clone(),
                        label,
                    });
                    // Enum payloads are typed by the variant's declaration
                    // (§4.1), not by the enum type: `Some(st)` binds a
                    // `SqliteStmt`, not an `Option[SqliteStmt]`.
                    let (fields, generics) = self
                        .table
                        .enum_for(&ty, &self.module)
                        .map(|e| {
                            let fs = e
                                .variants
                                .iter()
                                .find(|(v, _)| v == &variant)
                                .map(|(_, fs)| fs.clone())
                                .unwrap_or_default();
                            (fs, e.generics.clone())
                        })
                        .unwrap_or_default();
                    // `Some(x)` on an `Option[i64]`: the payload's type is the
                    // argument, not the declared `T` (§4.1). Use the same
                    // recursive substitution as Core inference so nested array
                    // and const-generic payloads agree with LIR erasure.
                    let substitutions: BTreeMap<String, TypeArg> = generics
                        .iter()
                        .zip(type_args(&ty))
                        .map(|(name, arg)| (name.clone(), arg.clone()))
                        .collect();
                    let fields: Vec<Type> = fields
                        .into_iter()
                        .map(|field| substitute(&field, &substitutions))
                        .collect();

                    for (i, p) in ps.iter().enumerate() {
                        let elem_ty = fields.get(i).cloned().unwrap_or_else(|| ty.clone());
                        let projected = self.emit(
                            Op::Project {
                                index: i as u32,
                                variants: 2,
                            },
                            vec![base],
                            vec![LitVal::Sym(variant.clone())],
                        );
                        self.set_result_ty(projected, elem_ty.clone());
                        self.add_ghost_eq(
                            LinExpr::var(variant_payload_ghost(base, i as u32)),
                            LinExpr::var(format!("#v{projected}")),
                        );
                        self.bind_pattern_inner(p, elem_ty, Operand::Value(projected), label)?;
                    }
                }
            }
            Pattern::Struct { path, fields, .. } => {
                let base = self.materialise(&Typed {
                    op,
                    ty: ty.clone(),
                    label,
                });
                let variant = path.segments.last().map(|id| id.name.clone());
                let named_payload = variant.clone().and_then(|variant| {
                    self.table.enum_for(&ty, &self.module).and_then(|info| {
                        info.variant_fields
                            .get(&variant)
                            .map(|fields| (fields.clone(), info.generics.clone()))
                    })
                });
                if let Some((payload_fields, generics)) = named_payload {
                    let subs: BTreeMap<String, TypeArg> = generics
                        .iter()
                        .zip(type_args(&ty))
                        .map(|(name, arg)| (name.clone(), arg.clone()))
                        .collect();
                    for (name, pattern) in fields {
                        let index = payload_fields
                            .iter()
                            .position(|(field, _)| field == &name.name)
                            .unwrap_or(0);
                        let field_ty = payload_fields
                            .get(index)
                            .map(|(_, ty)| substitute(ty, &subs))
                            .unwrap_or_else(|| ty.clone());
                        let projected = self.emit_typed(
                            Op::Project {
                                index: index as u32,
                                variants: 2,
                            },
                            vec![base],
                            variant.clone().into_iter().map(LitVal::Sym).collect(),
                            field_ty.clone(),
                        );
                        let pattern = pattern
                            .clone()
                            .unwrap_or_else(|| Pattern::Bind(name.clone()));
                        self.bind_pattern_inner(
                            &pattern,
                            field_ty,
                            Operand::Value(projected),
                            label,
                        )?;
                    }
                    return Ok(());
                }
                let struct_fields = self
                    .table
                    .struct_for(&ty, &self.module)
                    .map(|s| (s.fields.clone(), s.generic_arities.clone()))
                    .unwrap_or_default();
                let subs = struct_fields
                    .1
                    .iter()
                    .zip(type_args(&ty).iter())
                    .map(|(n, a)| (n.clone(), a.clone()))
                    .collect();
                for (name, p) in fields {
                    let index = struct_fields
                        .0
                        .iter()
                        .position(|(n, _)| n == &name.name)
                        .unwrap_or(0) as u32;
                    let field_ty = struct_fields
                        .0
                        .get(index as usize)
                        .map(|(_, t)| substitute(t, &subs))
                        .unwrap_or_else(|| ty.clone());
                    let v = self.emit_typed(
                        Op::Field {
                            index,
                            ty: type_key(&ty),
                        },
                        vec![base],
                        vec![LitVal::Sym(name.name.clone())],
                        field_ty.clone(),
                    );
                    let p = p.clone().unwrap_or_else(|| Pattern::Bind(name.clone()));
                    self.bind_pattern_inner(&p, field_ty, Operand::Value(v), label)?;
                }
            }
        }
        Ok(())
    }

    fn record_proof(&mut self, proof: &lattice_ast::surface::Proof) {
        for step in &proof.steps {
            if !matches!(
                step.name.name.as_str(),
                "lia" | "bit" | "set" | "arr" | "sep" | "cong" | "cost" | "auto" | "induction"
            ) {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Proof,
                        step.name.span,
                        format!("unknown tactic `{}`", step.name.name),
                    )
                    .with_subcode("UNKNOWN_TACTIC"),
                );
            }
        }
    }
}

/// Whether a `par` result contains no runtime value. For multiple lanes the
/// result is a tuple in lane order, so every component must be unit/never.
fn par_result_is_unit(ty: &Type) -> bool {
    fn unit_or_never(ty: &Type) -> bool {
        matches!(ty.kind, TypeKind::Unit | TypeKind::Never)
    }
    unit_or_never(ty)
        || matches!(&ty.kind, TypeKind::Tuple(fields) if fields.iter().all(unit_or_never))
}

/// Names bound by a pattern, used only to coalesce a `par` lane binding with
/// the surrounding destructuring pattern. Variant names are not value bindings
/// and are deliberately not included.
fn pattern_binding_names(pattern: &lattice_ast::surface::Pattern, out: &mut BTreeSet<String>) {
    use lattice_ast::surface::Pattern;
    match pattern {
        Pattern::Bind(id) | Pattern::Ref(id) | Pattern::Own(id) => {
            out.insert(id.name.clone());
        }
        Pattern::Tuple(patterns, _) => {
            for pattern in patterns {
                pattern_binding_names(pattern, out);
            }
        }
        Pattern::Path { args, .. } => {
            if let Some(args) = args {
                for pattern in args {
                    pattern_binding_names(pattern, out);
                }
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, pattern) in fields {
                if let Some(pattern) = pattern {
                    pattern_binding_names(pattern, out);
                }
            }
        }
        Pattern::Range { lo, hi, .. } => {
            pattern_binding_names(lo, out);
            pattern_binding_names(hi, out);
        }
        Pattern::Wild(_) | Pattern::Lit(_, _) | Pattern::PathRange { .. } => {}
    }
}

impl<'a> Lowerer<'a> {
    fn lower_call_argument(
        &mut self,
        e: &Expr,
        expected: Option<&Type>,
    ) -> Result<Typed, Diagnostic> {
        // §4.2: passing an existing `&mut T` to a `&mut T` parameter is an
        // implicit reborrow, not a move. Keep ordinary path lowering (and thus
        // `let r2 = r;`) as a move; only call arguments get this exception.
        let reborrow = match (&e.kind, expected.map(|t| &t.kind)) {
            (ExprKind::Path { path, args }, Some(TypeKind::Borrow { mutable: true, .. }))
                if args.is_empty() && path.segments.len() == 1 =>
            {
                let name = &path.segments[0].name;
                self.lookup(name)
                    .is_some_and(|b| matches!(b.ty.kind, TypeKind::Borrow { mutable: true, .. }))
            }
            _ => false,
        };
        if reborrow {
            let ExprKind::Path { path, .. } = &e.kind else {
                unreachable!()
            };
            return self.use_binding(&path.segments[0].name, e.span, false);
        }
        self.lower_expr_expected(e, expected)
    }

    /// The `Result`/`Option` shape that a `?`/`try` operand must have, derived
    /// from the expression's expected type and the enclosing function's
    /// declared return type.
    ///
    /// `let o: Outer = try from_json(s) else |e| …` states the *ok* type, not
    /// the operand's type. Without this, a generic whose only occurrence is
    /// the result (`from_json[T]`) cannot be inferred at all and the raw
    /// template `T` reaches the derived-schema validation.
    fn propagate_operand_type(&self, span: Span, open_error: bool) -> Option<Type> {
        let want = self.expected.clone()?;
        let ret_head = self.ret_ty.first().map(head_name).unwrap_or_default();
        if head_name(&want) == ret_head {
            return None;
        }
        // `try … else` handles the error itself, so the operand's error type is
        // free when the function does not return `Result`/`Option`. `?` hands
        // it to the caller, so only the function's own error type is right.
        let error = match (ret_head.as_str(), open_error) {
            ("Result", _) => crate::types::type_args(self.ret_ty.first()?)
                .get(1)
                .cloned()?,
            (_, true) => TypeArg::Type(path_type("?", span)),
            _ => return None,
        };
        if ret_head == "Option" {
            return Some(named_type("Option", vec![TypeArg::Type(want)], span));
        }
        Some(named_type("Result", vec![TypeArg::Type(want), error], span))
    }

    fn lower_expr_expected(
        &mut self,
        e: &Expr,
        expected: Option<&Type>,
    ) -> Result<Typed, Diagnostic> {
        let old = self.expected.clone();
        // An unannotated `let` or a nested expression with no formal type is
        // its own inference context. In particular, the return type of an outer
        // fold must not become the expected type of a nested fold's `done`.
        self.expected = expected.cloned();
        let result = self.lower_expr(e);
        self.expected = old;
        result
    }

    fn lower_expr(&mut self, e: &Expr) -> Result<Typed, Diagnostic> {
        // §7.1: an `unsafe` block was lowered as a plain block. The oracle's
        // trust was claimed, nothing was checked differently, and the
        // certificate did not mention it. Refuse it until §7.1 exists (D-87,
        // DIRECTION §10.5).
        if let ExprKind::UnsafeBlock(_) = &e.kind {
            return Err(Diagnostic::new(
                ErrorCode::RawEscape,
                e.span,
                "an `unsafe` block is §7.1 surface and this build has no semantics for it \
                 (D-87): the block would be checked as ordinary safe code, so the guarantee it \
                 names would be claimed and not proved. Remove the block; safe code needs no \
                 oracle"
                    .to_string(),
            )
            .with_subcode("RAW_ESCAPE"));
        }
        // Destination patterns apply only to the top-level `par` being lowered.
        // Taking the option here also prevents a nested `par` in a call or
        // tuple from accidentally inheriting its parent's pattern.
        let par_destination = if matches!(&e.kind, ExprKind::Par { .. }) {
            self.destination_pattern.take()
        } else {
            self.destination_pattern.take();
            None
        };
        match &e.kind {
            ExprKind::Array { elems } => self.lower_array_literal(elems, e.span),
            ExprKind::Lit(l) => {
                let mut t = self.lower_lit(l, e.span);
                if let (
                    Lit::Int {
                        value,
                        suffix: None,
                    },
                    Some(want),
                ) = (l, &self.expected)
                {
                    if scalar_primitive(want).is_some()
                        && (crate::types::is_integer_name(&head_name(want)) || is_float(want))
                    {
                        t.ty = want.clone();
                        if is_float(want) {
                            t.op = Operand::Lit(LitVal::Float(*value as f64));
                        }
                    }
                }
                if let (Lit::Float { suffix: None, .. }, Some(want)) = (l, &self.expected) {
                    if is_float(want) {
                        t.ty = want.clone();
                    }
                }
                Ok(t)
            }
            ExprKind::Path { path, args } => {
                if let Some(seg) = path.segments.last() {
                    match seg.name.as_str() {
                        "true" => {
                            return Ok(Typed::lit(LitVal::Bool(true), path_type("bool", e.span)))
                        }
                        "false" => {
                            return Ok(Typed::lit(LitVal::Bool(false), path_type("bool", e.span)))
                        }
                        _ => {}
                    }
                }
                if let Some((ty, value)) = primitive_bound(path, args) {
                    return Ok(Typed::lit(LitVal::Int(value), path_type(&ty, e.span)));
                }
                let name = path
                    .segments
                    .first()
                    .map(|i| i.name.clone())
                    .unwrap_or_default();
                if path.segments.len() == 1 && self.lookup(&name).is_some() {
                    let consumed = self.lookup(&name).is_some_and(|b| b.linear);
                    return self.use_binding(&name, e.span, consumed);
                }
                if let Some((en, vn)) = self.variant_of(path) {
                    return self.lower_variant_call(&en, &vn, &[], args, e.span);
                }
                if let Some(ty) = self.table.constant(&self.module, path) {
                    // An integer constant is its value, everywhere: a symbol here
                    // would leave `ret` opaque to the solver, so `requires x <= M`
                    // would say nothing about the number `M` stands for (D-74).
                    // The substitution is by path, not by segment count: a library
                    // module constant named by its full path (`std::numeric::U64_MAX`,
                    // D-115) is the same integer as the imported bare name, and a
                    // symbolic literal for it would compare unequal to its own value.
                    if let Some(value) = self.table.const_value(&self.module, path) {
                        return Ok(Typed::lit(LitVal::Int(value), ty.clone()));
                    }
                    if let Some(expr) = self.table.assoc_const(&self.module, path).cloned() {
                        if let Some(value) = self.table.eval_const_expr(&expr, &self.module) {
                            return Ok(Typed::lit(LitVal::Int(value), ty.clone()));
                        }
                        // An aggregate associated constant (`Duration::ZERO`)
                        // has no backend-buildable symbol literal: materialise
                        // its declared value at the use site, exactly as if
                        // the use site had written the literal itself.
                        return self.lower_expr(&expr);
                    }
                    return Ok(Typed {
                        op: Operand::Lit(LitVal::Sym(path.text())),
                        ty: ty.clone(),
                        label: Label::Public,
                    });
                }
                if let Some(sig) = self
                    .table
                    .function(&self.module, path)
                    .or_else(|| self.table.standard_in(&self.module, path))
                {
                    // A named function used as a value is a zero-capture
                    // closure (D-93): `MakeClosure` with no operands, not a
                    // symbol literal — a symbol has no environment block to
                    // call through, and erasure would have to guess the
                    // signature the table already knows.
                    let names: Vec<String> = sig.generics.iter().map(|g| g.name()).collect();
                    let mut subs = self.generic_substitutions(sig, args, &[], None);
                    // `let f: FnPtr[u64] = identity;` and passing `identity`
                    // where a `FnPtr[u64]` is expected both name the result
                    // type a generic function value is instantiated at; a
                    // bare `let f = identity;` leaves it to the first call
                    // through `f` (patched in `lower_indirect_call`).
                    if let Some(expected) = self.expected.clone() {
                        let expected = expected.strip_mode().clone();
                        if head_name(&expected) == "FnPtr" {
                            if let Some(TypeArg::Type(exp_ret)) =
                                type_args(&expected).first().cloned()
                            {
                                infer_types(&sig.ret, &exp_ret, &names, &mut subs);
                            }
                        }
                    }
                    let explicit: Vec<TypeArg> = names
                        .iter()
                        .map(|n| {
                            subs.get(n)
                                .cloned()
                                .unwrap_or_else(|| TypeArg::Type(path_type(n, e.span)))
                        })
                        .collect();
                    let (ret, instantiated) = self.instantiate(sig, &explicit, &[], None);
                    let params: Vec<Type> = instantiated
                        .into_iter()
                        .map(|t| t.unwrap_or_else(|| path_type("?", e.span)))
                        .collect();
                    let ty = named_type("FnPtr", vec![TypeArg::Type(ret.clone())], e.span);
                    let v = self.emit_typed(
                        Op::MakeClosure {
                            target: sig.symbol.clone(),
                        },
                        vec![],
                        vec![],
                        ty.clone(),
                    );
                    self.annotate_closure_value(v, params, ret, ty.clone(), subs);
                    self.closure_targets
                        .insert(v, (sig.symbol.clone(), 0, names));
                    return Ok(Typed {
                        op: Operand::Value(v),
                        ty,
                        label: Label::Public,
                    });
                }
                if path.segments.len() > 1 && self.table.external(&self.module, path) {
                    return Ok(Typed {
                        op: Operand::Lit(LitVal::Sym(path.text())),
                        ty: path_type("?", e.span),
                        label: Label::Public,
                    });
                }
                let _args = args;
                Err(self.unknown_name(&path.text(), e.span))
            }
            ExprKind::Block(b) => self.lower_block(b),
            ExprKind::UnsafeBlock(b) => self.lower_block(b),
            ExprKind::Tuple(es) => {
                let mut tys = Vec::new();
                let mut ops = Vec::new();
                let mut label = Label::Public;
                let expected = self.expected.clone();
                for (i, x) in es.iter().enumerate() {
                    let formal = expected.as_ref().and_then(|t| match &t.kind {
                        TypeKind::Tuple(ts) => ts.get(i),
                        _ => None,
                    });
                    let t = self.lower_expr_expected(x, formal)?;
                    label = label.join(t.label);
                    tys.push(t.ty.clone());
                    ops.push(self.materialise(&t));
                }
                if es.is_empty() {
                    return Ok(Typed::unit(e.span));
                }
                let v = self.emit(Op::Tuple(es.len() as u32), ops, vec![]);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: Type::new(TypeKind::Tuple(tys), e.span),
                    label,
                })
            }
            // D-44: an unsuffixed integer constant expression whose value is
            // negative is an `i64` constant. Unsuffixed literals default to
            // `u64`, so `-1` would otherwise be a checked `u64` negation and trap.
            ExprKind::Unary { .. } | ExprKind::Binary { .. } if matches!(const_int(e), Some(v) if v < 0) =>
            {
                let v = const_int(e).unwrap_or(0);
                let ty = self
                    .expected
                    .as_ref()
                    .filter(|t| {
                        matches!(
                            head_name(t).as_str(),
                            "i8" | "i16" | "i32" | "i64" | "c_int" | "c_long" | "c_ssize_t"
                        )
                    })
                    .cloned()
                    .unwrap_or_else(|| path_type("i64", e.span));
                Ok(Typed::lit(LitVal::Int(v), ty))
            }
            ExprKind::Unary { op, expr } => self.lower_unary(op, expr, e.span),
            ExprKind::Binary { op, lhs, rhs } => self.lower_binary(op, lhs, rhs, e.span),
            ExprKind::Cast { expr, ty } => {
                let t = self.lower_expr(expr)?;
                // `p as u64` with `p: &u8` casts the *value* the borrow stands
                // for: §3.1 has no dereference, and a borrow of a `Copy` scalar
                // is the scalar (`read_through`). Without this the cast's source
                // was the borrow's own key (`&u8`), which no LIR scalar answers
                // to, so the erased cast claimed 64 bits while its operand was an
                // `i8`: the identity cast emitted `add i64 %v0, 0` and clang
                // rejected the module (E5005), and the float/integer *kind* of the
                // cast was picked from the borrow too (`&f32 as f64` read as an
                // integer cast).
                let t = read_through(&t);
                // Between byte and text views a cast is a reinterpretation,
                // not a conversion: the two share a layout but not a
                // validity proof, and the erased cast silently produced a
                // wrong (empty) view (D-123). Bytes become text only
                // through validation (`str::from_utf8`); the reverse
                // direction spells `as_bytes`/`as_str` borrows instead.
                let is_str_ref = |x: &Type| {
                    matches!(&x.kind, TypeKind::Borrow { inner, .. }
                        if matches!(&inner.kind, TypeKind::Path { path, .. }
                            if path.segments.last().is_some_and(|s| s.name == "str")))
                };
                let is_byte_slice = |x: &Type| {
                    matches!(&x.kind, TypeKind::Borrow { inner, .. }
                        if matches!(&inner.kind, TypeKind::Slice(e) if head_name(e) == "u8"))
                };
                if (is_str_ref(ty) && is_byte_slice(&t.ty))
                    || (is_byte_slice(ty) && is_str_ref(&t.ty))
                {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        e.span,
                        format!(
                            "`{} as {}` reinterprets between bytes and text without validation; \
                             spell `str::from_utf8(..)` for bytes→text (the `as &str` cast has \
                             no correct lowering today, D-123)",
                            type_key(&t.ty),
                            type_key(ty),
                        ),
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let from = type_key(&t.ty);
                let to = type_key(ty);
                let kind = if is_float(&t.ty) && is_float(ty) {
                    lattice_ast::core::CastKind::Bitcast
                } else if is_float(&t.ty) {
                    lattice_ast::core::CastKind::FloatToIntSat
                } else if is_float(ty) {
                    lattice_ast::core::CastKind::IntToFloat
                } else {
                    lattice_ast::core::CastKind::IntToInt
                };
                let operand = self.materialise(&t);
                let v = self.emit(
                    Op::Cast {
                        kind,
                        from: from.clone(),
                        to: to.clone(),
                    },
                    vec![operand],
                    vec![],
                );
                // Narrowing casts generate a range obligation (§5).
                if let (Some(fb), Some(tb)) = (int_bits(&t.ty), int_bits(ty)) {
                    if fb > tb {
                        let var = format!("#cast{}", self.obligations);
                        let limit = if head_name(ty).starts_with('u') {
                            (1i128 << tb) - 1
                        } else {
                            (1i128 << (tb - 1)) - 1
                        };
                        // Stated over the *source's* ghost when the source is a
                        // plain variable: the SSA result's own ghost (`#v…`) is not
                        // equated with it, so a bound that came from `requires`, from
                        // the enclosing `if`, or from the mask a fold keeps its
                        // accumulator under was invisible — and then no narrowing
                        // cast could be discharged at all, not even
                        // `requires x <= 4294967295u64; x as u32` (D-113).
                        let subject = lin_of(expr)
                            .filter(is_plain_variable)
                            .unwrap_or_else(|| LinExpr::var(ty_var(&t)));
                        let concl = subject.sub(&LinExpr::constant(limit));
                        let g =
                            self.make_goal(concl, &[], format!("narrowing cast {from} -> {to}"));
                        self.obligation(ObligationKind::Cast, g, e.span, "bit", None);
                        let _ = var;
                    }
                }
                // Keep the source-level cast ghost connected to the SSA result.
                // The facts added here are after the cast's own obligation, so
                // they cannot be used to discharge that obligation circularly.
                let integer_result = fixed_integer_bounds(ty).is_some()
                    || matches!(head_name(ty).as_str(), "Nat" | "Int");
                if integer_result {
                    let result_symbol = format!("#v{v}");
                    let cast_symbol = cast_ghost_name(e, expr, ty);
                    self.push_value_range_facts(result_symbol.clone(), ty);
                    self.push_value_range_facts(cast_symbol.clone(), ty);
                    let source_linear = lin_of(expr);
                    let source_constant = match &t.op {
                        Operand::Lit(LitVal::Int(value)) => Some(*value),
                        _ => source_linear.as_ref().and_then(|linear| {
                            self.resolve_linear_form(linear.clone()).as_constant()
                        }),
                    };
                    match kind {
                        lattice_ast::core::CastKind::IntToInt => {
                            if fixed_integer_bounds(ty).is_some() {
                                if let Some(value) = source_constant {
                                    if let Some(wrapped) = wrap_int_constant(value, ty) {
                                        self.add_ghost_eq(
                                            LinExpr::var(cast_symbol.clone()),
                                            LinExpr::constant(wrapped),
                                        );
                                    }
                                } else if integer_cast_preserves_value(&t.ty, ty) {
                                    if let Some(source) = source_linear {
                                        self.add_ghost_eq(
                                            LinExpr::var(cast_symbol.clone()),
                                            source,
                                        );
                                    }
                                }
                            } else if integer_cast_preserves_value(&t.ty, ty) {
                                if let Some(source) = source_linear {
                                    self.add_ghost_eq(LinExpr::var(cast_symbol.clone()), source);
                                }
                            }
                        }
                        lattice_ast::core::CastKind::FloatToIntSat => {
                            if let Some(value) = self.float_constant(&t) {
                                if let Some(result) = float_to_int_sat(value, ty) {
                                    self.add_ghost_eq(
                                        LinExpr::var(cast_symbol.clone()),
                                        LinExpr::constant(result),
                                    );
                                }
                            }
                        }
                        _ => {}
                    }
                    self.add_ghost_eq(LinExpr::var(result_symbol), LinExpr::var(cast_symbol));
                }
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: ty.clone(),
                    label: t.label,
                })
            }
            ExprKind::Call { callee, args } => self.lower_call(callee, args, e.span),
            ExprKind::MethodCall {
                recv,
                name,
                args,
                call_args,
            } => self.lower_method(recv, &name.name, args, call_args, e.span),
            ExprKind::Field { recv, name } => self.lower_field(recv, &name.name, e.span, false),
            ExprKind::TupleIndex { recv, index } => {
                let t = match &recv.kind {
                    ExprKind::Path { path, args }
                        if args.is_empty()
                            && path.segments.len() == 1
                            && self.lookup(&path.segments[0].name).is_some() =>
                    {
                        self.use_binding(
                            &path.segments[0].name,
                            recv.span,
                            *index == 0
                                && self.lookup(&path.segments[0].name).is_some_and(|b| {
                                    b.owns
                                        && self.table.opaque_types.contains_key(&head_name(&b.ty))
                                }),
                        )?
                    }
                    _ => self.lower_expr(recv)?,
                };
                let base = self.materialise(&t);
                let ty = match &t.ty.strip_mode().kind {
                    TypeKind::Tuple(ts) => match ts.get(*index as usize) {
                        Some(t) => t.clone(),
                        None => {
                            return Err(Diagnostic::new(
                                ErrorCode::Type,
                                e.span,
                                format!(
                                    "tuple has {} element(s), index {index} is out of bounds",
                                    ts.len()
                                ),
                            )
                            .with_subcode("TYPE_MISMATCH"))
                        }
                    },
                    _ if *index == 0 && self.table.opaque_types.contains_key(&head_name(&t.ty)) => {
                        let repr = self.table.opaque_types[&head_name(&t.ty)].clone();
                        if matches!(t.ty.kind, TypeKind::Own(_)) {
                            Type::new(TypeKind::Own(Box::new(repr)), e.span)
                        } else {
                            repr
                        }
                    }
                    _ if self.table.opaque_types.contains_key(&head_name(&t.ty)) => {
                        return Err(Diagnostic::new(
                            ErrorCode::Type,
                            e.span,
                            format!("opaque type `{}` has only element 0", head_name(&t.ty)),
                        )
                        .with_subcode("TYPE_MISMATCH"))
                    }
                    _ if !self.unknown_type(&t.ty)
                        && (scalar_primitive(&t.ty).is_some()
                            || self.table.struct_for(&t.ty, &self.module).is_some()
                            || self.table.enum_for(&t.ty, &self.module).is_some()) =>
                    {
                        return Err(Diagnostic::new(
                            ErrorCode::Type,
                            e.span,
                            format!("type `{}` does not support tuple indexing", type_key(&t.ty)),
                        )
                        .with_subcode("TYPE_MISMATCH"));
                    }
                    _ => path_type("?", e.span),
                };
                let v = self.emit_typed(
                    Op::Field {
                        index: *index,
                        ty: type_key(&t.ty),
                    },
                    vec![base],
                    vec![],
                    ty.clone(),
                );
                self.push_value_range_facts(format!("#field({}, {})", expr_text(recv), index), &ty);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty,
                    label: t.label,
                })
            }
            ExprKind::Index {
                recv,
                index,
                range_end,
                ty_arg,
            } => self.lower_index(recv, index, range_end, ty_arg, e.span),
            ExprKind::StructLit {
                path,
                args,
                fields,
                base,
            } => {
                let mut args = args.clone();
                let head = path
                    .segments
                    .last()
                    .map(|i| i.name.clone())
                    .unwrap_or_default();
                let segs: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
                let info = self.table.struct_for_segments(&segs, &self.module).cloned();
                if info.is_none() {
                    if let Some((en, vn)) = self.variant_of(path) {
                        let named = self
                            .table
                            .enum_for_name(&en, &self.module)
                            .and_then(|info| info.variant_fields.get(&vn))
                            .is_some();
                        if named {
                            return self.lower_named_variant(
                                &en,
                                &vn,
                                &args,
                                fields,
                                base.as_deref(),
                                e.span,
                            );
                        }
                    }
                    if self.table.constructor(path).is_none() {
                        return Err(self.unknown_name(&path.text(), e.span));
                    }
                }
                if args.is_empty() {
                    if let Some(want) = &self.expected {
                        if head_name(want) == head {
                            args = type_args(want).to_vec();
                        }
                    }
                }
                let names = info
                    .as_ref()
                    .map(|s| s.generic_arities.clone())
                    .unwrap_or_default();
                let mut subs = names
                    .iter()
                    .zip(args.iter())
                    .map(|(n, a)| (n.clone(), a.clone()))
                    .collect::<BTreeMap<_, _>>();
                let mut label = Label::Public;
                let mut ops = Vec::new();
                for f in fields {
                    let declared = info.as_ref().and_then(|s| {
                        s.fields
                            .iter()
                            .find(|(n, _)| n == &f.name.name)
                            .map(|(_, t)| t)
                    });
                    if info.is_some() && declared.is_none() {
                        return Err(Diagnostic::new(
                            ErrorCode::Type,
                            f.name.span,
                            format!("unknown field `{}` on `{head}`", f.name.name),
                        )
                        .with_subcode("TYPE_MISMATCH"));
                    }
                    let ft = declared.map(|t| substitute(t, &subs));
                    let t = self.lower_expr_expected(&f.value, ft.as_ref())?;
                    if let Some(ft) = ft {
                        self.check_typed(&ft, &t, &f.value)?;
                    }
                    if let Some(declared) = declared {
                        infer_types(declared, &t.ty, &names, &mut subs);
                    }
                    label = label.join(t.label);
                    ops.push(self.materialise(&t));
                }
                if !names.is_empty() {
                    args = names
                        .iter()
                        .map(|n| {
                            subs.get(n)
                                .cloned()
                                .unwrap_or_else(|| TypeArg::Type(path_type("?", e.span)))
                        })
                        .collect();
                }
                let ty = Type::new(
                    TypeKind::Path {
                        path: path.clone(),
                        args,
                    },
                    e.span,
                );
                if let Some(b) = base {
                    let t = self.lower_expr(b)?;
                    self.check_typed(&ty, &t, b)?;
                    label = label.join(t.label);
                    ops.push(self.materialise(&t));
                }
                let v = self.emit_typed(
                    Op::Construct {
                        ty: head,
                        variant: None,
                        arity: fields.len() as u32,
                    },
                    ops,
                    vec![],
                    ty.clone(),
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty,
                    label,
                })
            }
            ExprKind::If {
                cond,
                then_block,
                else_block,
            } => self.lower_if(cond, then_block, else_block.as_deref(), e.span),
            ExprKind::Match { scrutinee, arms } => self.lower_match(scrutinee, arms, e.span),
            ExprKind::For {
                var,
                lo,
                hi,
                state,
                inv,
                body,
            } => self.lower_for(var, lo, hi, state, inv.as_deref(), body, e.span),
            ExprKind::While {
                cond,
                state,
                meas,
                inv,
                init_by,
                body,
                else_block,
            } => self.lower_while(
                cond,
                state,
                meas.as_ref(),
                inv.as_deref(),
                init_by.as_ref(),
                body,
                else_block.as_ref(),
                e.span,
            ),
            ExprKind::Fold {
                state,
                meas,
                inv,
                init_by,
                body,
            } => self.lower_fold(
                state,
                meas.as_ref(),
                inv.as_deref(),
                init_by.as_ref(),
                body,
                e.span,
            ),
            ExprKind::Step { src, dst, body } => self.lower_step(src, dst, body, e.span),
            ExprKind::Par { with, lanes } => {
                self.lower_par(with.as_ref(), lanes, par_destination.as_ref(), e.span)
            }
            ExprKind::Closure {
                is_async,
                is_move,
                params,
                ret,
                body,
            } => self.lower_closure(*is_async, *is_move, params, ret.as_ref(), body, e.span),
            ExprKind::TryElse {
                expr,
                pattern,
                handler,
            } => {
                let want = self.propagate_operand_type(e.span, true);
                let t = match &want {
                    Some(want) => self.lower_expr_expected(expr, Some(want))?,
                    None => self.lower_expr(expr)?,
                };
                if !self.unknown_type(&t.ty)
                    && !matches!(head_name(&t.ty).as_str(), "Result" | "Option")
                {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        expr.span,
                        format!(
                            "`try` requires `Result` or `Option`, got `{}`",
                            type_key(&t.ty)
                        ),
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let base = self.materialise(&t);
                let (ok_ty, err_ty) = match (&t.ty.kind, head_name(&t.ty).as_str()) {
                    (TypeKind::Path { args, .. }, "Result") => (
                        args.first()
                            .and_then(|a| match a {
                                TypeArg::Type(t) => Some(t.clone()),
                                _ => None,
                            })
                            .unwrap_or_else(|| path_type("?", e.span)),
                        args.get(1)
                            .and_then(|a| match a {
                                TypeArg::Type(t) => Some(t.clone()),
                                _ => None,
                            })
                            .unwrap_or_else(|| path_type("?", e.span)),
                    ),
                    (TypeKind::Path { args, .. }, "Option") => (
                        args.first()
                            .and_then(|a| match a {
                                TypeArg::Type(t) => Some(t.clone()),
                                _ => None,
                            })
                            .unwrap_or_else(|| path_type("?", e.span)),
                        Type::unit(e.span),
                    ),
                    _ => (path_type("?", e.span), path_type("?", e.span)),
                };
                let okv = self.emit(
                    Op::Project {
                        index: 0,
                        variants: 2,
                    },
                    vec![base],
                    vec![LitVal::Sym(
                        if head_name(&t.ty) == "Option" {
                            "Some"
                        } else {
                            "Ok"
                        }
                        .into(),
                    )],
                );
                let errv = self.emit(
                    Op::Project {
                        // `Project.index` is the payload field, not the enum
                        // variant number.  Both `Ok` and `Err` therefore use
                        // payload zero; the `Err` literal selects the variant.
                        index: 0,
                        variants: 2,
                    },
                    vec![base],
                    vec![LitVal::Sym("Err".into())],
                );
                self.set_result_ty(okv, ok_ty.clone());
                self.set_result_ty(errv, err_ty.clone());
                let join = self.new_region("try.join");
                let ok_reg = self.new_region("try.ok");
                let err_reg = self.new_region("try.err");
                let cur = self.regions[self.cur].id;
                let tag = self.emit_to(
                    cur,
                    Op::Field {
                        index: 0,
                        ty: "variant".into(),
                    },
                    vec![base],
                    vec![],
                );
                let tag_name = if head_name(&t.ty) == "Option" {
                    "Some"
                } else {
                    "Ok"
                };
                let sym = self.sym_operand(tag_name, e.span);
                let is_ok = self.emit_to(
                    cur,
                    Op::Cmp(lattice_ast::core::CmpPred::Eq),
                    vec![tag, sym],
                    vec![],
                );
                self.set_term(
                    cur,
                    Terminator::Br {
                        cond: is_ok,
                        then_args: vec![],
                        then_region: ok_reg,
                        else_args: vec![],
                        else_region: err_reg,
                    },
                );
                let saved = self.env.clone();
                let saved_hyps = self.hyps.clone();
                let saved_ranges = self.ranges.clone();
                let saved_contract_defs = self.contract_defs.clone();
                let saved_quantified_requires = self.quantified_requires.clone();
                let saved_entry_ghost = self.entry_ghost.clone();
                self.cur = self.index_of(err_reg);
                self.hyps.assign(saved_hyps.clone());
                self.ranges = saved_ranges.clone();
                self.contract_defs = saved_contract_defs.clone();
                self.quantified_requires = saved_quantified_requires.clone();
                self.push_scope();
                if let Some(p) = pattern {
                    self.bind_pattern(p, err_ty, Operand::Value(errv), t.label)?;
                }
                let hv = self.lower_block(handler)?;
                self.materialise_arm_literals(&saved);
                self.pop_scope();
                let handler_end = self.regions[self.cur].id;
                let handler_open = matches!(self.current_term(), Terminator::Unreachable)
                    && !matches!(hv.ty.kind, TypeKind::Never);
                let handler_env = self.env.clone();
                let handler_context = (
                    self.hyps.clone(),
                    self.ranges.clone(),
                    self.contract_defs.clone(),
                    self.quantified_requires.clone(),
                );
                let harg = if handler_open {
                    Some(self.materialise(&hv))
                } else {
                    None
                };
                let handler_edge = harg.map(|arg| (handler_end, arg));
                if let Some(arg) = harg {
                    self.set_term(
                        handler_end,
                        Terminator::Jmp {
                            target: join,
                            args: vec![arg],
                        },
                    );
                }
                self.env = merge_branch_envs(
                    &saved,
                    &[(true, saved.clone()), (handler_open, handler_env.clone())],
                );
                // The success edge starts with the context before the handler;
                // the handler edge may have refined or changed it.  Only facts
                // present in both continuing contexts are valid at the join.
                if handler_open {
                    let mut contexts = vec![
                        (
                            saved_hyps.clone(),
                            saved_ranges.clone(),
                            saved_contract_defs.clone(),
                            saved_quantified_requires.clone(),
                        ),
                        handler_context,
                    ];
                    self.preserve_entry_facts_for_join(
                        &saved_hyps,
                        &saved_ranges,
                        &saved_quantified_requires,
                        &saved_entry_ghost,
                        &mut contexts,
                    );
                    let success = &contexts[0];
                    let handler = &contexts[1];
                    self.hyps = success
                        .0
                        .iter()
                        .filter(|h| handler.0.contains(h))
                        .cloned()
                        .collect();
                    self.ranges = success
                        .1
                        .iter()
                        .filter(|(key, range)| handler.1.get(*key) == Some(*range))
                        .map(|(key, range)| (key.clone(), range.clone()))
                        .collect();
                    self.contract_defs =
                        intersect_contract_defs(&[success.2.clone(), handler.2.clone()]);
                    self.quantified_requires =
                        intersect_exprs(&[success.3.clone(), handler.3.clone()]);
                } else {
                    self.hyps.assign(saved_hyps);
                    self.ranges = saved_ranges;
                    self.contract_defs = saved_contract_defs;
                    self.quantified_requires = saved_quantified_requires;
                }
                self.cur = self.index_of(ok_reg);
                self.set_term(
                    ok_reg,
                    Terminator::Jmp {
                        target: join,
                        args: vec![okv],
                    },
                );
                self.cur = self.index_of(join);
                let ty = if handler_open && !self.types_match(&ok_ty, &hv.ty) {
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Type,
                            handler.span,
                            format!(
                                "try success and handler have different types: `{}` and `{}`",
                                type_key(&ok_ty),
                                type_key(&hv.ty)
                            ),
                        )
                        .with_subcode("TYPE_MISMATCH"),
                    );
                    merge_type(&ok_ty, &hv.ty, e.span)
                } else if handler_open {
                    merge_type(&ok_ty, &hv.ty, e.span)
                } else {
                    ok_ty
                };
                let pv = self.fresh_value();
                self.regions[self.cur].params.push((pv, ty.clone()));

                let mut edges = vec![(ok_reg, vec![okv])];
                if let Some((region, arg)) = handler_edge {
                    edges.push((region, vec![arg]));
                }
                let mut phis: Vec<(String, Type, ValueId, Vec<ValueId>)> = Vec::new();
                if handler_open {
                    for (i, scope) in saved.iter().enumerate() {
                        for (name, base) in scope {
                            let success =
                                saved.get(i).and_then(|s| s.get(name)).map(|b| b.op.clone());
                            let handler = handler_env
                                .get(i)
                                .and_then(|s| s.get(name))
                                .map(|b| b.op.clone());
                            let (Some(success), Some(handler)) = (success, handler) else {
                                continue;
                            };
                            if success == handler {
                                continue;
                            }
                            let mut values = Vec::new();
                            for (region, op) in [(ok_reg, success), (handler_end, handler)] {
                                self.cur = self.index_of(region);
                                values.push(self.materialise(&Typed {
                                    op,
                                    ty: base.ty.clone(),
                                    label: base.label,
                                }));
                            }
                            let phi = self.fresh_value();
                            phis.push((name.clone(), base.ty.clone(), phi, values));
                        }
                    }
                }
                phis.sort_by(|a, b| a.0.cmp(&b.0));
                self.cur = self.index_of(join);
                for (name, binding_ty, phi, values) in &phis {
                    self.regions[self.cur]
                        .params
                        .push((*phi, binding_ty.clone()));
                    for ((region, args), value) in edges.iter_mut().zip(values.iter()) {
                        args.push(*value);
                        let index = self.index_of(*region);
                        if let Terminator::Jmp {
                            args: term_args, ..
                        } = &mut self.regions[index].term
                        {
                            *term_args = args.clone();
                        }
                    }
                    for scope in self.env.iter_mut() {
                        if let Some(bind) = scope.get_mut(name) {
                            bind.op = Operand::Value(*phi);
                        }
                    }
                }
                Ok(Typed {
                    op: Operand::Value(pv),
                    ty,
                    label: t.label.join(hv.label),
                })
            }
            ExprKind::Propagate(inner) => {
                if !self.ctx.contains(&Ctx::Fn) {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        e.span,
                        "`?` is only valid in a function returning Result/Option",
                    )
                    .with_subcode("PROPAGATE_CONTEXT"));
                }
                if self.ret_ty.is_empty() {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        e.span,
                        "`?` in a function without a return type",
                    )
                    .with_subcode("PROPAGATE_CONTEXT"));
                }
                let want = self.propagate_operand_type(e.span, false);
                let t = match &want {
                    Some(want) => self.lower_expr_expected(inner, Some(want))?,
                    None => self.lower_expr(inner)?,
                };
                // §3.3: `E2 == E`, or `E2: From[E]`. A `From` impl cannot be
                // written in the surface grammar yet (`ImplDecl` takes a bare
                // `Path` as trait, §3.1), so a mismatch between two known,
                // distinct nominal error types has no conversion and is
                // rejected. Aliases and generic parameters are not compared.
                // Set when the error must be converted through `From::from`.
                let mut convert: Option<String> = None;
                if let (Some(e1), Some(e2)) = (
                    result_error_name(&t.ty),
                    self.ret_ty.first().and_then(result_error_name),
                ) {
                    let nominal = |n: &str| {
                        self.table.struct_for_name(n, &self.module).is_some()
                            || self.table.enum_for_name(n, &self.module).is_some()
                    };
                    if e1 != e2 && nominal(&e1) && nominal(&e2) {
                        if self.table.from_impls.contains(&(e2.clone(), e1.clone())) {
                            convert = Some(e2.clone());
                        } else {
                            return Err(Diagnostic::new(
                                ErrorCode::Type,
                                e.span,
                                format!(
                                    "`?` cannot propagate error `{e1}` as `{e2}`: the function's error type must equal it or implement `From[{e1}]` (SPEC §3.3)"
                                ),
                            )
                            .with_subcode("PROPAGATE_ERROR"));
                        }
                    }
                }
                let ret_enum = self.ret_ty.first().map(head_name).unwrap_or_default();
                let ret_ty = self
                    .ret_ty
                    .first()
                    .cloned()
                    .unwrap_or_else(|| Type::unit(e.span));
                let base = self.materialise(&t);
                let ok_tag = if head_name(&t.ty) == "Option" {
                    "Some"
                } else {
                    "Ok"
                };
                let tagv = self.emit(
                    Op::Field {
                        index: 0,
                        ty: "variant".to_string(),
                    },
                    vec![base],
                    vec![],
                );
                let okt = self.sym_operand(ok_tag, e.span);
                let cont = self.new_region("prop.ok");
                let err_reg = self.new_region("prop.err");
                let cur = self.regions[self.cur].id;
                let is_ok = self.emit_to(
                    cur,
                    Op::Cmp(lattice_ast::core::CmpPred::Eq),
                    vec![tagv, okt],
                    vec![],
                );
                self.set_term(
                    cur,
                    Terminator::Br {
                        cond: is_ok,
                        then_args: vec![],
                        then_region: cont,
                        else_args: vec![],
                        else_region: err_reg,
                    },
                );
                let inner_ty = match &t.ty.kind {
                    TypeKind::Path { args, .. } => args
                        .first()
                        .and_then(|a| match a {
                            TypeArg::Type(x) => Some(x.clone()),
                            _ => None,
                        })
                        .unwrap_or_else(|| Type::unit(e.span)),
                    _ => Type::unit(e.span),
                };
                self.cur = self.index_of(err_reg);
                // Same error type: the failing value already has the return
                // type. Otherwise `Err(From::from(payload))` (§3.3).
                match &convert {
                    None => self.set_term(err_reg, Terminator::Ret(vec![base], Vec::new())),
                    Some(dst) => {
                        self.cur = self.index_of(err_reg);
                        let src_ty = result_error_name(&t.ty).unwrap_or_default();
                        let payload = self.emit(
                            Op::Project {
                                index: 0,
                                variants: 2,
                            },
                            vec![base],
                            vec![LitVal::Sym("Err".into())],
                        );
                        let source_error_ty = match &t.ty.kind {
                            TypeKind::Path { args, .. } => args.get(1).and_then(|a| match a {
                                TypeArg::Type(ty) => Some(ty.clone()),
                                _ => None,
                            }),
                            _ => None,
                        }
                        .unwrap_or_else(|| path_type(&src_ty, e.span));
                        self.set_result_ty(payload, source_error_ty.clone());
                        let converted = self.emit(
                            Op::Call {
                                target: CallTarget::Builtin(method_symbol(
                                    dst,
                                    "from",
                                    Some(&src_ty),
                                )),
                                nargs: 1,
                            },
                            vec![payload],
                            vec![],
                        );
                        let err = self.construct_variant_typed(
                            &ret_enum,
                            "Err",
                            ret_ty,
                            vec![converted],
                            Label::Public,
                            e.span,
                        );
                        let errv = self.materialise(&err);
                        self.set_term(err_reg, Terminator::Ret(vec![errv], Vec::new()));
                    }
                }
                // The payload exists only on the success path (`None` has none).
                self.cur = self.index_of(cont);
                let okv = self.emit(
                    Op::Project {
                        index: 0,
                        variants: 2,
                    },
                    vec![base],
                    vec![LitVal::Sym(
                        if head_name(&t.ty) == "Option" {
                            "Some"
                        } else {
                            "Ok"
                        }
                        .into(),
                    )],
                );
                self.set_result_ty(okv, inner_ty.clone());
                Ok(Typed {
                    op: Operand::Value(okv),
                    ty: inner_ty,
                    label: t.label,
                })
            }
            // §4.6.3: `.await` is not an operator of this language. There are
            // no futures and no executor; the surface is refused wherever it
            // appears rather than lowered to a poll nobody drives.
            ExprKind::Await(_) => Err(Diagnostic::new(
                ErrorCode::Concurrency,
                e.span,
                "`.await` has no meaning in this language (SPEC §4.6.3): \
                 there are no futures and no executor. Call the blocking \
                 form instead (§12.2), or move the work to a thread (§4.6.2)",
            )
            .with_subcode("ASYNC_EXPRESSION")),
            ExprKind::MacroCall { name, tokens, .. } => {
                // The five builtin formatting forms are not user macros: the
                // parser validates them at the literal (§3.4) and this pass
                // expands them into `String` assembly and one write (§12.2).
                if lattice_parser::builtin_fmt::is_builtin(&name.name) {
                    return self.lower_builtin_fmt(name, tokens, e.span);
                }
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Macro,
                        name.span,
                        format!("macro `{}` was not expanded before lowering", name.name),
                    )
                    .with_subcode("UNEXPANDED"),
                );
                Ok(Typed::unit(e.span))
            }
            ExprKind::Builtin(b) => self.lower_builtin(b, e.span),
            ExprKind::Quantified { .. } | ExprKind::Implies { .. } => {
                // Quantifiers and implications are proof expressions, not
                // runtime boolean values.  In particular, do not turn an
                // unsupported proof expression into `true`: that would turn a
                // rejected obligation into a successful one (D-60).
                Err(Diagnostic::new(
                    ErrorCode::NotCopy,
                    e.span,
                    format!(
                        "quantified/implication expression is outside the supported runtime fragment: {}",
                        expr_text(e)
                    ),
                )
                .with_subcode("UNPROVABLE"))
            }
        }
    }

    fn lower_lit(&mut self, l: &Lit, span: Span) -> Typed {
        match l {
            Lit::Int { value, suffix } => {
                let ty = match suffix.as_deref() {
                    Some("u8") => "u8",
                    Some("u16") => "u16",
                    Some("u32") => "u32",
                    Some("u64") | Some("usize") => "u64",
                    Some("i8") => "i8",
                    Some("i16") => "i16",
                    Some("i32") => "i32",
                    Some("i64") | Some("isize") => "i64",
                    _ => "u64",
                };
                Typed::lit(LitVal::Int(*value), path_type(ty, span))
            }
            Lit::Float { value, suffix } => {
                let ty = match suffix.as_deref() {
                    Some("f16") => "f16",
                    Some("bf16") => "bf16",
                    Some("f32") => "f32",
                    _ => "f64",
                };
                Typed::lit(LitVal::Float(*value), path_type(ty, span))
            }
            Lit::Bool(b) => Typed::lit(LitVal::Bool(*b), path_type("bool", span)),
            Lit::Str(s) => Typed::lit(
                LitVal::Str(s.clone()),
                borrowed_type(path_type("str", span), span),
            ),
            Lit::ByteStr(b) => Typed::lit(
                LitVal::Bytes(b.clone()),
                borrowed_type(
                    Type::new(TypeKind::Slice(Box::new(path_type("u8", span))), span),
                    span,
                ),
            ),
            Lit::Char(c) => Typed::lit(LitVal::Char(*c), path_type("char", span)),
            Lit::Hash(h) => Typed::lit(
                LitVal::Hash(h.clone()),
                borrowed_type(path_type("str", span), span),
            ),
            Lit::HashIdent(h) => Typed::lit(
                LitVal::Sym(h.clone()),
                borrowed_type(path_type("str", span), span),
            ),
        }
    }

    fn lower_unary(&mut self, op: &UnOp, expr: &Expr, span: Span) -> Result<Typed, Diagnostic> {
        let t = match op {
            UnOp::Deref | UnOp::MutRef => self.lower_borrowed_receiver(expr)?,
            _ => self.lower_expr(expr)?,
        };
        match op {
            UnOp::Neg => {
                let operand = self.materialise(&t);
                let ty = t.ty.clone();
                let site = CertSite {
                    region: self.regions[self.cur].id,
                    instr: self.regions[self.cur].instrs.len(),
                };
                if !is_float(&ty) {
                    self.overflow_obligation(&t, expr, operand, span, site);
                }
                let v = self.emit(
                    if is_float(&ty) {
                        Op::FNeg(float_of(&ty))
                    } else {
                        Op::Neg { ty: scalar_of(&ty) }
                    },
                    vec![operand],
                    vec![],
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty,
                    label: t.label,
                })
            }
            UnOp::Not => {
                self.check_typed(&path_type("bool", span), &t, expr)?;
                let operand = self.materialise(&t);
                let v = self.emit(Op::Not, vec![operand], vec![]);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("bool", span),
                    label: t.label,
                })
            }
            UnOp::Deref | UnOp::MutRef => {
                let ty = match &t.ty.kind {
                    TypeKind::Borrow { mutable: false, .. } if *op == UnOp::Deref => t.ty.clone(),
                    TypeKind::Borrow { .. } if *op == UnOp::MutRef => t.ty.clone(),
                    TypeKind::Own(inner) => Type::new(
                        TypeKind::Borrow {
                            lifetime: None,
                            mutable: *op == UnOp::MutRef,
                            inner: inner.clone(),
                        },
                        span,
                    ),
                    _ => Type::new(
                        TypeKind::Borrow {
                            lifetime: None,
                            mutable: *op == UnOp::MutRef,
                            inner: Box::new(t.ty.clone()),
                        },
                        span,
                    ),
                };
                // A `&mut` of a *projection* (`&mut h.inner`, `&mut xs[i]`)
                // is only sound when the value sits at a stable address in both
                // executors. An addressable value (`Arr`, `String`, `Vec`, a
                // buffer) already is one, so passing the projection by value is
                // passing the handle. Anything else is a copy in the callee
                // while native writes through a pointer into the caller's
                // storage: refuse it instead of letting the executors disagree
                // (DEVIATIONS D-79).
                if *op == UnOp::MutRef {
                    let whole_value = matches!(
                        &expr.kind,
                        ExprKind::Path { path, args }
                            if args.is_empty() && path.segments.len() == 1
                    ) || matches!(
                        &expr.kind,
                        ExprKind::Unary {
                            op: UnOp::Deref,
                            ..
                        }
                    );
                    if !whole_value {
                        if let TypeKind::Borrow { inner, .. } = &ty.kind {
                            if !self.value_has_address(inner) {
                                return Err(Diagnostic::new(
                                    ErrorCode::MutBorrow,
                                    span,
                                    format!(
                                        "`&mut` of a projection has no address for `{}`: a write \
                                         through this borrow would stay in the callee's copy \
                                         while native writes into `{}` itself (DEVIATIONS D-79). \
                                         {}",
                                        inner.describe(),
                                        expr_text(expr),
                                        self.projection_borrow_hint(inner)
                                    ),
                                )
                                .with_subcode("THROUGH_BORROW"));
                            }
                        }
                    }
                }
                Ok(Typed {
                    op: t.op,
                    ty,
                    label: t.label,
                })
            }
        }
    }

    /// Recover a float constant through the pure operations used by literal
    /// lowering.  In particular, unary minus is an `FNeg` SSA instruction,
    /// not a `LitVal::Float`, so handling only the latter would miss ordinary
    /// negative float casts.  Other operations remain uninterpreted.
    fn float_constant(&self, typed: &Typed) -> Option<f64> {
        fn resolve(
            lowerer: &Lowerer<'_>,
            value: ValueId,
            visiting: &mut BTreeSet<ValueId>,
        ) -> Option<f64> {
            if !visiting.insert(value) {
                return None;
            }
            let ins = lowerer.instruction_of(value)?;
            let result = match &ins.op {
                Op::Ghost { .. } => match ins.lits.first() {
                    Some(LitVal::Float(value)) => Some(*value),
                    _ => None,
                },
                Op::FNeg(_) => ins
                    .operands
                    .first()
                    .and_then(|operand| resolve(lowerer, *operand, visiting))
                    .map(|value| -value),
                _ => None,
            };
            visiting.remove(&value);
            result
        }

        let value = match &typed.op {
            Operand::Lit(LitVal::Float(value)) => *value,
            Operand::Value(value) => resolve(self, *value, &mut BTreeSet::new())?,
            _ => return None,
        };
        // A literal is stored as f64 in the AST, but an f32 binding rounds it
        // before the cast.  Without this rounding the verifier can prove a
        // different integer than the VM produces.  f16/bf16 rounding is not
        // implemented by the VM's scalar cast path, so stay uninterpreted there.
        match head_name(&typed.ty).as_str() {
            "f32" => Some(value as f32 as f64),
            "f64" => Some(value),
            _ => None,
        }
    }

    /// Linearise an operand for an arithmetic obligation, including the
    /// truncating-division facts needed to reason about expressions such as
    /// `lo + (hi - lo) / 2`.  A fresh quotient is useful only together with its
    /// reconstruction and sign-specific bounds; otherwise the SSA fallback is used.
    ///
    /// Each `require` alternative is extended with the *same* local context.
    /// Alternative cases are never concatenated, and an empty alternative set
    /// does not manufacture a sign assumption.
    /// Recover the right-hand side of an equality hypothesis `name = rhs`.
    /// Equalities are stored as two checked inequalities, so requiring both
    /// orientations avoids turning an ordinary one-sided bound into an
    /// assumption.  The returned form can still contain other variables;
    /// `resolve_linear_form` substitutes a variable only after the complete
    /// chain reduces to a constant.
    fn equality_rhs(&self, name: &str) -> Option<LinExpr> {
        let mut fallback = None;
        for position in self.hyps.positions(name).iter().copied() {
            let hypothesis = &self.hyps[position];
            if hypothesis.coeffs.get(name) != Some(&1) {
                continue;
            }
            if !self.hyps.contains_negation_at(position) {
                continue;
            }
            // Destination linking may add `x = field` before the contract's
            // `field = constant`.  Prefer the constant equation so resolving
            // `x` does not get stuck on the linking cycle. `name - hypothesis`
            // has no variables left exactly when the hypothesis mentions nothing
            // but `name`, so that case needs no subtraction at all.
            if hypothesis.coeffs.len() == 1 {
                return hypothesis.constant.checked_neg().map(LinExpr::constant);
            }
            if fallback.is_none() {
                fallback = LinExpr::var(name).checked_sub(hypothesis);
            }
        }
        fallback
    }

    /// Use only equalities already present in the path-sensitive hypotheses.
    /// In particular, a direct call's explicit `ensures` can reduce a result
    /// to a constant for an immediate arithmetic parent expression.  Do not
    /// infer facts from an arbitrary callee body, and do not substitute a
    /// non-constant expression whose range or sign facts would be lost.
    fn resolve_linear_form(&self, expr: LinExpr) -> LinExpr {
        fn resolve(
            lowerer: &Lowerer<'_>,
            mut expr: LinExpr,
            visiting: &mut BTreeSet<String>,
            depth: u32,
        ) -> LinExpr {
            if depth == 0 {
                return expr;
            }
            let names: Vec<String> = expr.coeffs.keys().cloned().collect();
            for name in names {
                if visiting.contains(&name) {
                    continue;
                }
                let Some(rhs) = lowerer.equality_rhs(&name) else {
                    continue;
                };
                visiting.insert(name.clone());
                let rhs = resolve(lowerer, rhs, visiting, depth - 1);
                visiting.remove(&name);
                // Only constants may cross the SSA boundary here.  General
                // substitution of loop/arithmetic expressions can hide the sign
                // and range facts needed to justify the checked parent operation.
                if !rhs.coeffs.is_empty() {
                    continue;
                }
                // `checked_substitute` applies the occurrence coefficient
                // itself. Do not scale `rhs` here as well: doing both would
                // turn, for example, `2*x` into `4*rhs`.
                if let Some(replaced) = expr.checked_substitute(&name, &rhs) {
                    expr = replaced;
                }
            }
            expr
        }

        resolve(self, expr, &mut BTreeSet::new(), 32)
    }

    fn arithmetic_operand(&self, expr: &Expr, fallback: LinExpr) -> (LinExpr, Vec<LinExpr>) {
        // A pure `let` definition is an expression, not an additional
        // assumption.  Inline it for the obligation so a local such as
        // `m = lo + (hi-lo)/2` does not hide the quotient facts behind two
        // equality hypotheses.  Assignment invalidation and shadow versioning
        // are already handled by `contract_defs`; the visited set makes a
        // malformed cycle conservatively fall back to the SSA variable.
        let mut expr = expr.clone();
        let mut visited = BTreeSet::new();
        while let ExprKind::Path { path, args } = &expr.kind {
            if !args.is_empty() || path.segments.len() != 1 {
                break;
            }
            let name = &path.segments[0].name;
            if !visited.insert(name.clone()) {
                break;
            }
            let Some(definition) = self.contract_defs.get(name).cloned() else {
                break;
            };
            expr = definition;
        }
        let expr = &expr;
        // The context is only needed to decide the sign of a division, and a
        // division is rare. It used to be cloned for every operand of every
        // arithmetic operation — two full copies of the hypothesis list per
        // `a + b` — so the cost of `lat check` followed the program prefix again
        // through the back door (D-72). It is built on first use now, and never
        // for an expression without a division.
        let contexts: std::cell::RefCell<Option<Vec<Vec<LinExpr>>>> = std::cell::RefCell::new(None);
        let mut axioms = Vec::new();
        let rewritten = div_rewrite_with_sign(expr, &mut axioms, &|num| {
            let mut slot = contexts.borrow_mut();
            let built = slot.get_or_insert_with(|| {
                let mut out: Vec<Vec<LinExpr>> = self
                    .require_cases
                    .iter()
                    .map(|case| {
                        let mut context = self.hyps.clone();
                        context.extend(case.iter().cloned());
                        context
                    })
                    .collect();
                if out.is_empty() {
                    out.push(self.hyps.clone());
                }
                out
            });
            division_sign_across(num, built)
        });
        match rewritten.and_then(|e| lin_of(&e)) {
            Some(linear) => (self.resolve_linear_form(linear), axioms),
            None => (self.resolve_linear_form(fallback), Vec::new()),
        }
    }

    fn overflow_obligation(
        &mut self,
        t: &Typed,
        expr: &Expr,
        operand: ValueId,
        span: Span,
        site: CertSite,
    ) {
        // Negation is `0 - x`.  Keep the operand expression in the goal: the
        // SSA result has no range hypothesis yet, and using its own range would
        // make the overflow check vacuous.  In particular, `i64::MIN` must not
        // silently wrap to itself.
        let fallback = LinExpr::var(format!("#v{operand}"));
        let (operand_expr, axioms) = self.arithmetic_operand(expr, fallback);
        self.checked_arithmetic_goals(
            ArithKind::Sub,
            LinExpr::constant(0),
            operand_expr,
            &t.ty,
            span,
            site,
            &axioms,
        );
    }

    /// The two operands of a binary operator, converted to a common type.
    ///
    /// A conversion is an explicit `Op::Cast` in Core, so every consumer sees the
    /// same widths: erasure types the instruction, the VM truncates/extends, and
    /// the backend emits `zext`/`sext`/`trunc` instead of an ill-typed `add`.
    fn unify_operands(&mut self, a: &Typed, b: &Typed, span: Span) -> (ValueId, ValueId, Type) {
        // `x + 1` with `x: &u64` reads the value: the borrow of a `Copy` scalar
        // is the scalar itself, so this re-labels the operand and emits no
        // instruction (DEVIATIONS D-79).
        let (a, b) = (&read_through(a), &read_through(b));
        // §2: an unsuffixed literal is a typing variable solved by its context.
        // `a + 1` with `a: u32` therefore runs at `u32` — taking the literal's
        // default `i64` as the common type would widen the whole expression and
        // return `i64` from a function declared `-> u32`.
        //
        // A *float* literal is not an integer context: `a < 2.5` with `a: u64`
        // must compare at `f64`, or `2.5` becomes `2` and the answer is wrong.
        let literal = |t: &Typed| -> Option<bool> {
            match &t.op {
                Operand::Lit(LitVal::Int(_)) => Some(false),
                Operand::Lit(LitVal::Float(_)) => Some(true),
                _ => None,
            }
        };
        let (la, lb) = (literal(a), literal(b));
        if la.is_some() || lb.is_some() {
            // Literal against literal keeps the defaults; otherwise the target is
            // the non-literal side's type, or a float when either side is one.
            let target = if la == Some(true) || lb == Some(true) {
                if is_float(&a.ty) {
                    a.ty.clone()
                } else if is_float(&b.ty) {
                    b.ty.clone()
                } else {
                    path_type("f64", span)
                }
            } else if la.is_some() {
                b.ty.clone()
            } else {
                a.ty.clone()
            };
            if !(la.is_some() && lb.is_some() && !is_float(&target)) {
                let ao = self.coerce_to(a, &target);
                let bo = self.coerce_to(b, &target);
                return (ao, bo, target);
            }
        }
        match common_numeric(&a.ty, &b.ty, span) {
            Some(t) if type_key(&t) != type_key(&a.ty) || type_key(&t) != type_key(&b.ty) => {
                let ao = self.coerce_to(a, &t);
                let bo = self.coerce_to(b, &t);
                (ao, bo, t)
            }
            _ => (self.materialise(a), self.materialise(b), a.ty.clone()),
        }
    }

    /// The value an obligation should talk about.
    ///
    /// A widening cast is the identity on values, and the hypotheses a proof has
    /// (`requires b < 64`, the loop bounds) are stated about the *operand*.
    /// Referring to the cast's result instead would leave the goal without its
    /// hypotheses: `a << b` with `b: u32` and `requires b < 64` became
    /// unprovable the moment the widened operand was named in the goal.
    fn obligation_var(&self, t: &Typed, unified: ValueId) -> ValueId {
        match t.op {
            Operand::Value(v) => v,
            _ => unified,
        }
    }

    /// Materialise `t` as a value of type `to`, inserting a cast when the type
    /// differs. Literals get the cast too: an unsuffixed literal is typed by its
    /// context (§2), and erasure types a bare constant `i64` by default.
    fn coerce_to(&mut self, t: &Typed, to: &Type) -> ValueId {
        let from = type_key(&t.ty);
        let target = type_key(to);
        let op = self.materialise(t);
        if from == target {
            return op;
        }
        let kind = if is_float(&t.ty) && is_float(to) {
            lattice_ast::core::CastKind::Bitcast
        } else if is_float(&t.ty) {
            lattice_ast::core::CastKind::FloatToIntSat
        } else if is_float(to) {
            lattice_ast::core::CastKind::IntToFloat
        } else {
            lattice_ast::core::CastKind::IntToInt
        };
        let v = self.emit(
            Op::Cast {
                kind,
                from,
                to: target,
            },
            vec![op],
            vec![],
        );
        self.value_ty.insert(v, to.clone());
        v
    }

    fn check_binary(&self, op: &BinOp, a: &Typed, b: &Typed, span: Span) -> Result<(), Diagnostic> {
        // The operands are checked under the scalars their borrows stand for:
        // `x + 1` with `x: &u64` is arithmetic on the value the borrow reads
        // (DEVIATIONS D-79).
        let (a, b) = (&read_through(a), &read_through(b));
        if self.unknown_type(&a.ty) || self.unknown_type(&b.ty) {
            return Ok(());
        }
        let numeric = |t: &Type| {
            scalar_primitive(t).is_some_and(|n| n != "bool" && n != "char")
                || matches!(head_name(t).as_str(), "Fin" | "Nat" | "Int")
        };
        let integer = |t: &Type| int_bits(t).is_some();
        let valid = match op {
            BinOp::And | BinOp::Or => head_name(&a.ty) == "bool" && head_name(&b.ty) == "bool",
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div | BinOp::Rem => {
                numeric(&a.ty) && numeric(&b.ty)
            }
            BinOp::Shl | BinOp::Shr | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                integer(&a.ty) && integer(&b.ty)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                (numeric(&a.ty) && numeric(&b.ty)) || self.types_match(&a.ty, &b.ty)
            }
            BinOp::In => elem_of(&b.ty).is_none_or(|t| self.types_match(&t, &a.ty)),
        };
        if valid {
            Ok(())
        } else {
            Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!(
                    "operator `{op:?}` is not valid for `{}` and `{}`",
                    type_key(&a.ty),
                    type_key(&b.ty)
                ),
            )
            .with_subcode("TYPE_MISMATCH"))
        }
    }

    /// Check the mathematical result of a linear integer operation before
    /// emitting its Core instruction.  The result does not yet have a range
    /// hypothesis; both endpoints are goals over the operands instead.
    #[allow(clippy::too_many_arguments)] // the operation site and operand context are explicit
    fn checked_arithmetic_goals(
        &mut self,
        kind: ArithKind,
        lhs: LinExpr,
        rhs: LinExpr,
        ty: &Type,
        span: Span,
        site: CertSite,
        extra: &[LinExpr],
    ) {
        let Some((minimum, maximum)) = fixed_integer_bounds(ty) else {
            self.reject_unsupported_contract(span, "integer width is not representable".into());
            return;
        };
        let value = match kind {
            ArithKind::Add => lhs.checked_add(&rhs),
            ArithKind::Sub => lhs.checked_sub(&rhs),
            ArithKind::Mul => match (lhs.as_constant(), rhs.as_constant()) {
                (Some(k), _) => rhs.checked_scale(k),
                (_, Some(k)) => lhs.checked_scale(k),
                _ => None,
            },
        };
        let Some(value) = value else {
            // Multiplication of two non-constant operands is outside the
            // linear fragment. This is an operational check, not a contractual
            // rejection: retain the checked operation and make its fallback an
            // explicit trap (§3.3/H-1).
            self.traps.insert((site.region, site.instr));
            return;
        };
        let Some(upper) = value.clone().checked_sub(&LinExpr::constant(maximum)) else {
            self.reject_unsupported_contract(span, "checked upper bound overflowed".into());
            return;
        };
        let Some(lower) = LinExpr::constant(minimum).checked_sub(&value) else {
            self.reject_unsupported_contract(span, "checked lower bound overflowed".into());
            return;
        };
        for (conclusion, endpoint) in [(upper, "upper"), (lower, "lower")] {
            let goal = self.make_goal(
                conclusion,
                extra,
                format!("checked {kind:?} {endpoint} bound"),
            );
            self.obligation(ObligationKind::Overflow, goal, span, "lia", Some(site));
        }
    }

    /// Lower `Place AssignOp Expr ";"` (§3.1, §3.4).
    ///
    /// The place is walked once: field reads and the index `Op::Read` are
    /// emitted here, so an index subexpression is evaluated exactly once even
    /// for a compound operator, and the §3.3 obligations of `p[i]` are
    /// discharged by the same code that guards a read. The store then rebuilds
    /// the aggregate outwards — `Op::FieldSet` for a field, `Op::Write` for an
    /// index — and the root binding is rebound to the outermost result, which is
    /// what makes the update visible to the rest of the function.
    ///
    /// `xs[i] = e` on a vector is the exception: one call into the runtime, no
    /// rebinding (`lower_vector_element_assign`).
    ///
    /// Whether this assignment lands inside a vector instead of in the binding.
    ///
    /// `v[i] = e` on a `Vec` is the runtime element store: the handle is the same
    /// value afterwards, so the root binding is not rebound (D-98). Every other
    /// place does rebind it — a plain `v = e`, `s.f = e`, and `a[i] = e` on an
    /// array, which is rebuilt out of its parts — so this is exactly the fast path
    /// `lower_place_assign` takes, and nothing else.
    fn is_vector_element_store(&self, place: &lattice_ast::surface::Place) -> bool {
        let Some(binding) = self.lookup(&place.root.name) else {
            return false;
        };
        let shape = match &binding.ty.kind {
            TypeKind::Borrow {
                mutable: true,
                inner,
                ..
            } => (**inner).clone(),
            _ => binding.ty.clone(),
        };
        vec_element(&shape).is_some()
            && matches!(
                place.steps.as_slice(),
                [lattice_ast::surface::PlaceStep::Index(_)]
            )
    }

    /// Lower `xs[i] = e` on a `Vec[T]` (DEVIATIONS D-98 point 2).
    ///
    /// The element write is a store into the object the handle already names, so
    /// nothing is rebuilt and the binding keeps its value — which is exactly why
    /// this is not the generic place path: that one ends by rebinding the root to
    /// a reassembled aggregate (§3.4), and a vector has no reassembly. The store
    /// seen through a `&mut Vec[T]` parameter therefore reaches the caller, which
    /// a rebound handle would not.
    ///
    /// An element that owns a value is refused: replacing it would have to run
    /// the element's `Free` first, and the runtime cannot call a program's glue
    /// (`docs/BENCH.md` §2.24 records the same boundary for `Vec`'s `drop`).
    fn lower_vector_element_assign(
        &mut self,
        root: &str,
        root_span: Span,
        elem_ty: &Type,
        index: &Expr,
        value: &Expr,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        // The element is overwritten in place, so whatever the old one owned is
        // released by the same store — and the runtime cannot run that release for
        // a `String`, a `Vec` or a nominal type with its own `Free`, exactly as it
        // cannot for an element of a freed vector (§2.24, D-01.2). Only a `Copy`
        // element owns nothing, so only a `Copy` element may be replaced.
        if self.element_kind(elem_ty) != Some(0) {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!(
                    "`{root}[i] = e` cannot replace an element that owns a value (`{}`): the \
                     store would have to release the old one, and the runtime has no `Free` \
                     glue for an element. `remove` the old element and `insert`/`push` the new \
                     one instead (§12.2, DEVIATIONS D-98)",
                    elem_ty.describe()
                ),
            )
            .with_subcode("VEC_ELEMENT"));
        }
        // §3.4: "`e` is evaluated first" — before the place's projections, so a
        // printing value and a printing index keep that order.
        let written = self.lower_expr_expected(value, Some(elem_ty))?;
        let written = self.materialise(&written);
        let base = self.use_binding(root, root_span, false)?;
        let prefix = Expr::new(
            ExprKind::Path {
                path: Path::new(
                    vec![lattice_ast::surface::Ident {
                        name: root.to_string(),
                        span: root_span,
                    }],
                    root_span,
                ),
                args: Vec::new(),
            },
            root_span,
        );
        let parts = self.lower_index_parts(&prefix, Some(base), index, &None, &None, span)?;
        let IndexPlace::Element {
            base,
            index: index_value,
            elem_ty: placed,
            vec,
            ..
        } = parts
        else {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                index.span,
                "a slice view is not an assignable place: `p[lo..hi] = e` has no element to \
                 store into",
            )
            .with_subcode("NOT_ASSIGNABLE"));
        };
        if !vec {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!("`{root}` is not a vector, so `{root}[i] = e` has no runtime store"),
            )
            .with_subcode("VEC_ELEMENT"));
        }
        let _ = placed;
        self.emit_void(
            Op::Call {
                target: CallTarget::Builtin("__lat_vec_set".to_string()),
                nargs: 3,
            },
            vec![base, index_value, written],
            vec![],
        );
        // The handle and the length are the same; what the elements answer is
        // not, so only the length facts survive the store.
        self.invalidate_element_facts(root);
        Ok(Typed::unit(span))
    }

    fn lower_place_assign(
        &mut self,
        place: &lattice_ast::surface::Place,
        op: lattice_ast::surface::AssignOp,
        value: &Expr,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        // The step contract, re-checked at the one site every place
        // store passes through (the body scanner already stated it):
        // the source is never written, the destination only at `dst.col[i]`.
        if let Some(ctx) = self.step_ctxs.last().cloned() {
            let columns: Vec<String> = ctx.cols.iter().map(|c| c.name.clone()).collect();
            validate_step_write(place, &ctx.src, &ctx.dst, &columns)?;
        }
        let root = place.root.name.clone();
        let Some(binding) = self.lookup(&root).cloned() else {
            return Err(self.unknown_name(&root, place.root.span));
        };
        if self.fixed.contains(&root) {
            return Err(Diagnostic::new(
                ErrorCode::Borrow,
                span,
                format!("`{root}` is a loop index and is not assignable"),
            )
            .with_subcode("NOT_ASSIGNABLE"));
        }
        // A store through a borrow writes into the *owner's* storage, so it is
        // legal exactly when both executors have such storage: `&mut Arr`,
        // `&mut String`, `&mut Vec`, `&mut StringBuf`/`ByteBuf`, `&mut Bytes`
        // and `&mut [T]` all erase to a handle (`LirTy::Ptr`), and the VM and the
        // native backend then write through the same thing. A `&mut` of a
        // *value* aggregate (a struct or an enum, carried as `Value::Agg` in the
        // VM) still has no address on the VM side, so it stays refused rather
        // than silently diverging (DEVIATIONS D-79).
        let mutably_borrowed = match &binding.ty.kind {
            TypeKind::Borrow {
                mutable: true,
                inner,
                ..
            } => Some((**inner).clone()),
            TypeKind::Borrow { inner, .. } => {
                return Err(Diagnostic::new(
                    ErrorCode::MutBorrow,
                    place.root.span,
                    format!(
                        "`{root}` is a shared borrow (`{}`), so it cannot be written; take the \
                         parameter as `&mut` instead (§4.2)",
                        inner.describe()
                    ),
                )
                .with_subcode("THROUGH_BORROW"));
            }
            _ => None,
        };
        // A `&mut` of any type is writable now: a pointee with an address writes
        // through it in both executors, and an aggregate the VM carries by value
        // travels back through the exit terminator, which the caller applies to
        // its own operand (DEVIATIONS D-79).
        // §3.4: "the root of `p` must be `mut` (`E2007` otherwise)". A `&mut`
        // borrow *is* that permission — the owner had to be `mut` where the
        // borrow was taken — so only a plain binding has to be declared `mut`.
        if !binding.mutable && mutably_borrowed.is_none() {
            return Err(Diagnostic::new(
                ErrorCode::MutBorrow,
                place.root.span,
                format!(
                    "the root of an assignment place must be declared `mut`: `{root}` is not, so \
                     assigning into its fields or elements would mutate it (§3.4)"
                ),
            )
            .with_subcode("IMMUTABLE_PLACE"));
        }
        let place_ty = self.place_type(place).ok_or_else(|| {
            Diagnostic::new(
                ErrorCode::Type,
                span,
                format!("the assignment place `{root}` has no closed type"),
            )
            .with_subcode("TYPE_MISMATCH")
        })?;
        // `xs[i] = e` on a `Vec` writes *through the handle*: the runtime has the
        // accessor, the object is the same one, and nothing is rebuilt — so the
        // binding is not rebound and no value moves (DEVIATIONS D-98 step 2). The
        // generic path below rebuilds an aggregate out of its parts, which a
        // vector neither needs nor can express: its elements are not in the
        // handle. Only a single index step is taken here; `a.b[i] = e` falls
        // through to the generic path, where the field above it is rebuilt and
        // the innermost store is the same call.
        let root_shape = mutably_borrowed
            .clone()
            .unwrap_or_else(|| binding.ty.clone());
        if vec_element(&root_shape).is_some() {
            if let [lattice_ast::surface::PlaceStep::Index(index_expr)] = place.steps.as_slice() {
                if !matches!(op, lattice_ast::surface::AssignOp::Assign) {
                    // The generic path would rebuild the vector out of its parts,
                    // and a vector's elements are not in its handle. The rewrite is
                    // the read the runtime already answers plus this store.
                    let symbol = match op {
                        lattice_ast::surface::AssignOp::Add => "+",
                        lattice_ast::surface::AssignOp::Sub => "-",
                        lattice_ast::surface::AssignOp::Mul => "*",
                        lattice_ast::surface::AssignOp::Div => "/",
                        lattice_ast::surface::AssignOp::Rem => "%",
                        lattice_ast::surface::AssignOp::Assign => "",
                    };
                    let at = expr_text(index_expr);
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!(
                            "`{root}[{at}] {symbol}= e` is not supported for a vector element; \
                             write `{root}[{at}] = {root}[{at}] {symbol} e` instead"
                        ),
                    )
                    .with_subcode("VEC_ELEMENT"));
                }
                return self.lower_vector_element_assign(
                    &root,
                    place.root.span,
                    &place_ty,
                    index_expr,
                    value,
                    span,
                );
            }
        }
        // §3.4: the old value of the place must already have been consumed — a
        // live `own` slot is a leak, and Copy values may be overwritten freely.
        if self.table.is_linear(&place_ty) {
            return Err(Diagnostic::new(
                ErrorCode::Leak,
                span,
                format!(
                    "assignment to `{}` replaces a live `own` value; consume it first (§3.4)",
                    expr_text(&place.as_expr())
                ),
            )
            .with_subcode("LEAK"));
        }
        // §3.4: "`e` is evaluated first". Both operators pay it before the
        // place's projections are read, so a printing value and a printing index
        // appear in that order and the old value of the place is still there
        // when the new one is computed.
        let written = self.lower_expr_expected(value, Some(&place_ty))?;
        // Walk the place: reads and index operands, once, in source order.
        let mut base = self.use_binding(&root, place.root.span, false)?;
        let mut prefix = Expr::new(
            ExprKind::Path {
                path: Path::new(vec![place.root.clone()], place.root.span),
                args: Vec::new(),
            },
            place.root.span,
        );
        let mut stores: Vec<PlaceStore> = Vec::new();
        for step in &place.steps {
            match step {
                lattice_ast::surface::PlaceStep::Field(field) => {
                    let base_ty = base.ty.clone();
                    let head = head_name(&base_ty);
                    let Some(info) = self.table.struct_for(&base_ty, &self.module) else {
                        return Err(
                            self.unknown_name(&format!("{head}.{}", field.name), field.span)
                        );
                    };
                    let Some(index) = info.fields.iter().position(|(n, _)| n == &field.name) else {
                        return Err(
                            self.unknown_name(&format!("{head}.{}", field.name), field.span)
                        );
                    };
                    let field_ty = info
                        .fields
                        .get(index)
                        .map(|(_, ty)| {
                            let subs = info
                                .generic_arities
                                .iter()
                                .zip(type_args(&base_ty))
                                .map(|(n, a)| (n.clone(), a.clone()))
                                .collect();
                            substitute(ty, &subs)
                        })
                        .unwrap_or_else(|| path_type("?", field.span));
                    let operand = self.materialise(&base);
                    let v = self.emit_typed(
                        Op::Field {
                            index: index as u32,
                            ty: head.clone(),
                        },
                        vec![operand],
                        vec![LitVal::Sym(field.name.clone())],
                        field_ty.clone(),
                    );
                    base = Typed {
                        op: Operand::Value(v),
                        ty: field_ty,
                        label: base.label,
                    };
                    stores.push(PlaceStore::Field {
                        index: index as u32,
                        base: operand,
                        base_ty,
                    });
                    prefix = Expr::new(
                        ExprKind::Field {
                            recv: Box::new(prefix),
                            name: field.clone(),
                        },
                        span,
                    );
                }
                lattice_ast::surface::PlaceStep::Index(index) => {
                    let parts = self.lower_index_parts(
                        &prefix,
                        Some(base.clone()),
                        index,
                        &None,
                        &None,
                        span,
                    )?;
                    let (read_base, read_index, elem_ty, label) = match parts {
                        IndexPlace::Element {
                            base,
                            index,
                            elem_ty,
                            label,
                            vec,
                        } => {
                            if vec {
                                // A vector element reached through a field path
                                // (`a.b[i] = e`): this path rebuilds the aggregate
                                // above the element and would store the element into
                                // the *handle*, which is the object's header and not
                                // its elements. The runtime does have the element
                                // write — `v[i] = e` on the vector itself takes the
                                // path in `lower_vector_element_assign` (DEVIATIONS
                                // D-98) — so the way out is that form, not `push`.
                                return Err(Diagnostic::new(
                                    ErrorCode::Type,
                                    span,
                                    "assigning into a `Vec` element through a field path is not \
                                     supported: this path rebuilds the enclosing value and \
                                     would store into the vector's header. Write through the \
                                     vector itself instead (`v[i] = e`, DEVIATIONS D-98)",
                                )
                                .with_subcode("VEC_ELEMENT"));
                            }
                            (base, index, elem_ty, label)
                        }
                        IndexPlace::Slice(_) => {
                            return Err(Diagnostic::new(
                                ErrorCode::Type,
                                index.span,
                                "a slice view is not an assignable place: `p[lo..hi] = e` has no \
                                 element to store into",
                            )
                            .with_subcode("NOT_ASSIGNABLE"));
                        }
                    };
                    let v = self.emit_typed(
                        Op::Read {
                            ty: type_key(&elem_ty),
                        },
                        vec![read_base, read_index],
                        vec![],
                        elem_ty.clone(),
                    );
                    let base_ty = base.ty.clone();
                    stores.push(PlaceStore::Index {
                        base: read_base,
                        index: read_index,
                        elem_ty: elem_ty.clone(),
                        base_ty,
                    });
                    base = Typed {
                        op: Operand::Value(v),
                        ty: elem_ty,
                        label,
                    };
                    prefix = Expr::new(
                        ExprKind::Index {
                            recv: Box::new(prefix),
                            index: index.clone(),
                            range_end: None,
                            ty_arg: None,
                        },
                        span,
                    );
                }
            }
        }
        let stored = match op.binary() {
            None => {
                self.check_typed(&place_ty, &written, value)?;
                written
            }
            Some(binary) => {
                // `p op= e` is `p = p op e` (§3.4). Both sides are already
                // lowered — the value first, then the place's projections — so
                // the arithmetic path sees values, not expressions, and no
                // subexpression is evaluated twice.
                self.lower_binary_with(
                    &binary,
                    Some(base.clone()),
                    Some(written),
                    &prefix,
                    value,
                    span,
                )?
            }
        };
        let mut updated = self.materialise(&stored);
        let label = stored.label.join(base.label);
        for store in stores.iter().rev() {
            match store {
                PlaceStore::Field {
                    index,
                    base,
                    base_ty,
                } => {
                    let v = self.emit_typed(
                        Op::FieldSet {
                            index: *index,
                            ty: head_name(base_ty),
                        },
                        vec![*base, updated],
                        vec![],
                        base_ty.clone(),
                    );
                    updated = v;
                }
                PlaceStore::Index {
                    base,
                    index,
                    elem_ty,
                    base_ty,
                } => {
                    let v = self.emit_typed(
                        Op::Write {
                            ty: type_key(elem_ty),
                        },
                        vec![*base, *index, updated],
                        vec![],
                        base_ty.clone(),
                    );
                    updated = v;
                }
            }
        }
        // The root now denotes the rebuilt aggregate.
        self.next_binding_generation += 1;
        let generation = self.next_binding_generation;
        for scope in self.env.iter_mut().rev() {
            if let Some(entry) = scope.get_mut(&root) {
                entry.op = Operand::Value(updated);
                entry.generation = generation;
                entry.label = label;
                break;
            }
        }
        self.invalidate_value_facts(&root);
        Ok(Typed::unit(span))
    }

    fn lower_binary(
        &mut self,
        op: &BinOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        self.lower_binary_with(op, None, None, lhs, rhs, span)
    }

    /// `lower_binary` with operands that are already lowered.
    ///
    /// A compound assignment (§3.4 `p op= e`) has a left operand that is a
    /// *place*: evaluating it as an expression again would evaluate its index
    /// subexpressions twice and could consume an `own` binding a second time.
    /// Passing the lowered values keeps the arithmetic — including the checked
    /// overflow and divisor obligations — identical to `p = p op e`, while the
    /// source expressions are still handed in for goal naming.
    fn lower_binary_with(
        &mut self,
        op: &BinOp,
        lhs_value: Option<Typed>,
        rhs_value: Option<Typed>,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        match op {
            BinOp::And | BinOp::Or => {
                let short = *op == BinOp::And;
                let bool_ty = path_type("bool", span);
                let l = self.lower_expr(lhs)?;
                self.check_typed(&bool_ty, &l, lhs)?;
                let lval = self.materialise(&l);
                let join = self.new_region("bool.join");
                let eval_reg = self.new_region("bool.eval");
                let cur = self.regions[self.cur].id;

                // The short-circuit arm must pass its constant to the join.
                // Previously the join had a bool parameter but the incoming
                // edge had no argument, so LLVM emitted a phi with a missing
                // predecessor (and nested conditions could bind the wrong
                // scalar to that parameter).
                let short_val = self.materialise(&Typed {
                    op: Operand::Lit(LitVal::Bool(!short)),
                    ty: bool_ty.clone(),
                    label: Label::Public,
                });
                let (then_r, else_r, then_args, else_args) = if short {
                    (eval_reg, join, vec![], vec![short_val])
                } else {
                    (join, eval_reg, vec![short_val], vec![])
                };
                self.set_term(
                    cur,
                    Terminator::Br {
                        cond: lval,
                        then_args,
                        then_region: then_r,
                        else_args,
                        else_region: else_r,
                    },
                );

                self.cur = self.index_of(eval_reg);
                let r = self.lower_expr(rhs)?;
                self.check_typed(&bool_ty, &r, rhs)?;
                let rhs_end = self.regions[self.cur].id;
                let rhs_open = matches!(self.regions[self.cur].term, Terminator::Unreachable)
                    && !matches!(r.ty.kind, TypeKind::Never);
                if rhs_open {
                    let rval = self.materialise(&r);
                    self.set_term(
                        rhs_end,
                        Terminator::Jmp {
                            target: join,
                            args: vec![rval],
                        },
                    );
                }

                self.cur = self.index_of(join);
                let pv = self.fresh_value();
                self.regions[self.cur].params.push((pv, bool_ty.clone()));
                Ok(Typed {
                    op: Operand::Value(pv),
                    ty: bool_ty,
                    label: l.label.join(r.label),
                })
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let a = self.lower_expr(lhs)?;
                let b = self.lower_expr(rhs)?;
                self.check_binary(op, &a, &b, span)?;
                // `i < n` with `i: u64`, `n: u32`: the comparison runs at one
                // width, so the narrow side is widened here (§4).
                let (ao, bo, oty) = self.unify_operands(&a, &b, span);
                let pred = cmp_op_of(op).unwrap_or(lattice_ast::core::CmpPred::Eq);
                let v = if is_float(&oty) {
                    self.emit(
                        Op::FCmp {
                            pred,
                            ty: float_of(&oty),
                        },
                        vec![ao, bo],
                        vec![],
                    )
                } else {
                    self.emit(Op::Cmp(pred), vec![ao, bo], vec![])
                };
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("bool", span),
                    label: a.label.join(b.label),
                })
            }
            BinOp::In => {
                let a = self.lower_expr(lhs)?;
                let b = self.lower_expr(rhs)?;
                self.check_binary(op, &a, &b, span)?;
                let (ao, bo) = (self.materialise(&a), self.materialise(&b));
                let v = self.emit(
                    Op::Read {
                        ty: type_key(&b.ty),
                    },
                    vec![bo, ao],
                    vec![],
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("bool", span),
                    label: a.label.join(b.label),
                })
            }
            BinOp::Div | BinOp::Rem => {
                let a = match lhs_value.clone() {
                    Some(t) => t,
                    None => self.lower_expr(lhs)?,
                };
                let b = match rhs_value.clone() {
                    Some(t) => t,
                    None => self.lower_expr(rhs)?,
                };
                self.check_binary(op, &a, &b, span)?;
                // The literal-divisor decision below reads the operand *before*
                // unification turns a literal into a cast constant (§2: an
                // unsuffixed literal is typed by its context).
                let divisor_is_literal = !matches!(b.op, Operand::Value(_));
                let (ao, bo, oty) = self.unify_operands(&a, &b, span);
                // Division by zero is statically excluded (§5). Three cases, and
                // they must be told apart: a literal divisor is decided here, an
                // unsigned divisor has a meaningful goal (`d >= 1`), and a signed
                // divisor needs `d != 0`, which no single linear inequality
                // expresses — that one is rejected rather than approximated.
                let divisor_ty = type_key(&oty);
                let float_div = is_float(&oty);
                match (&b.op, divisor_is_literal) {
                    // `x / 2`: the divisor is known, so no obligation exists.
                    (Operand::Lit(LitVal::Int(k)), _) if *k != 0 => {}
                    // `x / 0`: statically false, proved by an unsatisfiable goal.
                    (Operand::Lit(LitVal::Int(_)), _) => {
                        // The goal is `expr <= 0`; `1 <= 0` is false, so this
                        // obligation can never be discharged (and says why).
                        let g = self.make_goal(
                            LinExpr::constant(1),
                            &[],
                            "division by a non-zero divisor".to_string(),
                        );
                        self.obligation(ObligationKind::DivZero, g, span, "lia", None);
                    }
                    // IEEE division by zero is a well-defined value, not a trap.
                    (Operand::Lit(LitVal::Float(_)), _) => {}
                    _ if float_div => {}
                    _ if divisor_ty.starts_with('u') || divisor_ty.starts_with("usize") => {
                        // Unsigned: non-zero is exactly `d >= 1`.
                        // Same as the shift amount: name the divisor the way the
                        // hypotheses name it.
                        let divisor = match lin_of(rhs) {
                            Some(d) => d,
                            None => LinExpr::var(format!("#v{}", self.obligation_var(&b, bo))),
                        };
                        let extra = divisor.clone().neg();
                        let g = self.make_goal(
                            LinExpr::constant(1).add(&divisor.neg()),
                            &[extra],
                            "division by a non-zero divisor".to_string(),
                        );
                        let site_idx = self.regions[self.cur].instrs.len();
                        let conn = self.regions[self.cur].id;
                        self.obligation(
                            ObligationKind::DivZero,
                            g,
                            span,
                            "lia",
                            Some(CertSite {
                                region: conn,
                                instr: site_idx,
                            }),
                        );
                    }
                    _ => {
                        // Signed (or unknown) divisor: `d != 0` is not a linear
                        // inequality, so the program is rejected with a goal that
                        // says so instead of a goal that means something else.
                        let g = self.make_goal(
                            LinExpr::constant(1),
                            &[],
                            "signed division needs a sign guard: `divisor != 0` is not linear"
                                .to_string(),
                        );
                        self.obligation(ObligationKind::DivZero, g, span, "lia", None);
                    }
                }
                let v = if is_float(&oty) {
                    self.emit(
                        Op::FArith {
                            kind: lattice_ast::core::FArithKind::Div,
                            ty: float_of(&oty),
                        },
                        vec![ao, bo],
                        vec![],
                    )
                } else if *op == BinOp::Div {
                    self.emit(
                        Op::Div {
                            ty: scalar_of(&oty),
                        },
                        vec![ao, bo],
                        vec![],
                    )
                } else {
                    self.emit(
                        Op::Mod {
                            ty: scalar_of(&oty),
                        },
                        vec![ao, bo],
                        vec![],
                    )
                };
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: oty,
                    label: a.label.join(b.label),
                })
            }
            BinOp::Shl | BinOp::Shr => {
                let a = self.lower_expr(lhs)?;
                let b = self.lower_expr(rhs)?;
                self.check_binary(op, &a, &b, span)?;
                // Both sides of a shift are the shifted type in LLVM; the value's
                // width decides.
                let (ao, bo, oty) = self.unify_operands(&a, &b, span);
                let bits = int_bits(&oty).unwrap_or(64) as i128;
                // Shift amount must be < bit width.
                // The goal is stated over the *source* expression when it has a
                // linear form: `requires n < 64` is a hypothesis about `n`, and a
                // goal about `#v17` could never use it (`a << n` with the guard
                // was rejected as unprovable).
                let amount = lin_of(rhs)
                    .unwrap_or_else(|| LinExpr::var(format!("#v{}", self.obligation_var(&b, bo))));
                // The goal is `amount - (bits - 1) <= 0`, i.e. `amount < bits`:
                // goals are stated as non-positive expressions, so subtracting
                // the width itself would accept `x << width` — the one amount
                // LLVM defines as poison (D-77).
                let g = self.make_goal(
                    amount.sub(&LinExpr::constant(bits - 1)),
                    &[],
                    format!("shift amount below {bits}"),
                );
                let conn = self.regions[self.cur].id;
                let site_idx = self.regions[self.cur].instrs.len();
                // The goal is the linear inequality `amount < bits`, so it goes
                // to LIA: the bit-vector tactic reported it as "outside the
                // generated fragment" and every shift was rejected, including
                // `a << 3`.
                self.obligation(
                    ObligationKind::Shift,
                    g,
                    span,
                    "lia",
                    Some(CertSite {
                        region: conn,
                        instr: site_idx,
                    }),
                );
                let kind = bit_kind_of(op).unwrap_or(lattice_ast::core::BitKind::Shl);
                let v = self.emit(Op::Bit(kind, scalar_of(&oty)), vec![ao, bo], vec![]);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: oty,
                    label: a.label.join(b.label),
                })
            }
            BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor => {
                let a = self.lower_expr(lhs)?;
                let b = self.lower_expr(rhs)?;
                self.check_binary(op, &a, &b, span)?;
                let (ao, bo, oty) = self.unify_operands(&a, &b, span);
                let kind = bit_kind_of(op).unwrap_or(lattice_ast::core::BitKind::And);
                let v = self.emit(Op::Bit(kind, scalar_of(&oty)), vec![ao, bo], vec![]);
                // `x & m <= m` for a constant mask `m`: `&` cannot set a bit that
                // `m` clears, so the result is bounded by the mask whatever `x`
                // is — a fact about the *operation*, not about the operands. It
                // is stated about the SSA value, which is immutable, so it needs
                // no invalidation. Without it a masked index (`w[i & 63]`) and a
                // narrowing cast after a mask (`h & 0xFFFF_FFFF as u32`) were
                // unprovable and had to be written as an explicit guard (D-114).
                if BinOp::BitAnd == *op {
                    if let Some(limit) = mask_limit(lhs, rhs, &oty) {
                        let symbol = format!("#v{v}");
                        let masked = LinExpr::var(symbol.clone());
                        self.hyps.push(masked.clone().neg());
                        if let Some(upper) = masked.checked_sub(&LinExpr::constant(limit)) {
                            self.hyps.push(upper);
                        }
                        self.push_value_range_facts(symbol.clone(), &oty);
                        self.ranges.insert(
                            symbol,
                            VarRange {
                                lo: Some(0),
                                hi: Some(limit),
                                integer: true,
                            },
                        );
                    }
                }
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: oty,
                    label: a.label.join(b.label),
                })
            }
            _ => {
                let a = match lhs_value.clone() {
                    Some(t) => t,
                    None => self.lower_expr(lhs)?,
                };
                // Direct calls record their own contracts while their operands
                // are lowered.  In particular, the left call is checked before
                // the right operand contributes any ghost facts.
                let b = match rhs_value.clone() {
                    Some(t) => t,
                    None => self.lower_expr(rhs)?,
                };
                self.check_binary(op, &a, &b, span)?;
                // Arithmetic runs at one width (§4): `b + a` with `b: u64`,
                // `a: u32` widens `a` here instead of reaching the backend as a
                // mixed `add`.
                let (ao, bo, oty) = self.unify_operands(&a, &b, span);
                let kind = arith_kind_of(op).ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!("unsupported binary operator {op:?}"),
                    )
                    .with_subcode("UNSUPPORTED_OP")
                })?;
                let v = if is_float(&oty) {
                    let k = match kind {
                        ArithKind::Add => lattice_ast::core::FArithKind::Add,
                        ArithKind::Sub => lattice_ast::core::FArithKind::Sub,
                        ArithKind::Mul => lattice_ast::core::FArithKind::Mul,
                    };
                    self.emit(
                        Op::FArith {
                            kind: k,
                            ty: float_of(&oty),
                        },
                        vec![ao, bo],
                        vec![],
                    )
                } else {
                    let conn = self.regions[self.cur].id;
                    let site_idx = self.regions[self.cur].instrs.len();
                    let lhs_fallback = LinExpr::var(format!("#v{}", self.obligation_var(&a, ao)));
                    let rhs_fallback = LinExpr::var(format!("#v{}", self.obligation_var(&b, bo)));
                    let (lhs_v, mut axioms) = self.arithmetic_operand(lhs, lhs_fallback);
                    let (rhs_v, rhs_axioms) = self.arithmetic_operand(rhs, rhs_fallback);
                    axioms.extend(rhs_axioms);
                    // Keep only constant result equalities, and keep them
                    // separate from the endpoint obligations: they are true by
                    // construction of the checked operation, and are available
                    // only after those obligations have been emitted (never to
                    // discharge its own check).  Non-constant results already
                    // have their source definitions; adding another general
                    // equation would unnecessarily enlarge the solver context.
                    let result_linear = match kind {
                        ArithKind::Add => lhs_v.clone().checked_add(&rhs_v),
                        ArithKind::Sub => lhs_v.clone().checked_sub(&rhs_v),
                        ArithKind::Mul => match (lhs_v.as_constant(), rhs_v.as_constant()) {
                            (Some(k), _) => rhs_v.clone().checked_scale(k),
                            (_, Some(k)) => lhs_v.clone().checked_scale(k),
                            _ => None,
                        },
                    }
                    .filter(|result| result.as_constant().is_some());
                    self.checked_arithmetic_goals(
                        kind,
                        lhs_v,
                        rhs_v,
                        &oty,
                        span,
                        CertSite {
                            region: conn,
                            instr: site_idx,
                        },
                        &axioms,
                    );
                    let v = self.emit(
                        Op::Arith {
                            kind,
                            ty: scalar_of(&oty),
                            mode: ArithMode::Checked,
                        },
                        vec![ao, bo],
                        vec![],
                    );
                    if let Some(result) = result_linear {
                        self.add_ghost_eq(LinExpr::var(format!("#v{v}")), result);
                    }
                    // The checked operation's range is known only after its
                    // own two endpoint obligations have been emitted.
                    self.push_value_range_facts(format!("#v{v}"), &oty);
                    v
                };
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: oty,
                    label: a.label.join(b.label),
                })
            }
        }
    }
}

/// The common type of two numeric operands, if the language unifies them.
///
/// Surface types are checked, but an *operation* still has to be told what width
/// it runs at: LLVM has no implicit conversions, so `b + a` with `b: u64` and
/// `a: u32` used to reach the backend as `add i64 %v1, %v0` with `%v0: i32` and
/// be rejected by clang (D-17). Widening happens here, at lowering, as an
/// explicit `Op::Cast` — visible in Core, checkable, and the same value the VM
/// computes.
///
/// The rules are the widening ones: integer widths unify to the wider, equal
/// widths with mixed signedness to the next signed width (so no value changes),
/// and an integer against a float unifies at the float.
fn common_numeric(a: &Type, b: &Type, span: Span) -> Option<Type> {
    let (fa, fb) = (is_float(a), is_float(b));
    if fa && fb {
        let bits = float_bits(a).max(float_bits(b));
        return Some(path_type(float_name(bits), span));
    }
    if fa != fb {
        let (f, _) = if fa { (a, b) } else { (b, a) };
        return Some(path_type(float_name(float_bits(f)), span));
    }
    let (ba, bb) = (int_bits(a)?, int_bits(b)?);
    let sa = !head_name(a).starts_with('u');
    let sb = !head_name(b).starts_with('u');
    let (bits, signed) = match ba.cmp(&bb) {
        std::cmp::Ordering::Greater => (ba, sa),
        std::cmp::Ordering::Less => (bb, sb),
        // Equal widths with mixed signedness: go one step wider signed, which
        // represents both ranges. At 64 bits there is nothing wider, so stay.
        std::cmp::Ordering::Equal if sa == sb => (ba, sa),
        std::cmp::Ordering::Equal => ((ba * 2).min(64), true),
    };
    let name = format!("{}{bits}", if signed { "i" } else { "u" });
    Some(path_type(&name, span))
}

fn float_bits(ty: &Type) -> u32 {
    match head_name(ty).as_str() {
        "f16" | "bf16" => 16,
        "f32" => 32,
        _ => 64,
    }
}

fn float_name(bits: u32) -> &'static str {
    match bits {
        16 => "f32",
        32 => "f32",
        _ => "f64",
    }
}

/// The element type of an indexable type, looking through `own` and `&`.
/// Indexing reads *through* a borrow and does not consume an `own` array
/// (§4.3), so neither wrapper changes what one element is.
fn elem_of(ty: &Type) -> Option<Type> {
    match &ty.kind {
        TypeKind::Own(inner) => elem_of(inner),
        TypeKind::Borrow { inner, .. } => elem_of(inner),
        TypeKind::Slice(inner) => Some((**inner).clone()),
        TypeKind::Path { args, .. } => args.iter().find_map(|a| match a {
            TypeArg::Type(t) => Some(t.clone()),
            _ => None,
        }),
        _ => None,
    }
}

/// The scalar a borrow of it is read as: `&u64` -> `u64`.
///
/// §3.1 has no dereference operator, and a borrow of a `Copy` scalar is
/// represented by the scalar itself (`borrow_lir_ty` keeps `Int`/`Float`/`Bool`),
/// so an `&T` used where `T` is expected is a read of the same value in both
/// executors. A borrow of an aggregate is an address, not a value, and stays a
/// different type (DEVIATIONS D-79).
fn scalar_behind_borrow(ty: &Type) -> Option<Type> {
    let TypeKind::Borrow { inner, .. } = &ty.kind else {
        return None;
    };
    scalar_primitive(inner)?;
    Some(inner.as_ref().clone())
}

/// The same value under the scalar its borrow stands for: no instruction, no new
/// name, only the declared type a use site sees (see `scalar_behind_borrow`).
fn read_through(t: &Typed) -> Typed {
    match scalar_behind_borrow(&t.ty) {
        Some(ty) => Typed {
            op: t.op.clone(),
            ty,
            label: t.label,
        },
        None => t.clone(),
    }
}

fn borrowed_type(inner: Type, span: Span) -> Type {
    Type::new(
        TypeKind::Borrow {
            lifetime: Some("static".to_string()),
            mutable: false,
            inner: Box::new(inner),
        },
        span,
    )
}

fn is_unsuffixed_literal(expr: &Option<Box<Expr>>) -> bool {
    expr.as_ref().is_some_and(|e| {
        matches!(
            &e.kind,
            ExprKind::Lit(Lit::Int { suffix: None, .. } | Lit::Float { suffix: None, .. })
        )
    })
}

fn merge_type(a: &Type, b: &Type, span: Span) -> Type {
    if matches!(a.kind, TypeKind::Never) {
        return b.clone();
    }
    if matches!(b.kind, TypeKind::Never) {
        return a.clone();
    }
    if head_name(a) == "?" {
        return b.clone();
    }
    if head_name(b) == "?" {
        return a.clone();
    }
    match (&a.kind, &b.kind) {
        (TypeKind::Path { path, args: aa }, TypeKind::Path { args: ba, .. })
            if head_name(a) == head_name(b) && aa.len() == ba.len() =>
        {
            let args = aa
                .iter()
                .zip(ba)
                .map(|(a, b)| match (a, b) {
                    (TypeArg::Type(a), TypeArg::Type(b)) => TypeArg::Type(merge_type(a, b, span)),
                    _ => a.clone(),
                })
                .collect();
            Type::new(
                TypeKind::Path {
                    path: path.clone(),
                    args,
                },
                span,
            )
        }
        (TypeKind::Tuple(aa), TypeKind::Tuple(ba)) if aa.len() == ba.len() => Type::new(
            TypeKind::Tuple(
                aa.iter()
                    .zip(ba)
                    .map(|(a, b)| merge_type(a, b, span))
                    .collect(),
            ),
            span,
        ),
        _ => a.clone(),
    }
}

fn builtin_call(name: &str, span: Span) -> Option<Type> {
    match name {
        "mid" | "min" | "max" | "abs" | "clamp" | "len" | "bitlen" => Some(path_type("u64", span)),
        "sqrt" | "sigmoid" | "math::sigmoid" => Some(path_type("f64", span)),
        // Known operation, but its signature/typing is separately tracked in D-21.
        "vec_splat" => Some(path_type("vec_splat", span)),
        _ => None,
    }
}

fn associated_constructor(
    path: &Path,
    explicit: &[TypeArg],
    expected: &Option<Type>,
    span: Span,
) -> Option<Type> {
    let owner = path
        .segments
        .get(path.segments.len().checked_sub(2)?)?
        .name
        .as_str();
    let name = path.segments.last()?.name.as_str();
    match (owner, name) {
        ("StringBuf" | "ByteBuf" | "DynVec", "new") => {
            let inner = expected
                .as_ref()
                .map(|t| t.strip_mode())
                .filter(|t| head_name(t) == owner)
                .cloned();
            Some(Type::new(
                TypeKind::Own(Box::new(
                    inner.unwrap_or_else(|| named_type(owner, explicit.to_vec(), span)),
                )),
                span,
            ))
        }
        // `Vec::new() -> own Self`: the element type comes from the declared
        // result type or the explicit path arguments; there is no element to
        // infer it from, so an unannotated `Vec::new` is reported, not guessed.
        // `VecDeque::new` is the same object (§12.2, D-01.3).
        ("Vec" | "VecDeque", "new") => {
            let inner = expected
                .as_ref()
                .map(|t| t.strip_mode())
                .filter(|t| head_name(t) == owner)
                .cloned();
            Some(Type::new(
                TypeKind::Own(Box::new(
                    inner.unwrap_or_else(|| named_type(owner, explicit.to_vec(), span)),
                )),
                span,
            ))
        }
        ("Str", "new") => Some(path_type(owner, span)),
        ("Arr", "from_static") => {
            let inner = expected
                .as_ref()
                .map(|t| t.strip_mode())
                .filter(|t| head_name(t) == owner)
                .cloned();
            Some(inner.unwrap_or_else(|| {
                named_type(
                    owner,
                    vec![
                        TypeArg::Type(path_type("u8", span)),
                        TypeArg::Type(path_type("?", span)),
                    ],
                    span,
                )
            }))
        }
        ("Region", "merge") => Some(path_type("Region", span)),
        _ => None,
    }
}

fn path_type(name: &str, span: Span) -> Type {
    Type::new(
        TypeKind::Path {
            path: lattice_ast::surface::Path {
                segments: vec![Ident::new(name, span)],
                span,
            },
            args: vec![],
        },
        span,
    )
}

fn is_plain_type_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '_' | ':'))
}

/// Public standard-library entry points execute through the same typed
/// traversal builtin as the generated impls.  The ordinary signature checks
/// above still apply; only the callee symbol is replaced after instantiation.
fn derived_operation_for_name(name: &str) -> Option<&'static str> {
    match name {
        "eq" => Some("eq"),
        "cmp" => Some("cmp"),
        "fmt_debug" => Some("debug"),
        "hash" => Some("hash"),
        "serialize" => Some("serialize"),
        "deserialize" => Some("deserialize"),
        _ => None,
    }
}

fn standard_derived_operation(target: &str) -> Option<&'static str> {
    match target {
        "std::fmt::to_string" => Some("to-string"),
        "std::ser::json::to_json" => Some("to-json"),
        "std::ser::json::from_json" => Some("from-json"),
        "std::ser::binary::to_bytes" => Some("to-bytes"),
        "std::ser::binary::from_bytes" => Some("from-bytes"),
        _ => None,
    }
}

/// Extract the payload type from a `Result` used by a derived deserializer.
/// Ownership and borrow modes do not change the payload schema.
fn derived_result_ok_type(ty: &Type) -> Option<Type> {
    let TypeKind::Path { path, args } = &ty.kind else {
        return None;
    };
    if path.segments.last()?.name != "Result" {
        return None;
    }
    let Some(TypeArg::Type(ok)) = args.first() else {
        return None;
    };
    let mut ok = ok.clone();
    loop {
        match ok.kind {
            TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } => ok = *inner,
            _ => return Some(ok),
        }
    }
}

/// A Core call has one SSA result even when its ABI has several return values.
/// Keep the aggregate Core type, but store the individual ABI returns in the
/// signature.
fn signature_return_types(ty: &Type) -> Vec<Type> {
    match &ty.kind {
        TypeKind::Unit | TypeKind::Never => Vec::new(),
        TypeKind::Tuple(fields) if !fields.is_empty() => fields.clone(),
        _ => vec![ty.clone()],
    }
}

fn normalize_return_types(rets: Vec<Type>) -> Vec<Type> {
    if rets.len() == 1 {
        signature_return_types(&rets[0])
    } else {
        rets
    }
}

fn signature_result_type(signature: &CoreSignature) -> Option<Type> {
    let span = Span::dummy();
    match signature.rets.as_slice() {
        [] => Some(Type::unit(span)),
        [one] => Some(one.clone()),
        many => Some(Type::new(TypeKind::Tuple(many.to_vec()), span)),
    }
}

fn float_of(ty: &Type) -> lattice_ast::core::FloatTy {
    use lattice_ast::core::FloatTy;
    match head_name(ty).as_str() {
        "f16" => FloatTy::F16,
        "bf16" => FloatTy::BF16,
        "f32" => FloatTy::F32,
        _ => FloatTy::F64,
    }
}

fn ty_var(t: &Typed) -> String {
    match &t.op {
        Operand::Value(v) => format!("#v{v}"),
        Operand::Lit(l) => format!("#lit{}", l.describe()),
    }
}

impl<'a> Lowerer<'a> {
    fn fixed_array(ty: &Type) -> Option<(Type, u32)> {
        let args = type_args(ty);
        let elem = match args.first() {
            Some(TypeArg::Type(ty)) => ty.clone(),
            _ => return None,
        };
        let len = args
            .get(1)
            .and_then(type_arg_expr)
            .and_then(|e| const_int(&e))?;
        Some((elem, u32::try_from(len).ok()?))
    }

    fn array_type(elem: &Type, len: u32, span: Span) -> Type {
        let length = Expr::new(
            ExprKind::Lit(Lit::Int {
                value: len as i128,
                suffix: None,
            }),
            span,
        );
        Type::new(
            TypeKind::Path {
                path: Path::single(Ident::new("Arr", span)),
                args: vec![TypeArg::Type(elem.clone()), TypeArg::Const(length)],
            },
            span,
        )
    }

    fn path_function(&self, expr: &Expr) -> Option<(String, FnSignature)> {
        let ExprKind::Path { path, .. } = &expr.kind else {
            return None;
        };
        let sig = self
            .table
            .function(&self.module, path)
            .or_else(|| self.table.standard_in(&self.module, path))?
            .clone();
        if sig.has_self() {
            return None;
        }
        Some((sig.symbol.clone(), sig))
    }

    fn const_operand(&mut self, value: i128, ty: Type) -> ValueId {
        self.materialise(&Typed {
            op: Operand::Lit(LitVal::Int(value)),
            ty,
            label: Label::Public,
        })
    }

    /// Call the injected container helper (`__lat_drop_vec`) with the receiver's
    /// own type as the instantiation (DEVIATIONS D-01.2).
    fn emit_injected_drop(
        &mut self,
        name: &str,
        receiver: u32,
        receiver_ty: &Type,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let path = Path::new(vec![Ident::new(name, span)], span);
        let Some(sig) = self.table.function(&self.module, &path).cloned() else {
            return Err(Diagnostic::new(
                ErrorCode::Erasure,
                span,
                format!("the drop helper `{name}` is missing from the expanded program"),
            )
            .with_subcode("VEC_ELEMENT"));
        };
        self.emit_function_call(
            &sig.symbol,
            &sig,
            vec![receiver],
            vec![receiver_ty.clone()],
            span,
        );
        Ok(())
    }

    fn emit_function_call(
        &mut self,
        symbol: &str,
        sig: &FnSignature,
        args: Vec<ValueId>,
        actual: Vec<Type>,
        span: Span,
    ) -> (ValueId, Type) {
        let (ret, instantiated) = self.instantiate(sig, &[], &actual, None);
        let params = instantiated
            .into_iter()
            .enumerate()
            .filter(|(i, _)| !matches!(sig.params[*i].kind, ParamKind::AttrOnly(_)))
            .map(|(i, ty)| {
                ty.or_else(|| actual.get(i).cloned())
                    .unwrap_or_else(|| path_type("?", span))
            })
            .collect();
        let value = self.emit(
            Op::Call {
                target: CallTarget::Builtin(symbol.to_string()),
                nargs: args.len() as u32,
            },
            args,
            Vec::new(),
        );
        let generic_args = self.generic_substitutions(sig, &[], &actual, None);
        self.annotate_call(value, params, vec![ret.clone()], generic_args);
        self.set_result_ty(value, ret.clone());
        (value, ret)
    }

    fn reduction_law(&self, symbol: &str) -> Option<(String, usize, MonoidProp)> {
        let short = symbol.rsplit("::").next().unwrap_or(symbol);
        for key in [symbol.to_string(), self.fn_name.clone(), short.to_string()] {
            if let Some(laws) = self.table.diff_laws.get(&key) {
                for (clause, law) in laws.iter().enumerate() {
                    if matches!(law, MonoidProp::Associative { op } if op.rsplit("::").next() == Some(short))
                    {
                        return Some((key, clause, law.clone()));
                    }
                }
            }
        }
        None
    }

    /// Lower a fixed-capacity buffer constructor to its actual storage. The
    /// first eight bytes hold the dynamic `u64` length; the remaining bytes are
    /// the declared capacity. Keeping this in ordinary `Alloc`/`Read`/`Write`
    /// instructions gives the VM and LLVM exactly the same layout and avoids a
    /// call to a nonexistent `StringBuf::new`/`ByteBuf::new` symbol.
    fn lower_buffer_new(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let ExprKind::Path {
            path,
            args: explicit,
        } = &callee.kind
        else {
            return Ok(None);
        };
        let owner = if path.segments.len() >= 2 {
            path.segments[path.segments.len() - 2].name.as_str()
        } else {
            return Ok(None);
        };
        if !matches!(owner, "StringBuf" | "ByteBuf" | "DynVec")
            || path.segments.last().map(|id| id.name.as_str()) != Some("new")
        {
            return Ok(None);
        }
        if !args.is_empty() {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!("`{owner}::new` expects no arguments"),
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let ty = associated_constructor(path, explicit, &self.expected, span).ok_or_else(|| {
            Diagnostic::new(
                ErrorCode::Erasure,
                span,
                format!("cannot determine the capacity of `{owner}::new`"),
            )
            .with_subcode("BUFFER_CAPACITY")
        })?;
        let capacity = buffer_capacity(&ty)
            .and_then(|expr| lin_of(&expr))
            .and_then(|expr| expr.as_constant())
            .and_then(|capacity| u32::try_from(capacity).ok())
            .ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Erasure,
                    span,
                    format!(
                        "`{owner}::new` requires a concrete non-negative capacity before LIR erasure"
                    ),
                )
                .with_subcode("BUFFER_CAPACITY")
            })?;
        // A byte buffer holds bytes; a `DynVec` holds `cap` elements of a known
        // stride, so its block is the padded header plus `cap * stride` bytes.
        let stride = match dynvec_element(&ty) {
            Some(element) => dynvec_stride(&element).ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Erasure,
                    span,
                    format!(
                        "`DynVec[{}]` needs the element's byte stride, and lowering computes \
                         one only for scalars — a struct element's layout is D-41 (DEVIATIONS \
                         D-01.4)",
                        element.describe()
                    ),
                )
                .with_subcode("BUFFER_CAPACITY")
            })?,
            None => 1,
        };
        let data = buffer_data_offset(stride);
        let payload = capacity.checked_mul(stride).ok_or_else(|| {
            Diagnostic::new(ErrorCode::Erasure, span, "buffer capacity is too large")
                .with_subcode("BUFFER_CAPACITY")
        })?;
        let count = data.checked_add(payload).ok_or_else(|| {
            Diagnostic::new(ErrorCode::Erasure, span, "buffer capacity is too large")
                .with_subcode("BUFFER_CAPACITY")
        })?;
        let output = self.emit_typed(
            Op::Alloc {
                ty: "u8".into(),
                count,
            },
            Vec::new(),
            Vec::new(),
            ty.clone(),
        );
        let index = self.const_operand(0, path_type("u64", span));
        let length = self.const_operand(0, path_type("u64", span));
        self.emit_void(
            Op::Write { ty: "u64".into() },
            vec![output, index, length],
            Vec::new(),
        );
        Ok(Some(Typed {
            op: Operand::Value(output),
            ty,
            label: Label::Public,
        }))
    }

    /// §12.2 `StringBuf[cap]::from_str(&str) -> Result[own Self, cap]`: one
    /// allocation, then one runtime copy into the buffer's own layout.
    ///
    /// The copy is a runtime primitive rather than a lowering loop: the source
    /// is a `&str`, which the VM carries as a value and the native runtime as a
    /// pointer with its own header, and a byte-at-a-time loop would have to
    /// agree with both. The primitive answers the copied length, or `-1` when
    /// the text does not fit — in which case the fresh block is released and
    /// the capacity is handed back.
    fn lower_buffer_from_str(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let ExprKind::Path {
            path,
            args: explicit,
        } = &callee.kind
        else {
            return Ok(None);
        };
        let owner = if path.segments.len() >= 2 {
            path.segments[path.segments.len() - 2].name.as_str()
        } else {
            return Ok(None);
        };
        if owner != "StringBuf"
            || path.segments.last().map(|id| id.name.as_str()) != Some("from_str")
        {
            return Ok(None);
        }
        if args.len() != 1 {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!("`{owner}::from_str` expects exactly one `&str`"),
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        // The buffer type: explicit path arguments, or the `Ok` payload of the
        // declared result.
        let inner = if !explicit.is_empty() {
            named_type("StringBuf", explicit.to_vec(), span)
                .strip_mode()
                .clone()
        } else {
            let declared = self
                .expected
                .as_ref()
                .map(|t| t.strip_mode())
                .filter(|t| head_name(t) == "Result");
            declared
                .and_then(|t| type_args(t).first().cloned())
                .and_then(|arg| match arg {
                    TypeArg::Type(ty) => Some(ty.strip_mode().clone()),
                    _ => None,
                })
                .filter(|t| head_name(t) == "StringBuf")
                .ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Erasure,
                        span,
                        "cannot determine the capacity of `StringBuf::from_str`: name it in the \
                         path (`StringBuf[16]::from_str(..)`) or declare the result type",
                    )
                    .with_subcode("BUFFER_CAPACITY")
                })?
        };
        let capacity = buffer_capacity(&inner)
            .and_then(|expr| lin_of(&expr))
            .and_then(|expr| expr.as_constant())
            .and_then(|capacity| u32::try_from(capacity).ok())
            .ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Erasure,
                    span,
                    "`StringBuf::from_str` requires a concrete capacity before LIR erasure",
                )
                .with_subcode("BUFFER_CAPACITY")
            })?;
        let count = capacity.checked_add(8).ok_or_else(|| {
            Diagnostic::new(ErrorCode::Erasure, span, "buffer capacity is too large")
                .with_subcode("BUFFER_CAPACITY")
        })?;
        let ty = Type::new(TypeKind::Own(Box::new(inner.clone())), span);
        let source = self.lower_expr(&args[0])?;
        let source = self.materialise(&source);
        let buffer = self.emit_typed(
            Op::Alloc {
                ty: "u8".into(),
                count,
            },
            Vec::new(),
            Vec::new(),
            ty.clone(),
        );
        let header = self.const_operand(0, path_type("u64", span));
        self.emit_void(
            Op::Write { ty: "u64".into() },
            vec![buffer, header],
            Vec::new(),
        );
        let shift = self.const_operand(8, path_type("u64", span));
        let cap_value = self.const_operand(capacity as i128, path_type("u64", span));
        let copied = self.emit(
            Op::Call {
                target: CallTarget::Builtin("__lat_str_buf_from_str".into()),
                nargs: 4,
            },
            vec![buffer, shift, cap_value, source],
            vec![],
        );
        self.annotate_call(
            copied,
            vec![],
            vec![path_type("u64", span)],
            BTreeMap::new(),
        );
        let refused = self.const_operand(-1, path_type("u64", span));
        let cond = self.emit(
            Op::Cmp(lattice_ast::core::CmpPred::Ne),
            vec![copied, refused],
            vec![],
        );
        let result_ty = named_type(
            "Result",
            vec![
                TypeArg::Type(ty.clone()),
                TypeArg::Type(path_type("u64", span)),
            ],
            span,
        );
        Ok(Some(self.lower_result_branch(
            cond,
            &result_ty,
            span,
            // The copied length is whatever the runtime answered; the term is
            // exact by construction, so the branches add no hypotheses.
            Vec::new(),
            Vec::new(),
            &mut move |this| {
                let zero = this.const_operand(0, path_type("u64", span));
                this.emit_void(
                    Op::Write { ty: "u64".into() },
                    vec![buffer, zero, copied],
                    Vec::new(),
                );
                Ok(vec![buffer])
            },
            &mut move |this| {
                // The text did not fit: the fresh block is released here, so the
                // `Err` path leaves nothing behind.
                this.emit_void(Op::Free, vec![buffer], vec![]);
                Ok(vec![cap_value])
            },
        )?))
    }

    /// Lower `Vec::new()`/`VecDeque::new()` to the owned-vector runtime
    /// (§12.2, D-01.2/D-01.3).
    ///
    /// A deque is the same object — the runtime family carries the front
    /// operations — so the constructor is the same call with the same element
    /// gate: the element size is recorded on the first push, and what the
    /// elements own is written once here from the static element type.
    /// Write the element shape into a fresh vector or boxed value: what the
    /// elements own (`kind`, only when it is not `Copy`) and, for a `u64`
    /// element, that the elements are packed eight-byte lanes.
    ///
    /// Both are properties of the static element type, so both are written once,
    /// at `Vec::new`, instead of being guessed per operation: the runtime cannot
    /// see the bytes of a `Value` and must not guess a width from them. Packing is
    /// DEVIATIONS D-98 step 3 — a `u64` element is one eight-byte lane in the
    /// element block, so a read is one `load` instead of a lookup in the runtime's
    /// table of `Value`s, which machine code cannot reach at all.
    fn mark_element_shape(&mut self, object: ValueId, element: &Type, kind: i64, span: Span) {
        if kind != 0 {
            // What the elements own is a property of the static element type, so
            // it is written once here instead of being guessed per operation.
            let kind_value = self.const_operand(i128::from(kind), path_type("u64", span));
            self.emit_void(
                Op::Call {
                    target: CallTarget::Builtin("__lat_vec_kind".to_string()),
                    nargs: 2,
                },
                vec![object, kind_value],
                vec![],
            );
        }
        if head_name(element.strip_mode()) == "u64" {
            let width = self.const_operand(8, path_type("u64", span));
            self.emit_void(
                Op::Call {
                    target: CallTarget::Builtin("__lat_vec_lane".to_string()),
                    nargs: 2,
                },
                vec![object, width],
                vec![],
            );
        }
    }

    fn lower_vec_ctor(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let ExprKind::Path {
            path,
            args: explicit,
        } = &callee.kind
        else {
            return Ok(None);
        };
        if path.segments.len() != 2 {
            return Ok(None);
        }
        let owner = match path.segments[0].name.as_str() {
            "Vec" => "Vec",
            "VecDeque" => "VecDeque",
            _ => return Ok(None),
        };
        if path.segments[1].name != "new" {
            return Ok(None);
        }
        if !args.is_empty() {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!("`{owner}::new` expects no arguments"),
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let ty = associated_constructor(path, explicit, &self.expected, span).ok_or_else(|| {
            Diagnostic::new(
                ErrorCode::Backend,
                span,
                format!(
                    "cannot determine the element type of `{owner}::new`; annotate the \
                     binding as `own {owner}[T]` or write `{owner}[T]::new()`"
                ),
            )
            .with_subcode(if owner == "VecDeque" {
                "DEQUE_ELEMENT"
            } else {
                "VEC_ELEMENT"
            })
        })?;
        let element = elem_of(ty.strip_mode()).ok_or_else(|| {
            Diagnostic::new(
                ErrorCode::Backend,
                span,
                format!(
                    "cannot determine the element type of `{owner}::new`; annotate the \
                     binding as `own {owner}[T]` or write `{owner}[T]::new()`"
                ),
            )
            .with_subcode(if owner == "VecDeque" {
                "DEQUE_ELEMENT"
            } else {
                "VEC_ELEMENT"
            })
        })?;
        if head_name(&element) == "?" {
            return Err(Diagnostic::new(
                ErrorCode::Backend,
                span,
                format!(
                    "cannot determine the element type of `{owner}::new`; annotate the \
                     binding as `own {owner}[T]` or write `{owner}[T]::new()`"
                ),
            )
            .with_subcode(if owner == "VecDeque" {
                "DEQUE_ELEMENT"
            } else {
                "VEC_ELEMENT"
            }));
        }
        self.refuse_nested_owned_container(&element, "Vec", &ty.describe(), span)?;
        // A nominal element is admitted when its `Free` impl is resolvable: the
        // runtime owns nothing for it (kind 0) and the injected `__lat_drop_vec`
        // drains the vector and frees each element with `T::free` (D-01.2).
        let Some(kind) = self
            .element_kind(&element)
            .or_else(|| self.element_copy_or_parameter(&element).then_some(0))
            .or_else(|| {
                self.method_signature(&element, "free")
                    .is_some()
                    .then_some(0)
            })
        else {
            // The element type may be a library type this program only
            // named in the container's annotation (D-127): record its
            // nominal key so the declaration — and a derived `Free` on
            // it — is spliced and the next round admits the container.
            self.record_standard_nominal(&element);
            return Err(Diagnostic::new(
                ErrorCode::Backend,
                span,
                format!(
                    "`{owner}[{}]` needs element drop glue, and `{}` has no `Free` impl \
                     (DEVIATIONS D-01.2): write `#[derive(Free)]` or `impl Free for {}` so \
                     the container can release its elements",
                    element.describe(),
                    element.describe(),
                    element.strip_mode().describe()
                ),
            )
            .with_subcode(if owner == "VecDeque" {
                "DEQUE_ELEMENT"
            } else {
                "VEC_ELEMENT"
            }));
        };
        let value = self.emit(
            Op::Call {
                target: CallTarget::Builtin("__lat_vec_new".to_string()),
                nargs: 0,
            },
            vec![],
            vec![],
        );
        self.annotate_call(value, vec![], vec![ty.clone()], BTreeMap::new());
        self.mark_element_shape(value, &element, kind, span);
        Ok(Some(Typed {
            op: Operand::Value(value),
            ty,
            label: Label::Public,
        }))
    }

    /// `Option[T]` from a runtime condition: `Some(payload)` on the `true` edge,
    /// `None` on the `false` edge, joined as one value.
    ///
    /// The payload is evaluated *inside* the `Some` region. That matters: an
    /// element read out of range must not happen at all, not happen and be
    /// discarded, because the native backend would read past the live elements.
    fn lower_option_branch(
        &mut self,
        cond: ValueId,
        payload_ty: &Type,
        span: Span,
        payload: &mut dyn FnMut(&mut Self) -> Result<ValueId, Diagnostic>,
    ) -> Result<Typed, Diagnostic> {
        let result_ty = named_type("Option", vec![TypeArg::Type(payload_ty.clone())], span);
        let some_region = self.new_region("vec.some");
        let none_region = self.new_region("vec.none");
        let join = self.new_region("vec.join");
        let current = self.regions[self.cur].id;
        self.set_term(
            current,
            Terminator::Br {
                cond,
                then_args: vec![],
                then_region: some_region,
                else_args: vec![],
                else_region: none_region,
            },
        );

        self.cur = self.index_of(some_region);
        let value = payload(self)?;
        let some_value = self.construct_variant_typed(
            "Option",
            "Some",
            result_ty.clone(),
            vec![value],
            Label::Public,
            span,
        );
        let some_value = self.materialise(&some_value);
        self.set_term(
            some_region,
            Terminator::Jmp {
                target: join,
                args: vec![some_value],
            },
        );

        self.cur = self.index_of(none_region);
        let none_value = self.construct_variant_typed(
            "Option",
            "None",
            result_ty.clone(),
            vec![],
            Label::Public,
            span,
        );
        let none_value = self.materialise(&none_value);
        self.set_term(
            none_region,
            Terminator::Jmp {
                target: join,
                args: vec![none_value],
            },
        );

        let join_index = self.index_of(join);
        self.cur = join_index;
        let result = self.fresh_value();
        self.regions[join_index]
            .params
            .push((result, result_ty.clone()));
        Ok(Typed {
            op: Operand::Value(result),
            ty: result_ty,
            label: Label::Public,
        })
    }

    /// `Result[ok, err]` from a runtime condition: the `Ok` payload on the
    /// `true` edge, the `Err` payload on the `false` edge, joined as one value.
    ///
    /// The payloads are evaluated in their own regions, for `lower_option_branch`'s
    /// reason: a write that the guard forbids must not happen and be discarded.
    #[allow(clippy::too_many_arguments)] // `lower_option_branch` plus the two proof hypotheses, one per edge
    fn lower_result_branch(
        &mut self,
        cond: ValueId,
        result_ty: &Type,
        span: Span,
        ok_hyps: Vec<LinExpr>,
        err_hyps: Vec<LinExpr>,
        ok: &mut dyn FnMut(&mut Self) -> Result<Vec<ValueId>, Diagnostic>,
        err: &mut dyn FnMut(&mut Self) -> Result<Vec<ValueId>, Diagnostic>,
    ) -> Result<Typed, Diagnostic> {
        let ok_region = self.new_region("res.ok");
        let err_region = self.new_region("res.err");
        let join = self.new_region("res.join");
        // Ghost state is per-edge, as in `lower_if`: what the `Ok` region learns
        // (a length that grew, say) must not be assumed in `Err`, and neither may
        // leak past the join.
        let saved_hyps = self.hyps.clone();
        let saved_ranges = self.ranges.clone();
        let saved_contract_defs = self.contract_defs.clone();
        let saved_quantified_requires = self.quantified_requires.clone();
        let current = self.regions[self.cur].id;
        self.set_term(
            current,
            Terminator::Br {
                cond,
                then_args: vec![],
                then_region: ok_region,
                else_args: vec![],
                else_region: err_region,
            },
        );

        // The guard is a proof, not only a branch: what the condition states in
        // ghost form becomes a hypothesis of the region, exactly as `lower_if`
        // does with `constraints_of`.
        self.hyps.extend(ok_hyps);
        self.cur = self.index_of(ok_region);
        self.capture_region_context(ok_region);
        let payload = ok(self)?;
        // The payload is where the region's facts are added (an append states the
        // new length), so the context is captured once they are in.
        self.capture_region_context(ok_region);
        let value = self.construct_variant_typed(
            "Result",
            "Ok",
            result_ty.clone(),
            payload,
            Label::Public,
            span,
        );
        let value = self.materialise(&value);
        self.set_term(
            ok_region,
            Terminator::Jmp {
                target: join,
                args: vec![value],
            },
        );

        self.hyps.assign(saved_hyps.clone());
        self.ranges = saved_ranges.clone();
        self.contract_defs = saved_contract_defs.clone();
        self.quantified_requires = saved_quantified_requires.clone();
        self.hyps.extend(err_hyps);
        self.cur = self.index_of(err_region);
        self.capture_region_context(err_region);
        let payload = err(self)?;
        self.capture_region_context(err_region);
        let value = self.construct_variant_typed(
            "Result",
            "Err",
            result_ty.clone(),
            payload,
            Label::Public,
            span,
        );
        let value = self.materialise(&value);
        self.set_term(
            err_region,
            Terminator::Jmp {
                target: join,
                args: vec![value],
            },
        );

        self.hyps.assign(saved_hyps);
        self.ranges = saved_ranges;
        self.contract_defs = saved_contract_defs;
        self.quantified_requires = saved_quantified_requires;
        let join_index = self.index_of(join);
        self.cur = join_index;
        self.capture_region_context(join);
        let result = self.fresh_value();
        self.regions[join_index]
            .params
            .push((result, result_ty.clone()));
        Ok(Typed {
            op: Operand::Value(result),
            ty: result_ty.clone(),
            label: Label::Public,
        })
    }

    /// The fixed-capacity buffer methods of §12.2 (`StringBuf[cap]`,
    /// `ByteBuf[cap]`).
    ///
    /// The layout is `lower_buffer_new`'s: a dynamic length in the first eight
    /// bytes, the inline bytes after it. Everything here is therefore a header
    /// read or a header write — no runtime symbol, and the same two
    /// instructions in both executors.
    ///
    /// `try_push` appends one byte under a guard; the guard is a real branch, so
    /// the store and the header write happen in the region the capacity admits.
    ///
    /// What is *not* here needs a view of the inline bytes or a bounded copy
    /// (`as_str`, `as_bytes`, `as_mut_bytes`, `from_str`), and `DynVec` is
    /// not started at all: DEVIATIONS D-01.4 states each remainder and why it
    /// is one.
    fn lower_buffer_method(
        &mut self,
        name: &str,
        receiver: &Type,
        recv: &Expr,
        ops: &[u32],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        if !matches!(
            head_name(receiver).as_str(),
            "StringBuf" | "ByteBuf" | "DynVec"
        ) {
            return Ok(None);
        }
        let u64_ty = || path_type("u64", span);
        let typed = match name {
            // §12.2 `is_empty(&self) -> bool`: the stored length is zero.
            "is_empty" => {
                if ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`is_empty` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let index = self.const_operand(0, u64_ty());
                let length = self.emit_typed(
                    Op::Read { ty: "u64".into() },
                    vec![ops[0], index],
                    Vec::new(),
                    u64_ty(),
                );
                let zero = self.const_operand(0, u64_ty());
                let v = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Eq),
                    vec![length, zero],
                    vec![],
                );
                Typed {
                    op: Operand::Value(v),
                    ty: path_type("bool", span),
                    label: Label::Public,
                }
            }
            // §12.2 `try_push(&mut self, v: own T) -> Result[(), (own T, n)]`:
            // the byte is stored at `#len` and the header grows, or the guard
            // fails and the value comes back with the capacity — never dropped,
            // never silently discarded. The elements of a `ByteBuf` are bytes;
            // `StringBuf` has no `try_push` in §12.2 (it has `try_from_str`) and
            // its element is not pinned to `u8`, so it is refused rather than
            // guessed.
            "try_push" => {
                let element = dynvec_element(receiver);
                if element.is_none() && head_name(receiver) != "ByteBuf" {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`try_push` is defined for `ByteBuf[cap]` and `DynVec[T, cap]`: a text \
                         buffer takes `try_from_str`, and its element is not a `u8` by \
                         definition (DEVIATIONS D-01.4)",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let stride = match &element {
                    Some(element) => dynvec_stride(element).ok_or_else(|| {
                        Diagnostic::new(
                            ErrorCode::Erasure,
                            span,
                            format!(
                                "`DynVec[{}]::try_push` needs the element's byte stride, and \
                                 lowering computes one only for scalars (DEVIATIONS D-01.4)",
                                element.describe()
                            ),
                        )
                        .with_subcode("BUFFER_CAPACITY")
                    })?,
                    None => 1,
                };
                let data_offset = buffer_data_offset(stride);
                if ops.len() != 2 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`try_push` takes exactly one argument",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let capacity = buffer_capacity(receiver)
                    .and_then(|expr| lin_of(&expr))
                    .and_then(|expr| expr.as_constant())
                    .and_then(|capacity| u64::try_from(capacity).ok())
                    .ok_or_else(|| {
                        Diagnostic::new(
                            ErrorCode::Erasure,
                            span,
                            "`try_push` requires a concrete capacity before LIR erasure",
                        )
                        .with_subcode("BUFFER_CAPACITY")
                    })?;
                let base = ops[0];
                let value = ops[1];
                let index = self.const_operand(0, path_type("u64", span));
                let length = self.emit_typed(
                    Op::Read { ty: "u64".into() },
                    vec![base, index],
                    Vec::new(),
                    path_type("u64", span),
                );
                let cap_value = self.const_operand(capacity as i128, path_type("u64", span));
                let cond = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Lt),
                    vec![length, cap_value],
                    vec![],
                );
                // `#len + 8` addresses the byte after the header, `#len + 1` is
                // the new length. Both are wrapping adds on purpose: the guard
                // above is the bound that matters, and a live length never
                // approaches `u64::MAX`.
                // The data area is an address, not an index bias: the first
                // element sits `data_offset` bytes into the block, and the live
                // length indexes the elements from there.
                let start = self.const_operand(i128::from(data_offset), path_type("u64", span));
                // The data area as a view of the live bytes: `SliceAt` carries
                // both the address and the stored length, so a value declared
                // `&[u8]` really is a slice (D-01.4).
                let data = self.emit_typed(
                    Op::SliceAt { ty: "u8".into() },
                    vec![base, start, length],
                    Vec::new(),
                    slice_view_ty(path_type("u8", span), span),
                );
                let offset = length;
                let one = self.const_operand(1, path_type("u64", span));
                let next = self.emit(
                    Op::Arith {
                        kind: ArithKind::Add,
                        ty: PrimTy::U64,
                        mode: ArithMode::Wrap,
                    },
                    vec![length, one],
                    vec![],
                );
                // The header read *is* the length of the buffer, and a
                // successful append makes it `#len + 1`: those two facts are what
                // makes a view of the bytes usable inside the `Ok` region, where
                // `i < #len(view)` becomes provable (DEVIATIONS D-01.4).
                let len_atom = format!("#len({})", expr_text(recv));
                self.add_ghost_eq(
                    LinExpr::var(len_atom.clone()),
                    LinExpr::var(format!("#v{length}")),
                );
                self.ranges.insert(
                    format!("#v{length}"),
                    VarRange {
                        lo: Some(0),
                        hi: None,
                        integer: true,
                    },
                );
                let element_key = element
                    .as_ref()
                    .map(type_key)
                    .unwrap_or_else(|| "u8".to_string());
                let ok_atom = len_atom.clone();
                let ok_atom_inner = ok_atom.clone();
                let err_atom = len_atom;
                let unit_ty = Type::unit(span);
                // The refused value keeps *its* type: a `DynVec[u32]` hands back a
                // `u32`, so a `u8` slot here was not just a wrong annotation — the
                // native backend stored an i32 through an i8 field (D-01.4).
                let refused_ty = element.clone().unwrap_or_else(|| path_type("u8", span));
                let err_ty = Type::new(
                    TypeKind::Tuple(vec![refused_ty, path_type("u64", span)]),
                    span,
                );
                let result_ty = named_type(
                    "Result",
                    vec![TypeArg::Type(unit_ty), TypeArg::Type(err_ty.clone())],
                    span,
                );
                let err_ty_ok = err_ty.clone();
                // The guard as a proof: inside `Ok` the buffer was not full, so
                // `#len < cap` holds and a counter increment cannot pass the
                // capacity — the same bound the owned-vector runtime relies on
                // (`lat_str_push`/`lat_vec_push` add one under the same guard).
                let length_atom = LinExpr::var(format!("#v{length}"));
                let cap_atom = LinExpr::constant(i128::from(capacity));
                let ok_hyps = vec![length_atom
                    .clone()
                    .sub(&cap_atom)
                    .add(&LinExpr::constant(1))];
                let err_hyps = vec![cap_atom.sub(&length_atom)];
                self.lower_result_branch(
                    cond,
                    &result_ty,
                    span,
                    ok_hyps,
                    err_hyps,
                    &mut move |this| {
                        this.add_ghost_eq(
                            LinExpr::var(ok_atom_inner.clone()),
                            LinExpr::var(format!("#v{next}")),
                        );
                        this.add_ghost_eq(
                            LinExpr::var(format!("#v{next}")),
                            LinExpr::var(format!("#v{length}")).add(&LinExpr::constant(1)),
                        );
                        this.emit_void(
                            Op::Write {
                                ty: element_key.clone(),
                            },
                            vec![data, offset, value],
                            vec![],
                        );
                        let zero = this.const_operand(0, path_type("u64", span));
                        this.emit_void(
                            Op::Write { ty: "u64".into() },
                            vec![base, zero, next],
                            vec![],
                        );
                        Ok(Vec::new())
                    },
                    &mut move |this| {
                        this.add_ghost_eq(
                            LinExpr::var(err_atom.clone()),
                            LinExpr::var(format!("#v{length}")),
                        );
                        let tuple = this.emit_typed(
                            Op::Tuple(2),
                            vec![value, cap_value],
                            Vec::new(),
                            err_ty_ok.clone(),
                        );
                        Ok(vec![tuple])
                    },
                )?
            }
            // §12.2 `as_bytes(&self) -> &[u8]` and `as_mut_bytes(&mut self) ->
            // &mut [u8]`: the inline bytes after the header, with the stored
            // length. The ABI carries a pointer without a length, so the view is
            // the block pointer plus a recorded shift and a recorded length
            // (DEVIATIONS D-01.4): `.len()` inside this function answers from
            // the header read made here, and indexing is shifted past the
            // header. Text (`as_str`) is refused: a native `&str` is read through
            // the runtime header, which a buffer does not have.
            "as_bytes" | "as_mut_bytes" => {
                if head_name(receiver) != "ByteBuf" {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!(
                            "`{name}` is defined for `ByteBuf[cap]`: an `&str` needs the runtime \
                             string header, and a `StringBuf` does not have one — that is the \
                             view-with-a-length ABI decision still open (DEVIATIONS D-01.4)"
                        ),
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                if ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!("`{name}` takes no arguments"),
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let header = self.const_operand(0, u64_ty());
                let length = self.emit_typed(
                    Op::Read { ty: "u64".into() },
                    vec![ops[0], header],
                    Vec::new(),
                    u64_ty(),
                );
                let first = buffer_data_offset(1);
                let first = self.const_operand(i128::from(first), u64_ty());
                // The view is one value: the byte at `first` and the stored
                // length. `SliceAt` puts both in it, so nothing has to remember
                // the length on the side.
                let data = self.emit_typed(
                    Op::SliceAt { ty: "u8".into() },
                    vec![ops[0], first, length],
                    Vec::new(),
                    slice_view_ty(path_type("u8", span), span),
                );
                let slice_ty = Type::new(
                    TypeKind::Borrow {
                        lifetime: None,
                        mutable: name == "as_mut_bytes",
                        inner: Box::new(Type::new(
                            TypeKind::Slice(Box::new(path_type("u8", span))),
                            span,
                        )),
                    },
                    span,
                );
                Typed {
                    op: Operand::Value(data),
                    ty: slice_ty,
                    label: Label::Public,
                }
            }
            // §12.2 `as_slice(&self) -> &[T]`: the elements after the padded
            // header, as long as the stored length. Same shape as `as_bytes` on
            // a `ByteBuf`, with the element stride deciding the shift.
            "as_slice" => {
                let element = dynvec_element(receiver).ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`as_slice` is defined for `DynVec[T, cap]`",
                    )
                    .with_subcode("TYPE_MISMATCH")
                })?;
                if ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`as_slice` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let stride = dynvec_stride(&element).ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Erasure,
                        span,
                        format!(
                            "`DynVec[{}]::as_slice` needs the element's byte stride, and \
                             lowering computes one only for scalars (DEVIATIONS D-01.4)",
                            element.describe()
                        ),
                    )
                    .with_subcode("BUFFER_CAPACITY")
                })?;
                let header = self.const_operand(0, u64_ty());
                let length = self.emit_typed(
                    Op::Read { ty: "u64".into() },
                    vec![ops[0], header],
                    Vec::new(),
                    u64_ty(),
                );
                let first = buffer_data_offset(stride) / stride;
                let first = self.const_operand(i128::from(first), u64_ty());
                let data = self.emit_typed(
                    Op::SliceAt {
                        ty: type_key(&element),
                    },
                    vec![ops[0], first, length],
                    Vec::new(),
                    slice_view_ty(element.clone(), span),
                );
                let slice_ty = Type::new(
                    TypeKind::Borrow {
                        lifetime: None,
                        mutable: false,
                        inner: Box::new(Type::new(
                            TypeKind::Slice(Box::new(element.clone())),
                            span,
                        )),
                    },
                    span,
                );
                Typed {
                    op: Operand::Value(data),
                    ty: slice_ty,
                    label: Label::Public,
                }
            }
            // §12.2 `get(&self, i) -> Option[&T]`: a checked form, so the
            // guard `i < #len` is a real branch and the read can neither trap
            // nor need an obligation. The element is read where it lives (past
            // the length header, `stride` apart); the borrow of a `Copy` scalar
            // is the value itself, so the payload needs no address of its own
            // (DEVIATIONS D-79).
            "get" if head_name(receiver) == "DynVec" => {
                if ops.len() != 2 {
                    return Err(
                        Diagnostic::new(ErrorCode::Type, span, "`get` expects an index")
                            .with_subcode("TYPE_MISMATCH"),
                    );
                }
                let element = dynvec_element(receiver).ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`get` is defined for `DynVec[T, cap]`",
                    )
                    .with_subcode("TYPE_MISMATCH")
                })?;
                let stride = dynvec_stride(&element).ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Erasure,
                        span,
                        format!(
                            "`DynVec[{}]::get` needs the element's byte stride, and lowering \
                             computes one only for scalars (DEVIATIONS D-01.4)",
                            element.describe()
                        ),
                    )
                    .with_subcode("BUFFER_CAPACITY")
                })?;
                let header = self.const_operand(0, u64_ty());
                let length = self.emit_typed(
                    Op::Read { ty: "u64".into() },
                    vec![ops[0], header],
                    Vec::new(),
                    u64_ty(),
                );
                let in_range = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Lt),
                    vec![ops[1], length],
                    vec![],
                );
                let borrowed = borrowed_type(element.clone(), span);
                let mut read = |this: &mut Self| {
                    let first =
                        this.const_operand(i128::from(buffer_data_offset(stride)), u64_ty());
                    let data =
                        this.emit(Op::Offset { ty: "u8".into() }, vec![ops[0], first], vec![]);
                    Ok(this.emit_typed(
                        Op::Read {
                            ty: type_key(&element),
                        },
                        vec![data, ops[1]],
                        Vec::new(),
                        borrowed.clone(),
                    ))
                };
                return self
                    .lower_option_branch(in_range, &borrowed, span, &mut read)
                    .map(Some);
            }
            // §12.2 gives `get_mut` a `&mut T` payload. Writing through that
            // borrow is the place discipline of §3.4 (the root of a place must
            // be a `mut` binding, and a payload is not one), which is the case
            // D-82 still defers for an element. Handing out a `&mut T` that
            // cannot be written would be a value with no use, so the refusal
            // names both readable alternatives instead (DEVIATIONS D-79).
            "get_mut" => {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    "`get_mut` needs a writable place through the returned `&mut T`; writing \
                     through a borrow of an element is still deferred to the place discipline \
                     of §3.4 (DEVIATIONS D-82). Read with `get`, or take a writable view with \
                     `as_slice`/`as_mut_bytes`",
                )
                .with_subcode("TYPE_MISMATCH"));
            }
            // §12.2 gives `get` to sequences. A fixed buffer's bytes or text
            // are read as a view, not element by element: `ByteBuf` has
            // `as_bytes`/`as_mut_bytes`, `StringBuf` has `as_str`.
            "get" => {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    "`get` is defined for `DynVec[T, cap]`; a buffer's contents are a view \
                     (`as_bytes`/`as_str`), and `get` is not in §12.2 for it \
                     (DEVIATIONS D-01.4)",
                )
                .with_subcode("TYPE_MISMATCH"));
            }
            // §12.2 `clear(&mut self)`: reset the length, keep the allocation.
            // The bytes are not touched — they are not live past the length, and
            // a buffer of `Copy` bytes has nothing to release.
            "clear" => {
                if ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`clear` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let index = self.const_operand(0, u64_ty());
                let zero = self.const_operand(0, u64_ty());
                self.emit_void(
                    Op::Write { ty: "u64".into() },
                    vec![ops[0], index, zero],
                    Vec::new(),
                );
                Typed::unit(span)
            }
            _ => return Ok(None),
        };
        Ok(Some(typed))
    }

    /// The `Vec[T]` methods of §12.2, executed by the owned-vector runtime.
    ///
    /// Like a `String`, the object has a stable address, so `push(&mut self, v)`
    /// and `clear(&mut self)` mutate the receiver in place and a `&mut Vec[T]`
    /// parameter appends to the caller's vector.
    /// Whether a vector element is `Copy`, or a type parameter whose `Copy`-ness
    /// is only settled by monomorphisation.
    fn element_copy_or_parameter(&self, element: &Type) -> bool {
        self.table.holds(element, "Copy") || self.generic_bounds.contains_key(&head_name(element))
    }

    /// `Box[T]` (§12.2): one heap element.
    ///
    /// The object is the vector object with one element, so the whole container
    /// reuses `__lat_vec_*` — including the element kind, which is what releases
    /// an owned `T` on `free`. Nothing in the runtime has to know `Box` exists.
    fn lower_box_method(
        &mut self,
        name: &str,
        receiver: &Type,
        ops: &[u32],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        if head_name(receiver) != "Box" {
            return Ok(None);
        }
        let element = elem_of(receiver.strip_mode()).ok_or_else(|| {
            Diagnostic::new(
                ErrorCode::Backend,
                span,
                "cannot determine the element type of `Box`; write `Box[T]`",
            )
            .with_subcode("BOX_ELEMENT")
        })?;
        let call = |this: &mut Self, target: &str, operands: Vec<u32>, ret: Type| -> ValueId {
            let value = this.emit(
                Op::Call {
                    target: CallTarget::Builtin(target.to_string()),
                    nargs: operands.len() as u32,
                },
                operands,
                vec![],
            );
            this.annotate_call(value, vec![], vec![ret.clone()], BTreeMap::new());
            value
        };
        match name {
            // The address of the element is the `&T` itself: an aggregate's LIR
            // value is its address, and a scalar is loaded out of the block. No
            // deref is involved either way, because the surface has none.
            "get" | "borrow" | "as_ref" => {
                if ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`Box::get` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let borrow = Type::new(
                    TypeKind::Borrow {
                        lifetime: None,
                        mutable: false,
                        inner: Box::new(element),
                    },
                    span,
                );
                let value = call(self, "__lat_vec_at_last", vec![ops[0]], borrow.clone());
                Ok(Some(Typed {
                    op: Operand::Value(value),
                    ty: borrow,
                    label: Label::Public,
                }))
            }
            // `take(own self) -> T`: the element moves out and the block goes.
            // A `&self`/`&mut self` receiver cannot do this — that is the point
            // of the linear receiver, and the checker enforces the mode.
            "take" | "into_inner" => {
                if ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`Box::take` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let value = call(self, "__lat_vec_at_last", vec![ops[0]], element.clone());
                self.emit_void(
                    Op::Call {
                        target: CallTarget::Builtin("__lat_vec_shrink".to_string()),
                        nargs: 1,
                    },
                    vec![ops[0]],
                    vec![],
                );
                // The element is out; the object (and, for an owning element,
                // nothing else) goes now: `shrink` took the element out of the
                // length, so `free` releases the block and the object only.
                self.emit_void(
                    Op::Call {
                        target: CallTarget::Builtin("__lat_vec_free".to_string()),
                        nargs: 1,
                    },
                    vec![ops[0]],
                    vec![],
                );
                Ok(Some(Typed {
                    op: Operand::Value(value),
                    ty: element,
                    label: Label::Public,
                }))
            }
            // `free(own self)` releases the element by its kind — the same path
            // `Vec` uses, so `Box[String]` does not leak. A nominal element has
            // no runtime kind, so the element's own `Free` releases it here and
            // kind 0 leaves the runtime nothing to do.
            "free" | "close" | "drop" => {
                let region = receiver.describe();
                self.refuse_nested_owned_container(&element, "Box", &region, span)?;
                if self.element_needs_program_free(&element) {
                    let Some(sig) = self.method_signature(&element, "free") else {
                        return Err(Diagnostic::new(
                            ErrorCode::Backend,
                            span,
                            format!(
                                "`Box[{}]` cannot be released: `{}` has no `Free` impl, so \
                                 nothing would free its element (DEVIATIONS D-01.2). Write \
                                 `#[derive(Free)]` or `impl Free for {}`",
                                element.describe(),
                                element.describe(),
                                element.strip_mode().describe()
                            ),
                        )
                        .with_subcode("BOX_ELEMENT"));
                    };
                    // The element is released *through the live block* and the
                    // block goes after it: `take` hands back an address into the
                    // block it has just freed, which for an aggregate is a
                    // dangling pointer (D-01.3 records the same defect on
                    // `Box[aggregate]::take` in native). `at_last` keeps the
                    // block alive for the element's own `Free`, which frees what
                    // the element owns; `__lat_vec_free` then frees the block.
                    let address = self.emit(
                        Op::Call {
                            target: CallTarget::Builtin("__lat_vec_at_last".to_string()),
                            nargs: 1,
                        },
                        vec![ops[0]],
                        vec![],
                    );
                    self.annotate_call(address, vec![], vec![element.clone()], BTreeMap::new());
                    // A void call, annotated as one: the trait signature carries
                    // `Self` as its result type, and passing that through would
                    // type the call as returning the element.
                    let freed = self.emit(
                        Op::Call {
                            target: CallTarget::Builtin(sig.symbol.clone()),
                            nargs: 1,
                        },
                        vec![address],
                        vec![],
                    );
                    self.annotate_call(
                        freed,
                        vec![element.clone()],
                        vec![Type::unit(span)],
                        BTreeMap::new(),
                    );
                }
                self.emit_void(
                    Op::Call {
                        target: CallTarget::Builtin("__lat_vec_free".to_string()),
                        nargs: 1,
                    },
                    vec![ops[0]],
                    vec![],
                );
                Ok(Some(Typed::unit(span)))
            }
            "is_empty" => {
                let length = call(self, "__lat_vec_len", vec![ops[0]], path_type("u64", span));
                let zero = self.const_operand(0, path_type("u64", span));
                let value = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Eq),
                    vec![length, zero],
                    vec![],
                );
                Ok(Some(Typed {
                    op: Operand::Value(value),
                    ty: path_type("bool", span),
                    label: Label::Public,
                }))
            }
            _ => Ok(None),
        }
    }

    /// `Box[T]::new(v: own T) -> own Box[T]` (§12.2): allocate the object, record
    /// what the element owns, and push it — the vector object with one element.
    fn lower_box_new(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let ExprKind::Path {
            path,
            args: explicit,
        } = &callee.kind
        else {
            return Ok(None);
        };
        if path.segments.len() < 2
            || path.segments[path.segments.len() - 2].name != "Box"
            || path.segments.last().map(|id| id.name.as_str()) != Some("new")
        {
            return Ok(None);
        }
        if args.len() != 1 {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                "`Box::new` expects exactly one value",
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let value = self.lower_expr(&args[0])?;
        // The element type comes from the argument, or from the declaration.
        let element = match head_name(&value.ty).as_str() {
            "?" => elem_of(
                &self
                    .expected
                    .as_ref()
                    .map(|t| t.strip_mode().clone())
                    .unwrap_or_else(|| named_type("Box", explicit.to_vec(), span)),
            )
            .ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Backend,
                    span,
                    "cannot determine the element type of `Box::new`; write `Box[T]::new(v)` \
                     or annotate the binding as `own Box[T]`",
                )
                .with_subcode("BOX_ELEMENT")
            })?,
            _ => value.ty.strip_mode().clone(),
        };
        self.refuse_nested_owned_container(&element, "Box", "Box", span)?;
        let Some(kind) = self
            .element_kind(&element)
            .or_else(|| self.element_copy_or_parameter(&element).then_some(0))
            .or_else(|| {
                self.method_signature(&element, "free")
                    .is_some()
                    .then_some(0)
            })
        else {
            self.record_standard_nominal(&element);
            return Err(Diagnostic::new(
                ErrorCode::Backend,
                span,
                format!(
                    "`Box[{}]` needs element drop glue, and `{}` has no `Free` impl \
                     (DEVIATIONS D-01.2): write `#[derive(Free)]` or `impl Free for {}`",
                    element.describe(),
                    element.describe(),
                    element.strip_mode().describe()
                ),
            )
            .with_subcode("BOX_ELEMENT"));
        };
        let boxed = named_type("Box", explicit.to_vec(), span);
        let ty = Type::new(TypeKind::Own(Box::new(boxed)), span);
        let object = self.emit(
            Op::Call {
                target: CallTarget::Builtin("__lat_vec_new".to_string()),
                nargs: 0,
            },
            vec![],
            vec![],
        );
        self.annotate_call(object, vec![], vec![ty.clone()], BTreeMap::new());
        self.mark_element_shape(object, &element, kind, span);
        let payload = self.materialise(&value);
        self.emit_void(
            Op::Call {
                target: CallTarget::Builtin("__lat_vec_push".to_string()),
                nargs: 2,
            },
            vec![object, payload],
            vec![],
        );
        Ok(Some(Typed {
            op: Operand::Value(object),
            ty,
            label: Label::Public,
        }))
    }

    /// Whether releasing the element needs the *program*: a nominal type whose
    /// `Free` impl is ordinary code, which the runtime cannot call (D-01.2).
    ///
    /// `Copy` elements own nothing and `String`/`Vec` elements have a runtime
    /// kind, so neither of them is this case.
    fn element_needs_program_free(&self, element: &Type) -> bool {
        // A container element inherits the question: the runtime frees a nested
        // vector's block but cannot reach *its* elements, so `Vec[Vec[Bag]]`
        // needs the program just as `Vec[Bag]` does (D-01.2).
        if matches!(head_name(element).as_str(), "Vec" | "Box") {
            if let Some(inner) = elem_of(element.strip_mode()) {
                return self.element_needs_program_free(&inner);
            }
        }
        self.element_kind(element).is_none() && !self.element_copy_or_parameter(element)
    }

    /// Whether the element is a container that itself needs program glue
    /// (`Vec[Vec[Bag]]`, `Box[Vec[Bag]]`). Releasing such an element would need
    /// `Free for Vec[T]`, and a monomorphised impl keeps `T` in its body, so the
    /// erasure stage has no layout for it (D-01.2). Refused, not leaked.
    fn element_is_nested_owned_container(&self, element: &Type) -> bool {
        matches!(head_name(element).as_str(), "Vec" | "Box")
            && elem_of(element.strip_mode())
                .is_some_and(|inner| self.element_needs_program_free(&inner))
    }

    /// The one diagnostic for the nested case, so all three gates say the same
    /// thing about the same program (D-01.2).
    fn refuse_nested_owned_container(
        &self,
        element: &Type,
        container: &str,
        region: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        if !self.element_is_nested_owned_container(element) {
            return Ok(());
        }
        Err(Diagnostic::new(
            ErrorCode::Backend,
            span,
            format!(
                "`{region}` holds `{}`, whose own elements are released by the program: a \
                 container of containers that each own a resource needs `Free` on the inner \
                 container, and this build cannot instantiate that (DEVIATIONS D-01.2). \
                 Free the inner `{container}` yourself, or put it in a struct with \
                 `#[derive(Free)]`",
                element.describe()
            ),
        )
        .with_subcode("VEC_ELEMENT"))
    }

    /// What a vector element owns, as the runtime's element kind (D-01.2).
    ///
    /// `String` and `Vec` are heap objects of one shape, so releasing one is a
    /// payload free followed by the object; a `Vec` element recurses, which is
    /// what kind `2` tells the runtime. A nominal element with its own `Free`
    /// impl has no kind: its drop glue lives in the program, which the vector
    /// runtime cannot call, so it stays refused.
    fn element_kind(&self, element: &Type) -> Option<i64> {
        let element = element.strip_mode();
        if self.table.holds(element, "Copy") {
            return Some(0);
        }
        match head_name(element).as_str() {
            "String" => Some(1),
            "Vec" => Some(2),
            _ => None,
        }
    }

    fn lower_vec_method(
        &mut self,
        name: &str,
        receiver: &Type,
        ops: &[u32],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        // §12.2: `Vec[T]` and `VecDeque[T]` are one object and one runtime — the
        // deque adds the front operations (`push_front`/`pop_front`, D-01.3).
        // Keeping them in one place keeps the element rules (what a `clear` may
        // release, what `get` may copy) identical for both by construction.
        let head = head_name(receiver);
        if head != "Vec" && head != "VecDeque" {
            return Ok(None);
        }
        let is_deque = head == "VecDeque";
        // A deque declares the §12.2 surface and nothing else: falling through
        // to the generic method path for a vector-only name produced a type
        // error about a match, not a name error about the method (D-01.3).
        if is_deque && matches!(name, "remove" | "take_last") {
            return Err(Diagnostic::new(
                ErrorCode::Name,
                span,
                format!(
                    "unknown method `VecDeque::{name}`: §12.2 gives a deque `push_front`/\
                     `pop_front`, and `pop_front` is the removal it has"
                ),
            )
            .with_subcode("UNKNOWN_NAME"));
        }
        let u64_ty = || path_type("u64", span);
        let element = elem_of(receiver.strip_mode());
        // `push` is a move, so it is sound for any element the front end let in.
        // `clear`/`free` have to release what the elements own, so they need an
        // element kind (D-01.2).
        // `free`/`clear` reach the runtime only when the runtime knows how to
        // release the element. A nominal element is released by the program's
        // `Free` impl (the injected `Free for Vec[T]`), so the call falls through
        // to the ordinary method path instead of the intrinsic below; an element
        // with no `Free` at all is refused rather than leaked.
        let mut element_glue = false;
        if matches!(name, "clear" | "free" | "close" | "drop") {
            if let Some(element) = element.as_ref() {
                let region = receiver.describe();
                self.refuse_nested_owned_container(element, &head, &region, span)?;
                if self.element_needs_program_free(element) {
                    if self.method_signature(element, "free").is_none() {
                        return Err(Diagnostic::new(
                            ErrorCode::Backend,
                            span,
                            format!(
                                "`{head}[{}]` cannot be released: `{}` has no `Free` impl, so \
                                 nothing would free its elements (DEVIATIONS D-01.2). Write \
                                 `#[derive(Free)]` or `impl Free for {}`",
                                element.describe(),
                                element.describe(),
                                element.strip_mode().describe()
                            ),
                        )
                        .with_subcode(if is_deque {
                            "DEQUE_ELEMENT"
                        } else {
                            "VEC_ELEMENT"
                        }));
                    }
                    element_glue = true;
                }
            }
        }
        // `clone` deep-copies what the elements own, so it reaches the runtime
        // only when every nested element kind is one the runtime clones
        // (D-01.2): a `Copy` scalar, a `String`, or a `Vec` of those. A nominal
        // element that owns a resource clones through program glue the runtime
        // cannot call — the same refusal `free` makes for an element without
        // `Free`.
        if name == "clone" {
            let mut nested = element.clone();
            while let Some(elem) = nested {
                if self.element_kind(&elem).is_none() {
                    return Err(Diagnostic::new(
                        ErrorCode::Backend,
                        span,
                        format!(
                            "`{head}[{}]::clone` would copy the element, and `{}` owns a \
                             resource the runtime cannot clone (DEVIATIONS D-01.2); \
                             clone the element through its own `Clone` impl instead",
                            element.as_ref().map(|e| e.describe()).unwrap_or_default(),
                            elem.describe()
                        ),
                    )
                    .with_subcode(if is_deque {
                        "DEQUE_ELEMENT"
                    } else {
                        "VEC_ELEMENT"
                    }));
                }
                nested = elem_of(elem.strip_mode());
            }
        }
        // Draining the elements is a program: `__lat_drop_vec`/`__lat_drop_deque`
        // walks the container and calls `T::free` on each element before the
        // runtime releases the block. Emitted here, ahead of the runtime call
        // below, so both executors see the same two steps in the same order
        // (D-01.2).
        if element_glue {
            let helper = if is_deque {
                "__lat_drop_deque"
            } else {
                "__lat_drop_vec"
            };
            self.emit_injected_drop(helper, ops[0], receiver, span)?;
        }
        // The deque is the same block with the same two ends: its back is the
        // vector's `push`/`pop`, and its front is element 0 (D-01.3).
        let name = match (is_deque, name) {
            (true, "push_back") => "push",
            (true, "pop_back") => "pop",
            (_, other) => other,
        };
        // Read before the `builtin` closure borrows `self`: `get` copies the
        // element, and only a `Copy` element survives that (D-01.2).
        let element_copies = element
            .as_ref()
            .is_some_and(|element| self.table.holds(element, "Copy"));
        // Index 0 is both the front element and the insertion point of
        // `push_front`; it is created before the closure below borrows `self`.
        let zero_index = self.const_operand(0, u64_ty());
        let mut builtin = |target: &str, operands: Vec<u32>, ty: Type| {
            let value = self.emit(
                Op::Call {
                    target: CallTarget::Builtin(target.to_string()),
                    nargs: operands.len() as u32,
                },
                operands,
                vec![],
            );
            self.annotate_call(value, vec![], vec![ty.clone()], BTreeMap::new());
            Typed {
                op: Operand::Value(value),
                ty,
                label: Label::Public,
            }
        };
        let typed = match name {
            "len" | "is_empty" => {
                let length = builtin("__lat_vec_len", vec![ops[0]], u64_ty());
                let value = match length.op {
                    Operand::Value(value) => value,
                    Operand::Lit(_) => {
                        return Err(Diagnostic::new(
                            ErrorCode::Erasure,
                            span,
                            "`Vec::len` produced a literal instead of a runtime length",
                        )
                        .with_subcode("VEC_ELEMENT"))
                    }
                };
                if name == "len" {
                    length
                } else {
                    let zero = self.const_operand(0, u64_ty());
                    let v = self.emit(
                        Op::Cmp(lattice_ast::core::CmpPred::Eq),
                        vec![value, zero],
                        vec![],
                    );
                    Typed {
                        op: Operand::Value(v),
                        ty: path_type("bool", span),
                        label: Label::Public,
                    }
                }
            }
            // §12.2 `clone(&self) -> Self`: the deep copy the derived `Clone`
            // needs for an owned vector field. The element gate above refused
            // the kinds the runtime cannot clone.
            "clone" => {
                if ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`Vec::clone` takes no argument",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let ty = Type::new(TypeKind::Own(Box::new(receiver.strip_mode().clone())), span);
                builtin("__lat_vec_clone", vec![ops[0]], ty)
            }
            // §12.2 `get(&self, i) -> Option[&T]` and `pop(&mut self) ->
            // Option[T]`, as `Option[T]`: this slice holds `Copy` elements, so
            // selecting one copies it, and the borrow form needs a view whose
            // lifetime is tied to the vector (D-67) rather than a copy.
            "get" => {
                // §12.2 spells `get` as `Option[&T]`, and there is no deref in the
                // value language, so this build answers `Option[T]` by copying
                // the element. That is sound only for a `Copy` element: a copied
                // `String`/`Vec` handle would be released twice (D-01.2).
                if let Some(element) = element.as_ref() {
                    if !element_copies {
                        return Err(Diagnostic::new(
                            ErrorCode::Backend,
                            span,
                            format!(
                                "`{head}[{}]::get` would copy the element, and `{}` owns a \
                                 resource that the copy does not get (DEVIATIONS D-01.2); \
                                 take the element with `pop`/`pop_front`/`remove`, which \
                                 move it",
                                element.describe(),
                                element.describe()
                            ),
                        )
                        .with_subcode(if is_deque {
                            "DEQUE_ELEMENT"
                        } else {
                            "VEC_ELEMENT"
                        }));
                    }
                }
                if ops.len() != 2 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`Vec::get` expects an index",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let Some(element) = element.clone() else {
                    return Err(Diagnostic::new(
                        ErrorCode::Backend,
                        span,
                        "cannot determine the element type of `Vec::get`",
                    )
                    .with_subcode("VEC_ELEMENT"));
                };
                let length = builtin("__lat_vec_len", vec![ops[0]], u64_ty());
                let length_value = match length.op {
                    Operand::Value(value) => value,
                    Operand::Lit(_) => {
                        return Err(Diagnostic::new(
                            ErrorCode::Backend,
                            span,
                            "`Vec::get` produced a literal length",
                        )
                        .with_subcode("VEC_ELEMENT"))
                    }
                };
                let in_range = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Lt),
                    vec![ops[1], length_value],
                    vec![],
                );
                let mut read = |this: &mut Self| {
                    let value = this.emit(
                        Op::Call {
                            target: CallTarget::Builtin("__lat_vec_at".to_string()),
                            nargs: 2,
                        },
                        vec![ops[0], ops[1]],
                        vec![],
                    );
                    this.annotate_call(value, vec![], vec![element.clone()], BTreeMap::new());
                    Ok(value)
                };
                return self
                    .lower_option_branch(in_range, &element, span, &mut read)
                    .map(Some);
            }
            // §12.2 `remove(&mut self, i) -> Option[T]`: the value form, so it
            // needs no view either. The element is read before the tail moves,
            // which is what `__lat_vec_remove` guarantees on both sides.
            // `VecDeque` does not declare `remove`, and its front is what the
            // deque's own `pop_front` uses, so the name falls through there.
            "remove" if !is_deque => {
                if ops.len() != 2 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`Vec::remove` expects an index",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let Some(element) = element.clone() else {
                    return Err(Diagnostic::new(
                        ErrorCode::Backend,
                        span,
                        "cannot determine the element type of `Vec::remove`",
                    )
                    .with_subcode("VEC_ELEMENT"));
                };
                let length = builtin("__lat_vec_len", vec![ops[0]], u64_ty());
                let length_value = match length.op {
                    Operand::Value(value) => value,
                    Operand::Lit(_) => {
                        return Err(Diagnostic::new(
                            ErrorCode::Backend,
                            span,
                            "`Vec::remove` produced a literal length",
                        )
                        .with_subcode("VEC_ELEMENT"))
                    }
                };
                let in_range = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Lt),
                    vec![ops[1], length_value],
                    vec![],
                );
                let mut take = |this: &mut Self| {
                    let value = this.emit(
                        Op::Call {
                            target: CallTarget::Builtin("__lat_vec_remove".to_string()),
                            nargs: 2,
                        },
                        vec![ops[0], ops[1]],
                        vec![],
                    );
                    this.annotate_call(value, vec![], vec![element.clone()], BTreeMap::new());
                    Ok(value)
                };
                return self
                    .lower_option_branch(in_range, &element, span, &mut take)
                    .map(Some);
            }
            "pop" => {
                if !ops.is_empty() && ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`Vec::pop` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let Some(element) = element.clone() else {
                    return Err(Diagnostic::new(
                        ErrorCode::Backend,
                        span,
                        "cannot determine the element type of `Vec::pop`",
                    )
                    .with_subcode("VEC_ELEMENT"));
                };
                let length = builtin("__lat_vec_len", vec![ops[0]], u64_ty());
                let length_value = match length.op {
                    Operand::Value(value) => value,
                    Operand::Lit(_) => {
                        return Err(Diagnostic::new(
                            ErrorCode::Backend,
                            span,
                            "`Vec::pop` produced a literal length",
                        )
                        .with_subcode("VEC_ELEMENT"))
                    }
                };
                // `Some` on the non-empty edge: `lower_option_branch` reads
                // its condition as "produce the payload".
                let zero = self.const_operand(0, u64_ty());
                let filled = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Ne),
                    vec![length_value, zero],
                    vec![],
                );
                let mut take = |this: &mut Self| {
                    let value = this.emit(
                        Op::Call {
                            target: CallTarget::Builtin("__lat_vec_at_last".to_string()),
                            nargs: 1,
                        },
                        vec![ops[0]],
                        vec![],
                    );
                    this.annotate_call(value, vec![], vec![element.clone()], BTreeMap::new());
                    this.emit_void(
                        Op::Call {
                            target: CallTarget::Builtin("__lat_vec_shrink".to_string()),
                            nargs: 1,
                        },
                        vec![ops[0]],
                        vec![],
                    );
                    Ok(value)
                };
                return self
                    .lower_option_branch(filled, &element, span, &mut take)
                    .map(Some);
            }
            // §12.2 `push_front(&mut self, v: own T)`: element 0 is the front, so
            // this is an insertion at the head of the block, one `memmove` up.
            "push_front" if is_deque => {
                if ops.len() != 2 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`VecDeque::push_front` expects one element",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                builtin(
                    "__lat_vec_insert",
                    vec![ops[0], zero_index, ops[1]],
                    Type::unit(span),
                )
            }
            // §12.2 `pop_front(&mut self) -> Option[T]`: the front value leaves
            // and the tail shifts down — `remove(0)`, in the `Option` shape
            // `pop` already has.
            "pop_front" if is_deque => {
                if !ops.is_empty() && ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`VecDeque::pop_front` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let Some(element) = element.clone() else {
                    return Err(Diagnostic::new(
                        ErrorCode::Backend,
                        span,
                        "cannot determine the element type of `VecDeque::pop_front`",
                    )
                    .with_subcode(if is_deque {
                        "DEQUE_ELEMENT"
                    } else {
                        "VEC_ELEMENT"
                    }));
                };
                let length = builtin("__lat_vec_len", vec![ops[0]], u64_ty());
                let length_value = match length.op {
                    Operand::Value(value) => value,
                    Operand::Lit(_) => {
                        return Err(Diagnostic::new(
                            ErrorCode::Backend,
                            span,
                            "`VecDeque::pop_front` produced a literal length",
                        )
                        .with_subcode(if is_deque {
                            "DEQUE_ELEMENT"
                        } else {
                            "VEC_ELEMENT"
                        }))
                    }
                };
                let zero = self.const_operand(0, u64_ty());
                let filled = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Ne),
                    vec![length_value, zero],
                    vec![],
                );
                let mut take = |this: &mut Self| {
                    let value = this.emit(
                        Op::Call {
                            target: CallTarget::Builtin("__lat_vec_remove".to_string()),
                            nargs: 2,
                        },
                        vec![ops[0], zero_index],
                        vec![],
                    );
                    this.annotate_call(value, vec![], vec![element.clone()], BTreeMap::new());
                    Ok(value)
                };
                return self
                    .lower_option_branch(filled, &element, span, &mut take)
                    .map(Some);
            }
            "push" => {
                if ops.len() != 2 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!("`{head}::push` expects one element"),
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                builtin("__lat_vec_push", vec![ops[0], ops[1]], Type::unit(span))
            }
            // `take_last(&mut self) -> T`: the last element, moved out, with no
            // `Option` wrapper — what `pop` does minus the branch. It exists for
            // the injected drop helpers, which must not construct an enum in a
            // generic template (D-01.2), and it is the honest primitive behind
            // `pop`.
            "take_last" if !is_deque => {
                if !ops.is_empty() && ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`Vec::take_last` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let Some(element) = element.clone() else {
                    return Err(Diagnostic::new(
                        ErrorCode::Backend,
                        span,
                        "cannot determine the element type of `Vec::take_last`",
                    )
                    .with_subcode("VEC_ELEMENT"));
                };
                let value = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin("__lat_vec_at_last".to_string()),
                        nargs: 1,
                    },
                    vec![ops[0]],
                    vec![],
                );
                self.annotate_call(value, vec![], vec![element.clone()], BTreeMap::new());
                self.emit_void(
                    Op::Call {
                        target: CallTarget::Builtin("__lat_vec_shrink".to_string()),
                        nargs: 1,
                    },
                    vec![ops[0]],
                    vec![],
                );
                Typed {
                    op: Operand::Value(value),
                    ty: element,
                    label: Label::Public,
                }
            }
            "clear" => builtin("__lat_vec_clear", vec![ops[0]], Type::unit(span)),
            "free" | "close" | "drop" => builtin("__lat_vec_free", vec![ops[0]], Type::unit(span)),
            _ => return Ok(None),
        };
        Ok(Some(typed))
    }

    /// Expand one builtin formatting form (§3.4, §12.2).
    ///
    /// The parser has already validated the literal and the argument count; this
    /// is the typed half the specification places here: the arguments are
    /// ordinary expressions evaluated left to right exactly once, and the result
    /// is built as an `own String` by appending literal runs and rendered
    /// arguments. `format!` returns that string; `print!`/`println!` (resp.
    /// `eprint!`/`eprintln!`) append the newline, write the finished string once
    /// and free it. The write is the only effectful step and it carries `stdio`
    /// (§4.4), which is what makes the capability requirement bite: a function
    /// that prints must declare `eff(stdio)`, and declaring it without a
    /// reachable `&Cap[stdio]` is `E3005`.
    ///
    /// Rendering is type-directed because the hole decides it: `{}` and `{:?}`
    /// of a scalar are the same decimal/`true`/`'c'` text, `&str`/`String` pass
    /// through (Debug adds the quotes and escapes), and any other value is
    /// rendered by its derived `Debug` traversal, whose schema this pass knows
    /// and the call site does not. A type with no `#[derive(Debug)]` cannot be
    /// formatted, and `{}` on a user type asks for a `Display` impl that this
    /// implementation does not synthesize — both are diagnosed at the hole
    /// rather than silently rendered as something else.
    fn lower_builtin_fmt(
        &mut self,
        name: &Ident,
        tokens: &[lattice_ast::surface::TokenTree],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        use lattice_parser::builtin_fmt::{self, Segment};

        let spec = |message: String| Diagnostic::new(ErrorCode::Parse, span, message);
        let form = name.name.as_str();
        let Some((literal, raw_args)) = builtin_fmt::call_parts(form, tokens) else {
            return Err(spec(format!(
                "`{form}!` reached lowering in a shape the format checker never accepts (SPEC §3.4)"
            ))
            .with_subcode("FMT_SPEC"));
        };
        let segments = builtin_fmt::segments(&literal).map_err(|why| {
            spec(format!(
                "malformed format string in `{form}!`: {why} (SPEC §3.4)"
            ))
            .with_subcode("FMT_SPEC")
        })?;
        let holes = segments
            .iter()
            .filter(|segment| !matches!(segment, Segment::Text(_)))
            .count();
        if holes != raw_args.len() {
            return Err(spec(format!(
                "`{form}!` format string has {holes} placeholder(s) but {} argument(s) were given (SPEC §3.4)",
                raw_args.len()
            ))
            .with_subcode("FMT_ARITY"));
        }
        // Left-to-right, exactly once: every argument is lowered before the
        // accumulator exists, so a `?` inside an argument cannot leak the
        // string being assembled.
        let mut arguments = Vec::with_capacity(raw_args.len());
        let mut label = Label::Public;
        for tokens in &raw_args {
            let argument = lattice_parser::parser::parse_expr_tokens(tokens, false, false)
                .map_err(|_| {
                    spec(format!(
                        "an argument of `{form}!` could not be read as an expression (SPEC §3.4)"
                    ))
                    .with_subcode("FMT_SPEC")
                })?;
            let typed = self.lower_expr(&argument)?;
            label = label.join(typed.label);
            arguments.push(typed);
        }
        let string_ty = Type::new(TypeKind::Own(Box::new(path_type("String", span))), span);
        let acc = self.fmt_new_string(span);
        let mut holes = arguments.into_iter();
        for segment in segments {
            match segment {
                Segment::Text(text) => self.fmt_push_text(acc, &text, span),
                Segment::Display | Segment::Debug => {
                    let debug = matches!(segment, Segment::Debug);
                    let argument = holes.next().expect("arity was checked above");
                    self.fmt_push_value(acc, argument, debug, span)?;
                }
            }
        }
        if form == "format" {
            return Ok(Typed {
                op: Operand::Value(acc),
                ty: string_ty,
                label,
            });
        }
        let newline_form = matches!(form, "println" | "eprintln");
        if newline_form {
            self.fmt_push_text(acc, "\n", span);
        }
        // §4.4 says a `Secret`-labelled value may not reach a log. That rule is
        // not enforced here, because this pass has no label to enforce it on:
        // nothing propagates a flow label yet, so every operand is `Public` and a
        // check on `label` would be a branch that can never be taken. The write
        // is where such a rule belongs when labels exist (DEVIATIONS D-35).
        let _ = &label;
        let fd = if matches!(form, "eprint" | "eprintln") {
            2
        } else {
            1
        };
        // The write goes through the function's reachable `stdio`
        // capability when there is one (a `&Cap[stdio]` parameter — the
        // closed sys token or its elaborated provider — or a provider
        // value held locally): the elaborated receiver's `Stdio::write_to`
        // is the one door both instantiations share, so a program under
        // `provides(stdio = …)` prints into its provider, not past it to
        // the process stream (measured leak, DEVIATIONS D-119). Without a
        // reachable provider value the builtin write stands.
        if let Some((cap, head, cap_ty)) = self.fmt_stdio_cap() {
            let fd = self.const_operand(fd, path_type("i32", span));
            let bytes_ty = Type::new(
                TypeKind::Borrow {
                    lifetime: None,
                    mutable: false,
                    inner: Box::new(Type::new(
                        TypeKind::Slice(Box::new(path_type("u8", span))),
                        span,
                    )),
                },
                span,
            );
            let bytes = self.emit(
                Op::Call {
                    target: CallTarget::Builtin("__lat_str_as_str".into()),
                    nargs: 1,
                },
                vec![acc],
                vec![],
            );
            self.annotate_call(bytes, vec![], vec![bytes_ty.clone()], BTreeMap::new());
            let value = self.emit(
                Op::Call {
                    target: CallTarget::Builtin(head),
                    nargs: 3,
                },
                vec![cap, fd, bytes],
                vec![],
            );
            self.annotate_call(
                value,
                vec![cap_ty, path_type("i32", span), bytes_ty],
                vec![path_type("i64", span)],
                BTreeMap::new(),
            );
        } else {
            let fd = self.const_operand(fd, path_type("i64", span));
            self.fmt_void_call("__lat_io_write", vec![acc, fd], span);
        }
        self.fmt_void_call("__lat_str_free", vec![acc], span);
        Ok(Typed::unit(span))
    }

    /// The reachable `stdio` capability for a `print!` write, if the
    /// current scope holds one: a binding whose elaborated type carries a
    /// `Stdio` trait `write_to` impl (the sealed sys token once its
    /// handler is spliced, an elaborated `&mut Cap[stdio]` parameter, or a
    /// provider value such as a local `Capture`). Innermost scope wins.
    /// Returns the materialised receiver value, the impl's qualified
    /// symbol (the call target, exactly as ordinary trait dispatch
    /// emits it) and the elaborated receiver type for annotation.
    fn fmt_stdio_cap(&mut self) -> Option<(ValueId, String, Type)> {
        for scope in self.env.iter().rev() {
            for bind in scope.values() {
                let elaborated = self.table.elaborate(&bind.ty);
                let head = head_name(&elaborated);
                if head == "?" {
                    continue;
                }
                if let Some(sig) = self.table.impl_methods.get(&format!("{head}::write_to")) {
                    if sig.symbol.contains("@Stdio") {
                        let value = self.materialise(&Typed {
                            op: bind.op.clone(),
                            ty: bind.ty.clone(),
                            label: bind.label,
                        });
                        return Some((value, sig.symbol.clone(), elaborated));
                    }
                }
            }
        }
        None
    }

    fn fmt_new_string(&mut self, span: Span) -> ValueId {
        let value = self.emit(
            Op::Call {
                target: CallTarget::Builtin("__lat_str_new".to_string()),
                nargs: 0,
            },
            vec![],
            vec![],
        );
        let string_ty = Type::new(TypeKind::Own(Box::new(path_type("String", span))), span);
        self.annotate_call(value, vec![], vec![string_ty], BTreeMap::new());
        value
    }

    fn fmt_void_call(&mut self, target: &str, operands: Vec<ValueId>, span: Span) {
        let nargs = operands.len() as u32;
        let value = self.emit(
            Op::Call {
                target: CallTarget::Builtin(target.to_string()),
                nargs,
            },
            operands,
            vec![],
        );
        self.annotate_call(value, vec![], vec![Type::unit(span)], BTreeMap::new());
    }

    /// Append one literal run. The literal is a `&str` constant, so this is the
    /// same `push_str` an author would write by hand.
    fn fmt_push_text(&mut self, acc: ValueId, text: &str, span: Span) {
        let literal = self.materialise(&Typed {
            op: Operand::Lit(LitVal::Str(text.to_string())),
            ty: borrowed_type(path_type("str", span), span),
            label: Label::Public,
        });
        self.fmt_void_call("__lat_str_push", vec![acc, literal], span);
    }

    /// The bytes of an owned `String` as a `&str` view (§12.2 `as_str`): an
    /// address and a length in one value, so a reader never has to know how the
    /// producer stores its length (D-01.5).
    fn string_view(&mut self, object: ValueId, span: Span) -> ValueId {
        let value = self.emit(
            Op::Call {
                target: CallTarget::Builtin("__lat_str_as_str".into()),
                nargs: 1,
            },
            vec![object],
            vec![],
        );
        self.annotate_call(
            value,
            vec![],
            vec![borrowed_type(path_type("str", span), span)],
            BTreeMap::new(),
        );
        value
    }

    /// Append one `{}`/`{:?}` hole, rendered by its static type.
    fn fmt_push_value(
        &mut self,
        acc: ValueId,
        argument: Typed,
        debug: bool,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let head = head_name(&argument.ty);
        // The debug-mode flag: the holes whose Display and Debug texts differ
        // (a `char` is `'c'` with quotes, a `&str` is `"…"` with escapes) read
        // it; an integer prints the same digits either way and ignores it.
        let mode = |this: &mut Self, flag: bool| -> ValueId {
            this.const_operand(i128::from(flag), path_type("u64", span))
        };
        match head.as_str() {
            "str" | "String" => {
                let value = self.materialise(&argument);
                // A `String` is an object, a `&str` is a view: printing shows the
                // bytes, so the object is `as_str()`-ed first (D-01.5).
                let value = if head == "String" {
                    self.string_view(value, span)
                } else {
                    value
                };
                let target = if debug {
                    "__lat_str_push_debug"
                } else {
                    "__lat_str_push"
                };
                self.fmt_void_call(target, vec![acc, value], span);
            }
            // §12.2: `StringBuf`/`ByteBuf` are `Display`ed as their contents. The
            // bytes are read with the stored length, so nothing about the
            // allocation's size can leak into the text.
            "StringBuf" | "ByteBuf" => {
                if debug {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!(
                            "`{{:?}}` on a `{head}` is not implemented: quoting and escaping \
                             the contents is text behaviour this slice does not have \
                             (DEVIATIONS D-01.4) — use `{{}}`, which renders the contents"
                        ),
                    )
                    .with_subcode("FMT_SPEC"));
                }
                let value = self.materialise(&argument);
                let header = self.const_operand(0, path_type("u64", span));
                let length = self.emit_typed(
                    Op::Read { ty: "u64".into() },
                    vec![value, header],
                    Vec::new(),
                    path_type("u64", span),
                );
                let shift = self.const_operand(8, path_type("u64", span));
                self.fmt_void_call("__lat_str_push_buf", vec![acc, value, shift, length], span);
            }
            "bool" => {
                // A `bool` is `i1` in the LIR and the runtime formatter takes it
                // that way: erasure has no `Bool` → `Int` cast, and widening it
                // here would be the only cast in this expansion that changes a
                // value's LIR type without a source construct asking for it.
                let value = self.materialise(&argument);
                let flag = mode(self, debug);
                self.fmt_void_call("__lat_str_push_bool", vec![acc, value, flag], span);
            }
            "char" => {
                let value = self.materialise(&argument);
                let flag = mode(self, debug);
                self.fmt_void_call("__lat_str_push_char", vec![acc, value, flag], span);
            }
            "u8" | "u16" | "u32" | "u64" => {
                let wide = self.fmt_widen(&argument, "u64", span);
                let flag = mode(self, debug);
                self.fmt_void_call("__lat_str_push_u64", vec![acc, wide, flag], span);
            }
            "i8" | "i16" | "i32" | "i64" => {
                let wide = self.fmt_widen(&argument, "i64", span);
                let flag = mode(self, debug);
                self.fmt_void_call("__lat_str_push_i64", vec![acc, wide, flag], span);
            }
            "f32" | "f64" => {
                // §12.2 fixes the text, not only the digits: the shortest decimal
                // that round-trips, exponent form iff `|x| >= 1e16` or
                // `0 < |x| < 1e-4`, and in `Debug` a `.` or an exponent always
                // present. The runtime finds the digits by the same precision
                // ladder in both executors, so a difference here would be a
                // backend bug rather than a rounding style.
                let value = self.materialise(&argument);
                let flag = mode(self, debug);
                let target = if head == "f32" {
                    "__lat_str_push_f32"
                } else {
                    "__lat_str_push_f64"
                };
                self.fmt_void_call(target, vec![acc, value, flag], span);
            }
            "f16" | "bf16" => {
                // §12.2 names `f32`/`f64` as the float types with a `Display`
                // impl; the narrower widths have no defined rendering, and
                // inventing one here would be a rule the specification does not
                // have (DEVIATIONS D-35).
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    format!(
                        "formatting a `{head}` is not implemented: §12.2 defines float rendering \
                         for `f32`/`f64`, and there is no rule for the narrower widths \
                         (DEVIATIONS D-35)"
                    ),
                )
                .with_subcode("FMT_FLOAT"));
            }
            other => {
                if !debug {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!(
                            "`{{}}` on a `{other}` value needs `core::fmt::Display` (SPEC §12.2); \
                             this implementation has it for scalars and strings, not for named types — \
                             use `{{:?}}` with `#[derive(Debug)]` (DEVIATIONS D-35)"
                        ),
                    )
                    .with_subcode("FMT_DISPLAY"));
                }
                let derived = crate::types::head_name(argument.ty.strip_mode());
                if !self
                    .table
                    .has_derived_impl("Debug", &argument.ty, &self.module)
                {
                    // A named type can gain the trait; a tuple, an array or a
                    // slice cannot, and telling the author to derive `Debug` for
                    // one of those would be advice that does not exist.
                    let named = self.table.struct_for(&argument.ty, &self.module).is_some()
                        || self.table.enum_for(&argument.ty, &self.module).is_some();
                    return Err(if named {
                        Diagnostic::new(
                            ErrorCode::Derive,
                            span,
                            format!(
                                "`{{:?}}` needs `Debug` for `{derived}`; add `#[derive(Debug)]` (SPEC §12.2)"
                            ),
                        )
                        .with_subcode("DERIVE_MISSING")
                    } else {
                        Diagnostic::new(
                            ErrorCode::Type,
                            span,
                            format!(
                                "`{{:?}}` of a `{other}` is not implemented: the expansion renders \
                                 scalars, strings and `#[derive(Debug)]` types (DEVIATIONS D-35)"
                            ),
                        )
                        .with_subcode("FMT_UNSUPPORTED")
                    });
                }
                if let Some(diagnostic) = crate::derive::instantiated_diagnostic(
                    &argument.ty,
                    &self.generic_names,
                    self.table,
                    "to-string",
                    span,
                ) {
                    return Err(diagnostic);
                }
                let rendered = self.fmt_derived_to_string(&argument, span)?;
                self.fmt_void_call("__lat_str_push", vec![acc, rendered], span);
                self.fmt_void_call("__lat_str_free", vec![rendered], span);
            }
        }
        Ok(())
    }

    /// `__lat_derive_render:<schema>(value)`: the text of the derived `Debug`
    /// traversal (§12.2). The schema is per type and is built here, at the
    /// hole, where the static type is known; the text is appended to the line
    /// being assembled rather than wrapped in a `Result` the hole would have to
    /// unwrap again.
    fn fmt_derived_to_string(
        &mut self,
        argument: &Typed,
        span: Span,
    ) -> Result<ValueId, Diagnostic> {
        let mut builder = crate::derive_schema::SchemaBuilder::new(&self.table.derive_declarations);
        builder.with_generics(&self.generic_names);
        let schema = builder.for_type(&argument.ty).ok_or_else(|| {
            Diagnostic::new(
                ErrorCode::Derive,
                span,
                "could not construct a typed traversal schema for a `{:?}` argument",
            )
            .with_subcode("DERIVE_UNKNOWN")
        })?;
        let schema_hex = lattice_ast::derive::hex_encode(&schema.encode());
        let value = self.materialise(argument);
        let rendered = self.emit(
            Op::Call {
                target: CallTarget::Builtin(format!("__lat_derive_render:{schema_hex}")),
                nargs: 1,
            },
            vec![value],
            vec![],
        );
        self.annotate_call(
            rendered,
            vec![argument.ty.clone()],
            vec![borrowed_type(path_type("str", span), span)],
            BTreeMap::new(),
        );
        Ok(rendered)
    }

    /// Widen a scalar to the width a runtime formatter takes, without changing
    /// the value: `zext` for an unsigned source, `sext` for a signed one. A
    /// narrowing cast would be the only alternative and it would be a silent
    /// truncation of the number being printed.
    fn fmt_widen(&mut self, argument: &Typed, to: &str, span: Span) -> ValueId {
        let from = type_key(&argument.ty);
        if from == to {
            return self.materialise(argument);
        }
        let operand = self.materialise(argument);
        let value = self.emit(
            Op::Cast {
                kind: lattice_ast::core::CastKind::IntToInt,
                from,
                to: to.to_string(),
            },
            vec![operand],
            vec![],
        );
        self.set_result_ty(value, path_type(to, span));
        value
    }

    /// The `String` methods of §12.2, executed by the owned-string runtime.
    ///
    /// The object is at a stable address, so `push_str(&mut self, …)`,
    /// `clear(&mut self)` and `free` mutate (or release) the receiver in place:
    /// the caller's binding keeps referring to the same string and there is no
    /// rebinding, no `own`-leak, and no difference between a local and a
    /// `&mut String` parameter.
    fn lower_string_method(
        &mut self,
        name: &str,
        receiver: &Type,
        ops: &[u32],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        if head_name(receiver) != "String" {
            return Ok(None);
        }
        let str_ref = || borrowed_type(path_type("str", span), span);
        let bytes_ref = || {
            borrowed_type(
                Type::new(TypeKind::Slice(Box::new(path_type("u8", span))), span),
                span,
            )
        };
        let mut builtin = |target: &str, operands: Vec<u32>, ty: Type| {
            let value = self.emit(
                Op::Call {
                    target: CallTarget::Builtin(target.to_string()),
                    nargs: operands.len() as u32,
                },
                operands,
                vec![],
            );
            self.annotate_call(value, vec![], vec![ty.clone()], BTreeMap::new());
            Typed {
                op: Operand::Value(value),
                ty,
                label: Label::Public,
            }
        };
        let typed = match name {
            "len" | "is_empty" => {
                let length = {
                    let value = self.emit(
                        Op::Call {
                            target: CallTarget::Builtin("__lat_str_len".to_string()),
                            nargs: 1,
                        },
                        vec![ops[0]],
                        vec![],
                    );
                    self.annotate_call(
                        value,
                        vec![],
                        vec![path_type("u64", span)],
                        BTreeMap::new(),
                    );
                    value
                };
                if name == "len" {
                    Typed {
                        op: Operand::Value(length),
                        ty: path_type("u64", span),
                        label: Label::Public,
                    }
                } else {
                    let zero = self.const_operand(0, path_type("u64", span));
                    let v = self.emit(
                        Op::Cmp(lattice_ast::core::CmpPred::Eq),
                        vec![length, zero],
                        vec![],
                    );
                    Typed {
                        op: Operand::Value(v),
                        ty: path_type("bool", span),
                        label: Label::Public,
                    }
                }
            }
            "as_str" => builtin("__lat_str_as_str", vec![ops[0]], str_ref()),
            // The byte view of the same buffer `as_str` borrows: one runtime
            // answer, two types — the kind of the view is the caller's choice
            // (`&str` is text, `&[u8]` is bytes), and erasure carries both as
            // the same pointer+length pair.
            "as_bytes" => builtin("__lat_str_as_str", vec![ops[0]], bytes_ref()),
            // `clone(&self) -> Self`: a deep copy at a fresh object, the field
            // answer a derived `Clone` needs for an owned `String` field.
            "clone" => builtin(
                "__lat_str_clone",
                vec![ops[0]],
                Type::new(TypeKind::Own(Box::new(path_type("String", span))), span),
            ),
            "push_str" => {
                if ops.len() != 2 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`String::push_str` expects one `&str` argument",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                builtin("__lat_str_push", vec![ops[0], ops[1]], Type::unit(span))
            }
            // `push(char)`: append one scalar's UTF-8 bytes through the same
            // runtime arm the formatter uses without the Debug quoting flag.
            // This is the byte→text assembly door `String::from_utf8`'s walk
            // stages through `validate`+`push_str` instead (D-124).
            "push" => {
                if ops.len() != 2 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`String::push` expects one `char` argument",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let plain = self.const_operand(0, path_type("u64", span));
                let value = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin("__lat_str_push_char".to_string()),
                        nargs: 3,
                    },
                    vec![ops[0], ops[1], plain],
                    vec![],
                );
                self.annotate_call(value, vec![], vec![Type::unit(span)], BTreeMap::new());
                Typed {
                    op: Operand::Value(value),
                    ty: Type::unit(span),
                    label: Label::Public,
                }
            }
            "clear" => builtin("__lat_str_clear", vec![ops[0]], Type::unit(span)),
            "free" | "close" | "drop" => builtin("__lat_str_free", vec![ops[0]], Type::unit(span)),
            _ => return Ok(None),
        };
        Ok(Some(typed))
    }

    /// Lower `String::new()` and `String::from_str(&str)` to the owned-string
    /// runtime (§12.2).
    ///
    /// `String` is a growable heap object, not a fixed-capacity buffer: there is
    /// no build-time layout to synthesize, and giving it a `StringBuf`-style
    /// `Alloc` would make every append a reallocation of a fixed block. The
    /// object lives at a stable address ({ len, cap, data }), so `push_str`
    /// mutates it without rebinding the owner.
    fn lower_string_ctor(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let ExprKind::Path { path, .. } = &callee.kind else {
            return Ok(None);
        };
        if path.segments.len() != 2 || path.segments[0].name != "String" {
            return Ok(None);
        }
        let (target, arity) = match path.segments[1].name.as_str() {
            "new" => ("__lat_str_new", 0usize),
            "from_str" => ("__lat_str_from_str", 1usize),
            _ => return Ok(None),
        };
        if args.len() != arity {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!(
                    "`String::{}` expects {arity} argument(s), got {}",
                    path.segments[1].name,
                    args.len()
                ),
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let mut operands = Vec::new();
        let mut label = Label::Public;
        for argument in args {
            let formal = borrowed_type(path_type("str", span), span);
            let lowered = self.lower_expr_expected(argument, Some(&formal))?;
            self.check_typed(&formal, &lowered, argument)?;
            label = label.join(lowered.label);
            operands.push(self.materialise(&lowered));
        }
        // §12.2: `String::new() -> own Self` and `String::from_str(&str) -> own
        // Self`. The result is linear, so a dropped string is a leak rather than
        // an unobserved allocation.
        let ty = Type::new(TypeKind::Own(Box::new(path_type("String", span))), span);
        let value = self.emit(
            Op::Call {
                target: CallTarget::Builtin(target.to_string()),
                nargs: operands.len() as u32,
            },
            operands,
            vec![],
        );
        self.annotate_call(value, vec![], vec![ty.clone()], BTreeMap::new());
        Ok(Some(Typed {
            op: Operand::Value(value),
            ty,
            label,
        }))
    }

    /// Lower `str::from_utf8(&[u8]) -> Result[&str, u64]` (§12.2 text).
    ///
    /// The crossing the facade family waited on: bytes become a `&str`
    /// view only through validation, so the runtime
    /// (`__lat_str_from_utf8`) answers a sentinel the same way
    /// `StringBuf::from_str` does — `-1` (the all-ones `u64`) for valid
    /// input, else the index where the first invalid sequence starts —
    /// and this lowering wraps the answer into the `Result` with the
    /// input slice itself as the `Ok` payload: the view keeps the
    /// caller's borrow, typed as text. Unvalidated bytes can never be
    /// spelled `&str` (the `as &str` cast refuses at this lowering).
    fn lower_str_from_utf8(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let ExprKind::Path { path, .. } = &callee.kind else {
            return Ok(None);
        };
        if path.segments.len() != 2
            || path.segments[0].name != "str"
            || path.segments[1].name != "from_utf8"
        {
            return Ok(None);
        }
        if args.len() != 1 {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                "`str::from_utf8` expects exactly one `&[u8]`",
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let formal = borrowed_type(
            Type::new(TypeKind::Slice(Box::new(path_type("u8", span))), span),
            span,
        );
        let lowered = self.lower_expr_expected(&args[0], Some(&formal))?;
        self.check_typed(&formal, &lowered, &args[0])?;
        let label = lowered.label;
        let source = self.materialise(&lowered);
        let verdict = self.emit(
            Op::Call {
                target: CallTarget::Builtin("__lat_str_from_utf8".to_string()),
                nargs: 1,
            },
            vec![source],
            vec![],
        );
        self.annotate_call(
            verdict,
            vec![],
            vec![path_type("u64", span)],
            BTreeMap::new(),
        );
        let valid = self.const_operand(-1, path_type("u64", span));
        let cond = self.emit(
            Op::Cmp(lattice_ast::core::CmpPred::Eq),
            vec![verdict, valid],
            vec![],
        );
        let result_ty = named_type(
            "Result",
            vec![
                TypeArg::Type(borrowed_type(path_type("str", span), span)),
                TypeArg::Type(path_type("u64", span)),
            ],
            span,
        );
        let mut typed = self.lower_result_branch(
            cond,
            &result_ty,
            span,
            Vec::new(),
            Vec::new(),
            &mut move |_this| Ok(vec![source]),
            &mut move |_this| Ok(vec![verdict]),
        )?;
        typed.label = label;
        Ok(Some(typed))
    }

    /// Lower `char::from_u32(u32) -> Option[char]` (§12.2 text).
    ///
    /// The scalar constructor the text surface waited on: a code point
    /// becomes a `char` only through validation, so the runtime
    /// (`__lat_char_from_u32`) answers the scalar itself or the `-1`
    /// sentinel — the same shape `str::from_utf8` uses — and this lowering
    /// wraps the answer into the `Option` with the verdict itself as the
    /// `Some` payload (it is already the validated scalar on that edge).
    /// There is no other door from a `u32` to a `char`: a cast does not
    /// validate, and literals are lexed scalars by construction.
    fn lower_char_from_u32(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let ExprKind::Path { path, .. } = &callee.kind else {
            return Ok(None);
        };
        if path.segments.len() != 2
            || path.segments[0].name != "char"
            || path.segments[1].name != "from_u32"
        {
            return Ok(None);
        }
        if args.len() != 1 {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                "`char::from_u32` expects exactly one `u32`",
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let formal = path_type("u32", span);
        let lowered = self.lower_expr_expected(&args[0], Some(&formal))?;
        self.check_typed(&formal, &lowered, &args[0])?;
        let label = lowered.label;
        let source = self.materialise(&lowered);
        let char_ty = path_type("char", span);
        let verdict = self.emit(
            Op::Call {
                target: CallTarget::Builtin("__lat_char_from_u32".to_string()),
                nargs: 1,
            },
            vec![source],
            vec![],
        );
        self.annotate_call(verdict, vec![], vec![char_ty.clone()], BTreeMap::new());
        let invalid = self.const_operand(-1, char_ty.clone());
        let valid = self.emit(
            Op::Cmp(lattice_ast::core::CmpPred::Ne),
            vec![verdict, invalid],
            vec![],
        );
        let mut typed =
            self.lower_option_branch(valid, &char_ty, span, &mut move |_this| Ok(verdict))?;
        typed.label = label;
        Ok(Some(typed))
    }

    /// Lower `Arr::from_static("…")` to an owned fixed array. The constructor
    /// was previously recognized only for its result type, leaving a call to a
    /// nonexistent `Arr::from_static` symbol in Core. Byte stores give both
    /// backends the same concrete array representation and let the normal
    /// non-escaping promotion pass handle local temporaries.
    /// Lower `[a, b, c]` to a fixed array. The length is the element count and
    /// the element type is the type of the elements — an array literal that
    /// disagrees with an expected `Arr[T, n]` is a type error rather than a
    /// silently converted value. The elements are stored one by one into a
    /// block, which gives both backends the same representation and lets the
    /// promotion pass keep a non-escaping array on the frame.
    fn lower_array_literal(&mut self, elems: &[Expr], span: Span) -> Result<Typed, Diagnostic> {
        let expected = self.expected.as_ref().and_then(|ty| {
            (head_name(ty) == "Arr")
                .then(|| Self::fixed_array(ty))
                .flatten()
        });
        if elems.len() > 1 {
            if let Some((_, want)) = &expected {
                if *want as usize != elems.len() {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!(
                            "array literal has {} element(s), but the expected array has {} \
                             (§3.2: the length is part of the type)",
                            elems.len(),
                            want
                        ),
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
            }
        }
        let elem_expected = expected.as_ref().map(|(elem, _)| elem.clone());
        let mut lowered = Vec::with_capacity(elems.len());
        for elem in elems {
            let value = match &elem_expected {
                Some(want) => self.lower_expr_expected(elem, Some(want))?,
                None => self.lower_expr(elem)?,
            };
            if let Some(want) = &elem_expected {
                self.check_typed(want, &value, elem)?;
            }
            lowered.push(value);
        }
        let Some(first) = lowered.first() else {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                "an array literal needs at least one element: the element type and the length \
                 both come from the elements, so `[]` has no type (§3.2)",
            )
            .with_subcode("TYPE_MISMATCH"));
        };
        let elem_ty = first.ty.clone();
        for (elem, value) in elems.iter().zip(lowered.iter()).skip(1) {
            self.check_typed(&elem_ty, value, elem)?;
        }
        let len = u32::try_from(lowered.len()).map_err(|_| {
            Diagnostic::new(ErrorCode::Type, span, "array literal is too large")
                .with_subcode("TENSOR_SHAPE")
        })?;
        let out_ty = Self::array_type(&elem_ty, len, span);
        let output = self.emit_typed(
            Op::Alloc {
                ty: type_key(&elem_ty),
                count: len,
            },
            Vec::new(),
            Vec::new(),
            out_ty.clone(),
        );
        for (index, value) in lowered.into_iter().enumerate() {
            let index_value = self.const_operand(index as i128, path_type("u64", span));
            let elem_value = self.materialise(&value);
            self.emit_void(
                Op::Write {
                    ty: type_key(&elem_ty),
                },
                vec![output, index_value, elem_value],
                Vec::new(),
            );
        }
        Ok(Typed {
            op: Operand::Value(output),
            ty: out_ty,
            label: Label::Public,
        })
    }

    fn lower_arr_from_static(&mut self, args: &[Expr], span: Span) -> Result<Typed, Diagnostic> {
        if args.len() != 1 {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                "`Arr::from_static` expects one string or byte-string literal",
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let bytes = match &args[0].kind {
            ExprKind::Lit(Lit::Str(text)) => text.as_bytes().to_vec(),
            ExprKind::Lit(Lit::ByteStr(bytes)) => bytes.clone(),
            _ => {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    args[0].span,
                    "`Arr::from_static` requires a string or byte-string literal",
                )
                .with_subcode("TYPE_MISMATCH"))
            }
        };
        let len = u32::try_from(bytes.len()).map_err(|_| {
            Diagnostic::new(ErrorCode::Type, span, "static array is too large")
                .with_subcode("TENSOR_SHAPE")
        })?;
        let expected = self.expected.as_ref().and_then(|ty| {
            (head_name(ty) == "Arr")
                .then(|| Self::fixed_array(ty))
                .flatten()
        });
        let (elem_ty, len) = if let Some((expected_elem, expected_len)) = expected {
            if head_name(&expected_elem) != "u8" || expected_len != len {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    format!(
                        "static literal has {} byte(s), but the expected array has type {}",
                        bytes.len(),
                        expected_elem.describe()
                    ),
                )
                .with_subcode("TYPE_MISMATCH"));
            }
            (expected_elem, expected_len)
        } else {
            (path_type("u8", span), len)
        };
        let out_ty = Self::array_type(&elem_ty, len, span);
        let output = self.emit_typed(
            Op::Alloc {
                ty: type_key(&elem_ty),
                count: len,
            },
            Vec::new(),
            Vec::new(),
            out_ty.clone(),
        );
        for (index, byte) in bytes.into_iter().enumerate() {
            let index_value = self.const_operand(index as i128, path_type("u64", span));
            let byte_value =
                self.materialise(&Typed::lit(LitVal::Int(byte as i128), elem_ty.clone()));
            self.emit_void(
                Op::Write {
                    ty: type_key(&elem_ty),
                },
                vec![output, index_value, byte_value],
                Vec::new(),
            );
        }
        Ok(Typed {
            op: Operand::Value(output),
            ty: out_ty,
            label: Label::Public,
        })
    }

    fn lower_fixed_par(
        &mut self,
        array: &Expr,
        function: &Expr,
        init: Option<&Expr>,
        reduce: bool,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let array_value = self.lower_expr(array)?;
        let Some((elem_ty, len)) = Self::fixed_array(&array_value.ty) else {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                array.span,
                "parallel iterator lowering currently requires a fixed-size `Arr[T, N]`",
            )
            .with_subcode("TENSOR_SHAPE"));
        };
        let Some((symbol, sig)) = self.path_function(function) else {
            return Err(Diagnostic::new(
                ErrorCode::Name,
                function.span,
                "parallel iterator lowering requires a named function",
            )
            .with_subcode("UNKNOWN_NAME"));
        };
        let base = self.materialise(&array_value);
        let expected_params = if reduce { 2 } else { 1 };
        if sig.params.len() != expected_params {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                function.span,
                format!("parallel iterator function expects {expected_params} argument(s)"),
            )
            .with_subcode("TYPE_MISMATCH"));
        }

        if !reduce {
            // The return type is the signature result, not its first parameter.
            let (out_elem, _) = self.instantiate(&sig, &[], std::slice::from_ref(&elem_ty), None);
            let out_ty = Self::array_type(&out_elem, len, span);
            let output = self.emit_typed(
                Op::Alloc {
                    ty: type_key(&out_elem),
                    count: len,
                },
                Vec::new(),
                Vec::new(),
                out_ty.clone(),
            );
            for index in 0..len {
                let i = self.const_operand(index as i128, path_type("u64", span));
                let element = self.emit_typed(
                    Op::Read {
                        ty: type_key(&elem_ty),
                    },
                    vec![base, i],
                    Vec::new(),
                    elem_ty.clone(),
                );
                let (mapped, _) = self.emit_function_call(
                    &symbol,
                    &sig,
                    vec![element],
                    vec![elem_ty.clone()],
                    span,
                );
                let i = self.const_operand(index as i128, path_type("u64", span));
                self.emit_void(
                    Op::Write {
                        ty: type_key(&out_elem),
                    },
                    vec![output, i, mapped],
                    Vec::new(),
                );
            }
            return Ok(Typed {
                op: Operand::Value(output),
                ty: out_ty,
                label: array_value.label,
            });
        }

        let init_expr = init.ok_or_else(|| {
            Diagnostic::new(ErrorCode::Type, span, "par_reduce requires an initializer")
                .with_subcode("TYPE_MISMATCH")
        })?;
        let init_value = self.lower_expr(init_expr)?;
        let init_ty = init_value.ty.clone();
        let init = self.materialise(&init_value);
        let mut values = vec![init];
        let mut types = vec![init_ty.clone()];
        for index in 0..len {
            let i = self.const_operand(index as i128, path_type("u64", span));
            let element = self.emit_typed(
                Op::Read {
                    ty: type_key(&elem_ty),
                },
                vec![base, i],
                Vec::new(),
                elem_ty.clone(),
            );
            values.push(element);
            types.push(elem_ty.clone());
        }
        if values.len() == 1 {
            return Ok(Typed {
                op: Operand::Value(init),
                ty: init_ty,
                label: array_value.label.join(init_value.label),
            });
        }

        let mut last_site = None;
        for step in lattice_core::reduction_plan(values.len(), lattice_ast::core::ReduceOrder::Tree)
            .expect("nonempty reduction has a plan")
        {
            let lhs_ty = types[step.lhs].clone();
            let rhs_ty = types[step.rhs].clone();
            let region = self.regions[self.cur].id;
            let instruction = self.regions[self.cur].instrs.len();
            let (value, ret) = self.emit_function_call(
                &symbol,
                &sig,
                vec![values[step.lhs], values[step.rhs]],
                vec![lhs_ty, rhs_ty],
                span,
            );
            if type_key(&ret) != type_key(&types[step.lhs]) {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    function.span,
                    "par_reduce function must return its accumulator type",
                )
                .with_subcode("TYPE_MISMATCH"));
            }
            values.push(value);
            types.push(ret);
            last_site = Some(CertSite {
                region,
                instr: instruction,
            });
        }
        let result = *values.last().expect("reduction result");
        let result_ty = types.last().expect("reduction result type").clone();
        let short = symbol.rsplit("::").next().unwrap_or(&symbol).to_string();
        let declared = self.reduction_law(&symbol);
        let law = declared
            .as_ref()
            .map(|(_, _, law)| law.clone())
            .unwrap_or_else(|| MonoidProp::associative(short.clone()));
        let proof = declared.as_ref().map(|(owner, clause, law)| {
            ProofCert::AxiomApp(AxiomApp {
                lemma: owner.clone(),
                args: Vec::new(),
                clause: *clause,
                monoid: Some(law.clone()),
            })
        });
        self.obligations += 1;
        let id = self.obligations;
        let monoid_goal =
            Goal::new(format!("associative reduction for `{short}`")).with_monoid(law);
        let facts = monoid_goal.hypotheses.len();
        let scope = self.obligation_scope();
        self.reqs.push(ObligationRequest {
            function: self.fn_name.clone(),
            id,
            tag: format!("contract#{id}"),
            kind: ObligationKind::Contract,
            goal: monoid_goal,
            tactic: "auto".to_string(),
            span,
            site: last_site,
            proof,
            facts,
            scope,
        });
        Ok(Typed {
            op: Operand::Value(result),
            ty: result_ty,
            label: array_value.label.join(init_value.label),
        })
    }

    /// Lower the private calls emitted by §12.2 traversal derives. The call
    /// keeps ordinary typed Core/LIR call metadata: only the schema literal is
    /// compile-time metadata, and every runtime operand is lowered and typed
    /// exactly like any other call operand.
    fn lower_derived_call(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let ExprKind::Path { path, .. } = &callee.kind else {
            return Ok(None);
        };
        let Some(name) = path.segments.last().map(|id| id.name.as_str()) else {
            return Ok(None);
        };
        let operation = match name {
            "__lat_derive_debug" => "debug",
            "__lat_derive_hash" => "hash",
            "__lat_derive_serialize" => "serialize",
            "__lat_derive_deserialize" => "deserialize",
            "__lat_derive_to-string" | "__lat_derive_to_string" => "to-string",
            "__lat_derive_to-json" | "__lat_derive_to_json" => "to-json",
            "__lat_derive_from-json" | "__lat_derive_from_json" => "from-json",
            "__lat_derive_to-bytes" | "__lat_derive_to_bytes" => "to-bytes",
            "__lat_derive_from-bytes" | "__lat_derive_from_bytes" => "from-bytes",
            "__lat_derive_hash-value" | "__lat_derive_hash_value" => "hash-value",
            _ => return Ok(None),
        };
        if args.is_empty() {
            return Err(Diagnostic::new(
                ErrorCode::Derive,
                span,
                "derived traversal call is missing its schema",
            )
            .with_subcode("DERIVE_UNKNOWN"));
        }
        let Some(ExprKind::Lit(Lit::Str(schema_hex))) = args.last().map(|arg| &arg.kind) else {
            return Err(Diagnostic::new(
                ErrorCode::Derive,
                span,
                "derived traversal call requires a schema literal",
            )
            .with_subcode("DERIVE_UNKNOWN"));
        };
        let mut schema_hex = schema_hex.clone();
        let runtime_args = &args[..args.len() - 1];
        let mut lowered = Vec::with_capacity(runtime_args.len());
        let mut operands = Vec::with_capacity(runtime_args.len());
        let mut label = Label::Public;
        for (index, arg) in runtime_args.iter().enumerate() {
            let expected = match &arg.kind {
                ExprKind::Path { path, .. } if path.segments.len() == 1 => self
                    .lookup(&path.segments[0].name)
                    .map(|binding| binding.ty.clone()),
                _ => None,
            };
            let value = if index == 0 && operation != "deserialize" {
                self.lower_borrowed_receiver(arg)?
            } else {
                self.lower_call_argument(arg, expected.as_ref())?
            };
            label = label.join(value.label);
            operands.push(self.materialise(&value));
            lowered.push(value.ty.clone());
        }
        let result_ty = if operation == "hash" {
            Type::unit(span)
        } else {
            self.expected
                .clone()
                .or_else(|| self.fn_body_ret.clone())
                .ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Derive,
                        span,
                        "derived traversal call has no declared result type",
                    )
                    .with_subcode("DERIVE_UNKNOWN")
                })?
        };
        let instantiated_ty = if matches!(operation, "deserialize" | "from-json" | "from-bytes") {
            derived_result_ok_type(&result_ty)
        } else {
            lowered.first().cloned()
        };
        if let Some(ty) = instantiated_ty {
            if let Some(diagnostic) = crate::derive::instantiated_diagnostic(
                &ty,
                &self.generic_names,
                self.table,
                operation,
                span,
            ) {
                return Err(diagnostic);
            }
        }
        if schema_hex.is_empty() {
            // Standard library wrappers carry an empty schema placeholder.
            // The input determines serialization, while deserialization gets
            // its type from the instantiated `Result` return.  An unresolved
            // generic remains in the template and is closed by the existing
            // monomorphisation pass; it is never replaced by `?` here.
            let schema_ty = if matches!(operation, "deserialize" | "from-json" | "from-bytes") {
                derived_result_ok_type(&result_ty)
            } else {
                lowered.first().cloned()
            }
            .ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Derive,
                    span,
                    "derived traversal call has no type from which to build its schema",
                )
                .with_subcode("DERIVE_UNKNOWN")
            })?;
            let mut builder =
                crate::derive_schema::SchemaBuilder::new(&self.table.derive_declarations);
            builder.with_generics(&self.generic_names);
            let schema = builder.for_type(&schema_ty).ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Derive,
                    span,
                    "could not construct a typed traversal schema",
                )
                .with_subcode("DERIVE_UNKNOWN")
            })?;
            schema_hex = lattice_ast::derive::hex_encode(&schema.encode());
        }
        if lattice_ast::debug::dump("DERIVE_SCHEMA") {
            eprintln!("derive schema {operation}: {schema_hex}");
        }
        let schema_bytes = lattice_ast::derive::hex_decode(&schema_hex).map_err(|message| {
            Diagnostic::new(ErrorCode::Derive, span, message).with_subcode("DERIVE_UNKNOWN")
        })?;
        lattice_ast::derive::DeriveSchema::decode(&schema_bytes).map_err(|message| {
            Diagnostic::new(ErrorCode::Derive, span, message).with_subcode("DERIVE_UNKNOWN")
        })?;
        let target = format!("__lat_derive_{operation}:{schema_hex}");
        let value = self.emit(
            Op::Call {
                target: CallTarget::Builtin(target),
                nargs: operands.len() as u32,
            },
            operands,
            vec![],
        );
        self.annotate_call(value, lowered, vec![result_ty.clone()], BTreeMap::new());
        Ok(Some(Typed {
            op: Operand::Value(value),
            ty: result_ty,
            label,
        }))
    }

    /// A call through a `FnPtr` value (D-93): a local closure, a struct field
    /// `(h.f)(x)`, a `FnPtr` parameter, or `f.call(x)`. The callee is operand
    /// 0 of an `Indirect` call and erasure keeps the visible signature on the
    /// instruction, which is all either executor may check a value it cannot
    /// see the captures of. The result type is the `FnPtr[ret]` argument.
    fn lower_indirect_call(
        &mut self,
        callee_t: Typed,
        callee_expr: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let mut ret_ty = match &callee_t.ty.strip_mode().kind {
            TypeKind::Path { args: targs, .. } => targs
                .last()
                .and_then(|a| match a {
                    TypeArg::Type(t) => Some(t.clone()),
                    _ => None,
                })
                .unwrap_or_else(|| path_type("?", span)),
            _ => path_type("?", span),
        };
        let callee_val = self.materialise(&callee_t);
        let mut label = callee_t.label;
        let mut ops = vec![callee_val];
        let mut actual: Vec<Type> = Vec::new();
        for a in args {
            let t = self.lower_call_argument(a, None)?;
            label = label.join(t.label);
            actual.push(t.ty.clone());
            ops.push(self.materialise(&t));
        }
        // An unannotated closure parameter was lowered with type `"?"` (the
        // probe cannot see this call). The actual argument types are the
        // first evidence there is, so they close those parameters in the
        // closure function and in its creation signature before either is
        // handed to erasure. A `FnPtr` parameter from another function has no
        // creation site here, and its typed parameters already stand.
        if let Some((target, capture_count, generics)) =
            self.closure_targets.get(&callee_val).cloned()
        {
            // A generic named function taken as a value (`let f = identity;`)
            // leaves `FnPtr[T]` open until this call: the actual arguments
            // are the first evidence for `T`, and the result type has to be
            // closed by them before the caller's own operations on it are
            // checked (D-93).
            let mut formals: Vec<Type> = Vec::new();
            for region in &self.regions {
                for ins in &region.instrs {
                    if ins.result == Some(callee_val) {
                        if let Some(sig) = &ins.signature {
                            formals = sig
                                .params
                                .iter()
                                .skip(capture_count)
                                .take(actual.len())
                                .cloned()
                                .collect();
                        }
                    }
                }
            }
            let mut infer_map: BTreeMap<String, TypeArg> = BTreeMap::new();
            for (formal, ty) in formals.iter().zip(actual.iter()) {
                infer_types(formal, ty, &generics, &mut infer_map);
            }
            ret_ty = substitute(&ret_ty, &infer_map);
            if !infer_map.is_empty() {
                // The value's own type closes with the same substitution, so
                // a second call through it does not reopen the generic.
                if let Some(ty) = self.value_ty.get(&callee_val).cloned() {
                    self.value_ty
                        .insert(callee_val, substitute(&ty, &infer_map));
                }
                for scope in self.env.iter_mut().rev() {
                    for bind in scope.values_mut() {
                        if matches!(bind.op, Operand::Value(v) if v == callee_val) {
                            bind.ty = substitute(&bind.ty, &infer_map);
                        }
                    }
                }
            }
            for f in self.closure_fns.iter_mut() {
                if f.name != target {
                    continue;
                }
                for (i, ty) in actual.iter().enumerate() {
                    if let Some(p) = f.params.get_mut(capture_count + i) {
                        if head_name(&p.ty) == "?" || mentions_param(&p.ty, &generics) {
                            p.ty = ty.clone();
                        }
                    }
                }
            }
            for region in self.regions.iter_mut() {
                for ins in region.instrs.iter_mut() {
                    if ins.result == Some(callee_val) {
                        if let Some(ty) = &mut ins.result_ty {
                            *ty = substitute(ty, &infer_map);
                        }
                        if let Some(sig) = &mut ins.signature {
                            sig.rets = sig.rets.iter().map(|t| substitute(t, &infer_map)).collect();
                            for (i, ty) in actual.iter().enumerate() {
                                if let Some(slot) = sig.params.get_mut(capture_count + i) {
                                    if head_name(slot) == "?" || mentions_param(slot, &generics) {
                                        *slot = ty.clone();
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        let v = self.emit(
            Op::Call {
                target: CallTarget::Indirect,
                nargs: args.len() as u32,
            },
            ops,
            vec![],
        );
        let mut params = vec![callee_t.ty.clone()];
        params.extend(actual.iter().cloned());
        self.annotate_call(v, params, vec![ret_ty.clone()], BTreeMap::new());
        // `FnPtr[ret]` names one stored result: a tuple return is one
        // aggregate value, so the signature keeps it whole instead of the
        // flattened components `annotate_call` writes for a direct call
        // (D-93). Both executors check this shape against the callee.
        for region in &mut self.regions {
            for ins in &mut region.instrs {
                if ins.result == Some(v) {
                    if let Some(sig) = &mut ins.signature {
                        sig.rets = vec![ret_ty.clone()];
                    }
                }
            }
        }
        let typed = Typed {
            op: Operand::Value(v),
            ty: ret_ty,
            label,
        };
        let call_value = Expr::new(
            ExprKind::Call {
                callee: Box::new(callee_expr.clone()),
                args: args.to_vec(),
            },
            span,
        );
        self.record_call_contract_facts(
            &Pattern::Wild(span),
            &call_value,
            &typed,
            &BTreeMap::new(),
        );
        Ok(typed)
    }

    fn lower_call(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        if let Some(derived) = self.lower_derived_call(callee, args, span)? {
            return Ok(derived);
        }
        if let Some(boxed) = self.lower_box_new(callee, args, span)? {
            return Ok(boxed);
        }
        if let Some(buffer) = self.lower_buffer_from_str(callee, args, span)? {
            return Ok(buffer);
        }
        if let Some(buffer) = self.lower_buffer_new(callee, args, span)? {
            return Ok(buffer);
        }
        if let Some(string) = self.lower_string_ctor(callee, args, span)? {
            return Ok(string);
        }
        if let Some(text) = self.lower_str_from_utf8(callee, args, span)? {
            return Ok(text);
        }
        if let Some(ch) = self.lower_char_from_u32(callee, args, span)? {
            return Ok(ch);
        }
        if let Some(vector) = self.lower_vec_ctor(callee, args, span)? {
            return Ok(vector);
        }
        if let ExprKind::Path {
            path,
            args: explicit,
        } = &callee.kind
        {
            let owner = path
                .segments
                .len()
                .checked_sub(2)
                .and_then(|index| path.segments.get(index))
                .map(|id| id.name.as_str());
            let name = path
                .segments
                .last()
                .map(|id| id.name.as_str())
                .unwrap_or("");
            if let (Some(owner), false) = (owner, args.is_empty()) {
                if let Some(trait_sig) = self
                    .table
                    .trait_method(owner, name)
                    .or_else(|| self.table.standard_trait(owner, name))
                {
                    if trait_sig.has_self() {
                        // UFCS supplies the receiver as the first ordinary
                        // argument. Lower it once, resolve the impl from its
                        // concrete type, and then reuse method lowering with
                        // that receiver and the remaining arguments.
                        let receiver = self.lower_call_argument(&args[0], None)?;
                        let receiver_ty = receiver.ty.strip_mode().clone();
                        let method_path = Path::new(
                            vec![
                                Ident::new(head_name(&receiver_ty), span),
                                Ident::new(name.to_string(), span),
                            ],
                            span,
                        );
                        let resolved = self
                            .table
                            .function(&self.module, &method_path)
                            .cloned()
                            .or_else(|| self.method_signature(&receiver_ty, name))
                            .unwrap_or_else(|| trait_sig.clone());
                        let (_, formal) =
                            self.instantiate(&resolved, explicit, &[], Some(&receiver.ty));
                        // `&self` and by-value `self` have no explicit type in
                        // the surface AST; their type is the impl receiver,
                        // not the unresolved trait `Self` path.
                        let receiver_formal = match resolved.params.first().map(|p| &p.kind) {
                            Some(ParamKind::SelfRef { mutable }) => Some(Type::new(
                                TypeKind::Borrow {
                                    lifetime: None,
                                    mutable: *mutable,
                                    inner: Box::new(receiver.ty.strip_mode().clone()),
                                },
                                span,
                            )),
                            Some(ParamKind::SelfValue) => Some(receiver.ty.strip_mode().clone()),
                            _ => formal.first().and_then(Option::as_ref).cloned(),
                        };
                        if let Some(formal) = receiver_formal {
                            self.check_typed(&formal, &receiver, &args[0])?;
                        }
                        return self.lower_method_inner(
                            &args[0],
                            name,
                            explicit,
                            &args[1..],
                            span,
                            Some(receiver),
                            Some(resolved),
                        );
                    }
                }
            }
            if owner == Some("Arr") && name == "from_static" {
                return self.lower_arr_from_static(args, span);
            }
            if owner == Some("Default") && name == "default" && args.is_empty() {
                if let Some(expected) = self.expected.clone() {
                    let literal = match scalar_primitive(expected.strip_mode()).as_deref() {
                        Some("bool") => Some(LitVal::Bool(false)),
                        Some("char") => Some(LitVal::Char('\0')),
                        Some(_) if is_float(&expected) => Some(LitVal::Float(0.0)),
                        Some(_) => Some(LitVal::Int(0)),
                        None if matches!(expected.strip_mode().kind, TypeKind::Unit) => {
                            Some(LitVal::Unit)
                        }
                        None => None,
                    };
                    if let Some(literal) = literal {
                        return Ok(Typed::lit(literal, expected));
                    }
                }
            }
            match name {
                "par_map" if args.len() == 2 => {
                    return self.lower_fixed_par(&args[0], &args[1], None, false, span);
                }
                "par_reduce" if args.len() == 3 => {
                    return self.lower_fixed_par(&args[0], &args[2], Some(&args[1]), true, span);
                }
                "par_map" | "par_reduce" => {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`par_map(array, f)` expects two arguments; `par_reduce(array, init, f)` expects three",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                _ => {}
            }
        }
        let (name, mut target, mut sig, explicit, external, constructor) = match &callee.kind {
            ExprKind::Path {
                path,
                args: explicit,
            } => {
                let name = path.text();
                if path.segments.len() == 1 {
                    if let Some(b) = self.lookup(&name) {
                        if head_name(&b.ty) != "FnPtr" {
                            // The name is known and its type is what stops the
                            // call, so this is a type diagnostic about the
                            // callee, not an unknown-name one (D-92).
                            return Err(Diagnostic::new(
                                ErrorCode::Type,
                                callee.span,
                                format!(
                                    "`{name}` has type `{}`, which is not callable; a call needs \
                                     a named function",
                                    b.ty.describe()
                                ),
                            )
                            .with_subcode("NOT_CALLABLE"));
                        }
                        // A closure literal is typed `FnPtr`, and a `FnPtr`
                        // value is executable now (D-93): the call is an
                        // indirect call through the value, checked against
                        // the signature this site can see. It used to
                        // synthesize `fnptr:{name}`, a symbol nothing emits
                        // (`E5005/VM: no such function fnptr:f` and
                        // `undefined value '@lat_fnptr_f'` on the native leg).
                        let callee_t = self.use_binding(&name, callee.span, false)?;
                        return self.lower_indirect_call(callee_t, callee, args, span);
                    } else if let Some((en, vn)) = self.variant_of(path) {
                        return self.lower_variant_call(&en, &vn, args, explicit, span);
                    } else if let Some(sig) = self.table.function(&self.module, path) {
                        (
                            name,
                            sig.symbol.clone(),
                            Some(sig.clone()),
                            explicit.clone(),
                            false,
                            None,
                        )
                    } else if let Some(ty) = self.table.constructor(path) {
                        (name.clone(), name, None, explicit.clone(), false, Some(ty))
                    } else if builtin_call(&name, span).is_some() {
                        (name.clone(), name, None, explicit.clone(), false, None)
                    } else if let Some(sig) = self.table.standard_in(&self.module, path) {
                        (
                            name,
                            sig.symbol.clone(),
                            Some(sig.clone()),
                            explicit.clone(),
                            false,
                            None,
                        )
                    } else if self.table.external(&self.module, path) {
                        (name.clone(), name, None, explicit.clone(), true, None)
                    } else {
                        return Err(self.unknown_name(&name, callee.span));
                    }
                } else if let Some((en, vn)) = self.variant_of(path) {
                    return self.lower_variant_call(&en, &vn, args, explicit, span);
                } else if let Some(sig) = self.table.function(&self.module, path) {
                    (
                        name,
                        sig.symbol.clone(),
                        Some(sig.clone()),
                        explicit.clone(),
                        false,
                        None,
                    )
                } else if let Some(sig) = self.table.standard_in(&self.module, path) {
                    (
                        name,
                        sig.symbol.clone(),
                        Some(sig.clone()),
                        explicit.clone(),
                        false,
                        None,
                    )
                } else if let Some(sig) = path
                    .segments
                    .get(path.segments.len().saturating_sub(2))
                    .and_then(|i| {
                        self.table
                            .trait_method(&i.name, &path.segments.last().unwrap().name)
                            .or_else(|| {
                                self.table
                                    .standard_trait(&i.name, &path.segments.last().unwrap().name)
                            })
                    })
                {
                    (
                        name,
                        sig.symbol.clone(),
                        Some(sig.clone()),
                        explicit.clone(),
                        false,
                        None,
                    )
                } else if let Some(ty) =
                    associated_constructor(path, explicit, &self.expected, span)
                {
                    (name.clone(), name, None, explicit.clone(), false, Some(ty))
                } else if let Some(ty) = self.table.constructor(path) {
                    (name.clone(), name, None, explicit.clone(), false, Some(ty))
                } else if builtin_call(&name, span).is_some() {
                    (name.clone(), name, None, explicit.clone(), false, None)
                } else if self.table.external(&self.module, path) {
                    (name.clone(), name, None, explicit.clone(), true, None)
                } else {
                    return Err(self.unknown_name(&name, callee.span));
                }
            }
            _ => {
                let t = self.lower_expr(callee)?;
                if head_name(&t.ty) != "FnPtr" && head_name(&t.ty) != "?" {
                    // A block followed by `(…)` is a *call* of that block, so the
                    // diagnostic says what the block's type is and what a call
                    // needs. It used to say "expression is not callable" under
                    // `E1004/UNKNOWN_NAME`, which pointed at a name that did not
                    // exist in the program (D-92).
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        callee.span,
                        format!(
                            "an expression of type `{}` is not callable; a call needs a named \
                             function (a block followed by `(` is a call of the block, not a \
                             new statement)",
                            t.ty.describe()
                        ),
                    )
                    .with_subcode("NOT_CALLABLE"));
                }
                if head_name(&t.ty) == "FnPtr" {
                    return self.lower_indirect_call(t, callee, args, span);
                }
                let base = self.materialise(&t);
                (
                    format!("#call{base}"),
                    format!("#call{base}"),
                    None,
                    Vec::new(),
                    false,
                    None,
                )
            }
        };
        // A `stream fn` is a state machine, and this build drives none: calling
        // one returns a placeholder while the body stops at its first `yield`
        // (`stream fn s(x) -> u64 { yield x }` called as `s(1) + 1` printed 1,
        // not 2). A silent wrong answer is the one failure the language promises
        // never to produce, so the call is refused where the name is. The
        // declaration stays legal: it is what §14.9 and
        // `corpus/min/cap_in_stream_state.lat` measure (D-104).
        if let Some(signature) = sig.as_ref() {
            if signature.suspends {
                return Err(Diagnostic::new(
                    ErrorCode::Concurrency,
                    span,
                    format!(
                        "`{}` is a `stream fn`: calling it directly would run its body \
                         only to the first `yield` and return a placeholder instead of \
                         the value the body computes. Drive the stream through its \
                         step loop (§4.6.6), or compose it through a channel",
                        signature.symbol
                    ),
                )
                .with_subcode("STREAM_CALL"));
            }
        }
        // A trait associated function is a declaration, not a runtime symbol.
        // Once the expected result type identifies the implementing type,
        // dispatch to that type's ordinary impl method (for example
        // `Default::default()` in a `P { x: ... }` field becomes `P::default`).
        // Keep the concrete signature as well as the symbol: its `Self`
        // return/parameter types must be instantiated with the expected type.
        if let Some(signature) = sig.clone() {
            if let Some(owner) = &signature.owner {
                let method = signature
                    .symbol
                    .rsplit("::")
                    .next()
                    .unwrap_or_default()
                    .to_string();
                let is_trait = self.table.trait_methods.contains_key(owner)
                    || self
                        .table
                        .standard_trait(
                            owner,
                            signature.symbol.rsplit("::").next().unwrap_or_default(),
                        )
                        .is_some();
                if is_trait && head_name(&signature.ret) == "Self" && !signature.has_self() {
                    if let Some(expected) = self.expected.clone() {
                        let head = head_name(expected.strip_mode());
                        if head != "?" {
                            let impl_path = Path::new(
                                vec![
                                    Ident::new(head.clone(), span),
                                    Ident::new(method.clone(), span),
                                ],
                                span,
                            );
                            if let Some(impl_sig) = self.table.function(&self.module, &impl_path) {
                                target = impl_sig.symbol.clone();
                                sig = Some(impl_sig.clone());
                            } else if self.generic_bounds.contains_key(&head) {
                                // A generic field with a `Default` bound still
                                // has a statically known dispatch target,
                                // namely the type parameter's impl.
                                target = format!("{head}::{method}");
                            }
                        }
                    }
                }
            }
        }
        let mut ops = Vec::new();
        let mut label = Label::Public;
        let mut actual = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let formal = sig.as_ref().and_then(|s| {
                self.instantiate(s, &explicit, &actual, None)
                    .1
                    .get(i)
                    .cloned()
                    .flatten()
            });
            if let Some(t) = &formal {
                check_literal_against(t, a)?;
            }
            let t = self.lower_call_argument(a, formal.as_ref())?;
            if let (Some(signature), Some(tformal)) = (&sig, &formal) {
                // Include the argument currently being checked when inferring
                // the callee's generics. Otherwise a const-generic formal such
                // as `&Arr[u8, n]` is compared with a concrete static array
                // before `n` has had a chance to become its literal length.
                let mut with_current = actual.clone();
                with_current.push(t.ty.clone());
                let inferred = self
                    .instantiate(signature, &explicit, &with_current, None)
                    .1
                    .get(i)
                    .cloned()
                    .flatten();
                self.check_typed(inferred.as_ref().unwrap_or(tformal), &t, a)?;
            }
            actual.push(t.ty.clone());
            label = label.join(t.label);
            ops.push(self.materialise(&t));
        }
        if let Some(sig) = &sig {
            let count = sig
                .params
                .iter()
                .filter(|p| !matches!(p.kind, ParamKind::AttrOnly(_)))
                .count();
            if count != args.len()
                && !sig
                    .params
                    .iter()
                    .any(|p| matches!(p.kind, ParamKind::AttrOnly(_)))
            {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    format!("`{name}` expects {count} argument(s), got {}", args.len()),
                )
                .with_subcode("TYPE_MISMATCH"));
            }
        }
        let call_params = if let Some(sig) = &sig {
            let (_, instantiated) = self.instantiate(sig, &explicit, &actual, None);
            let mut params = Vec::new();
            for (p, ty) in sig.params.iter().zip(instantiated) {
                if matches!(p.kind, ParamKind::AttrOnly(_)) {
                    continue;
                }
                params.push(ty.unwrap_or_else(|| {
                    actual
                        .get(params.len())
                        .cloned()
                        .unwrap_or_else(|| path_type("?", span))
                }));
            }
            params
        } else {
            actual.to_vec()
        };
        if sig.is_none() && name == "mid" {
            self.record_mid_call(args, span);
        }
        let call_generic_args = sig
            .as_ref()
            .map(|sig| self.generic_substitutions(sig, &explicit, &actual, None))
            .unwrap_or_default();
        if let Some(sig) = &sig {
            self.check_generic_bounds(sig, &call_generic_args, span)?;
        }
        let ty = if let Some(sig) = sig {
            let (ret, _) = self.instantiate(&sig, &explicit, &actual, None);
            ret
        } else if let Some(ty) = constructor {
            ty
        } else if let Some(ty) = builtin_call(&name, span) {
            ty
        } else if external {
            path_type("?", span)
        } else if let Some(b) = self.lookup(&name) {
            match &b.ty.kind {
                TypeKind::Path { args, .. } => args
                    .last()
                    .and_then(|a| match a {
                        TypeArg::Type(t) => Some(t.clone()),
                        _ => None,
                    })
                    .unwrap_or_else(|| path_type("?", span)),
                _ => path_type("?", span),
            }
        } else {
            path_type("?", span)
        };
        if let Some(operation) =
            derived_operation_for_name(target.rsplit("::").next().unwrap_or(target.as_str()))
        {
            let schema_ty = if operation == "deserialize" {
                derived_result_ok_type(&ty)
            } else {
                actual.first().cloned()
            };
            if let Some(schema_ty) = schema_ty {
                if let Some(diagnostic) = crate::derive::instantiated_diagnostic(
                    &schema_ty,
                    &self.generic_names,
                    self.table,
                    operation,
                    span,
                ) {
                    return Err(diagnostic);
                }
            }
        }
        if let Some(operation) = standard_derived_operation(&target) {
            let schema_ty = if matches!(operation, "from-json" | "from-bytes") {
                derived_result_ok_type(&ty)
            } else {
                actual.first().cloned()
            }
            .ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Derive,
                    span,
                    "standard derived format call has no type from which to build its schema",
                )
                .with_subcode("DERIVE_UNKNOWN")
            })?;
            if let Some(diagnostic) = crate::derive::instantiated_diagnostic(
                &schema_ty,
                &self.generic_names,
                self.table,
                operation,
                span,
            ) {
                return Err(diagnostic);
            }
            let mut builder =
                crate::derive_schema::SchemaBuilder::new(&self.table.derive_declarations);
            builder.with_generics(&self.generic_names);
            let schema = builder.for_type(&schema_ty).ok_or_else(|| {
                Diagnostic::new(
                    ErrorCode::Derive,
                    span,
                    "could not construct a typed standard-format schema",
                )
                .with_subcode("DERIVE_UNKNOWN")
            })?;
            let schema_hex = lattice_ast::derive::hex_encode(&schema.encode());
            target = format!("__lat_derive_{operation}:{schema_hex}");
        }
        let v = self.emit(
            Op::Call {
                target: CallTarget::Builtin(target),
                nargs: args.len() as u32,
            },
            ops,
            vec![],
        );
        self.call_generic_args.insert(v, call_generic_args.clone());
        self.annotate_call(v, call_params, vec![ty.clone()], call_generic_args);
        let typed = Typed {
            op: Operand::Value(v),
            ty,
            label,
        };
        // Record at the call itself, before a surrounding `let` retires or
        // shadows any argument binding.  This covers tail calls, call
        // arguments, conditions, and other positions where there is no later
        // binding hook at which a contract could otherwise be checked.
        let call_value = Expr::new(
            ExprKind::Call {
                callee: Box::new(callee.clone()),
                args: args.to_vec(),
            },
            span,
        );
        self.record_call_contract_facts(
            &Pattern::Wild(span),
            &call_value,
            &typed,
            &BTreeMap::new(),
        );
        Ok(typed)
    }

    /// Check that the actual type arguments of a call satisfy the callee's
    /// declared trait bounds (§4.1, §12.1).
    ///
    /// A bound is an obligation at every instantiation, not a hint. Before this
    /// check `drive[T: Peek](x: &T)` accepted a `Q` with no `impl Peek`,
    /// monomorphised to a call of the nonexistent `Q::peek`, and the program
    /// either died in a backend (`E5005/VM`) or, for a generic the compiler
    /// dropped, reported nothing at all (D-80).
    ///
    /// Only traits that carry a declaration and only closed actual types are
    /// decided here: an open parameter is the caller's own bound, and the
    /// structural predicates (`Copy`, `Pod`, `Send`, …) are derived by §4.1
    /// rules rather than by an `impl` item.
    fn check_generic_bounds(
        &self,
        sig: &FnSignature,
        substitutions: &BTreeMap<String, TypeArg>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        for generic in &sig.generics {
            let lattice_ast::surface::GenericParam::Type(param, bounds) = generic else {
                continue;
            };
            let Some(TypeArg::Type(actual)) = substitutions.get(&param.name) else {
                continue;
            };
            let actual = actual.strip_mode().clone();
            let head = head_name(&actual);
            if head.is_empty() || head == "?" || self.generic_names.contains(&head) {
                continue;
            }
            for bound in bounds {
                let Some(trait_name) = bound.path.segments.last().map(|id| id.name.clone()) else {
                    continue;
                };
                if !self.table.trait_methods.contains_key(&trait_name) {
                    continue;
                }
                if self
                    .table
                    .trait_impls
                    .contains(&(trait_name.clone(), head.clone()))
                {
                    continue;
                }
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    format!(
                        "`{head}` does not implement `{trait_name}`, which `{}` requires of `{}`",
                        sig.symbol, param.name
                    ),
                )
                .with_subcode("TRAIT_IMPL_MISSING"));
            }
        }
        Ok(())
    }

    fn generic_substitutions(
        &self,
        sig: &FnSignature,
        explicit: &[TypeArg],
        actual: &[Type],
        recv: Option<&Type>,
    ) -> BTreeMap<String, TypeArg> {
        let names: Vec<String> = sig.generics.iter().map(|g| g.name()).collect();
        let mut map = BTreeMap::new();
        for (n, a) in names.iter().zip(explicit) {
            map.insert(n.clone(), a.clone());
        }
        let expected_self = self.expected.as_ref().map(|ty| ty.strip_mode().clone());
        if let Some(recv) = recv {
            map.insert("Self".into(), TypeArg::Type(recv.strip_mode().clone()));
        } else if let Some(owner) = &sig.owner {
            if self.table.trait_methods.contains_key(owner)
                || self
                    .table
                    .standard_trait(owner, sig.symbol.rsplit("::").next().unwrap_or_default())
                    .is_some()
            {
                if let Some(expected) = expected_self.filter(|ty| head_name(ty) != "?") {
                    map.insert("Self".into(), TypeArg::Type(expected));
                }
            } else {
                // Associated functions have no receiver value from which to
                // infer their impl generics. The expected result type is the
                // available instantiation environment (`P::default()` in a
                // `P[i64]` field, for example).
                let self_ty = expected_self
                    .filter(|ty| head_name(ty) == owner.as_str())
                    .unwrap_or_else(|| path_type(owner, sig.ret.span));
                map.insert("Self".into(), TypeArg::Type(self_ty.clone()));
                let names = self
                    .table
                    .struct_for_name(owner, &self.module)
                    .map(|s| s.generic_arities.clone())
                    .or_else(|| {
                        self.table
                            .enum_for_name(owner, &self.module)
                            .map(|e| e.generics.clone())
                    })
                    .unwrap_or_default();
                for (n, a) in names.iter().zip(type_args(&self_ty)) {
                    map.entry(n.clone()).or_insert(a.clone());
                }
            }
        }
        if let Some(recv) = recv {
            if let Some(owner) = &sig.owner {
                let names = self
                    .table
                    .struct_for_name(owner, &self.module)
                    .map(|s| s.generic_arities.clone())
                    .or_else(|| {
                        self.table
                            .enum_for_name(owner, &self.module)
                            .map(|e| e.generics.clone())
                    })
                    .unwrap_or_default();
                for (n, a) in names.iter().zip(type_args(recv)) {
                    map.entry(n.clone()).or_insert(a.clone());
                }
            }
        }
        let offset = usize::from(sig.has_self() && recv.is_some());
        for (i, p) in sig.params.iter().enumerate().skip(offset) {
            if let Some(formal) = p.ty() {
                if let Some(a) = actual.get(i - offset) {
                    infer_types(formal, a, &names, &mut map);
                }
            }
        }
        // A result-only generic (notably `from_json<T>`) is inferred from the
        // expected result type when the input cannot mention `T`.  A generic
        // that a parameter *does* mention is inferred from the argument only:
        // the argument is a concrete value at the call site, and solving the
        // parameter from the declared result would report a spurious argument
        // or literal mismatch (`identity(3u8)` returned as `bool` would blame
        // `3u8`) instead of the real result-type error.
        if let Some(expected) = self.expected.as_ref() {
            let result_only: Vec<String> = names
                .iter()
                .filter(|name| {
                    !sig.params.iter().any(|p| {
                        p.ty()
                            .is_some_and(|t| mentions_param(t, std::slice::from_ref(*name)))
                    })
                })
                .cloned()
                .collect();
            infer_types(&sig.ret, expected, &result_only, &mut map);
        }
        // Resolve associated paths only after ordinary generic inference.  In
        // particular, `F::Error` is not a module path and must never be left
        // as an opaque `Error` in the call's result type.
        for param in &sig.generics {
            let GenericParam::Type(id, bounds) = param else {
                continue;
            };
            let Some(TypeArg::Type(actual_ty)) = map.get(&id.name).cloned() else {
                continue;
            };
            let self_name = head_name(actual_ty.strip_mode());
            for bound in bounds {
                let Some(trait_name) = bound.path.segments.last().map(|id| id.name.as_str()) else {
                    continue;
                };
                let prefix = format!("{trait_name}::{self_name}::");
                for (key, ty) in &self.table.associated_types {
                    if let Some(associated) = key.strip_prefix(&prefix) {
                        map.insert(
                            format!("{}::{associated}", id.name),
                            TypeArg::Type(ty.clone()),
                        );
                    }
                }
            }
        }
        map
    }

    fn instantiate(
        &self,
        sig: &FnSignature,
        explicit: &[TypeArg],
        actual: &[Type],
        recv: Option<&Type>,
    ) -> (Type, Vec<Option<Type>>) {
        let map = self.generic_substitutions(sig, explicit, actual, recv);
        let ret = substitute(&sig.ret, &map);
        let params = sig
            .params
            .iter()
            .map(|p| p.ty().map(|t| substitute(t, &map)))
            .collect();
        (ret, params)
    }

    /// Lower `E::Variant { field: value, ... }`. Named payloads have a
    /// declaration-order positional runtime representation, just like tuple
    /// payloads; the source names only determine how values are supplied.
    fn lower_named_variant(
        &mut self,
        en: &str,
        vn: &str,
        explicit: &[TypeArg],
        fields: &[FieldInit],
        base: Option<&Expr>,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        if base.is_some() {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                "struct update syntax is not supported for enum variants",
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let info = self
            .table
            .enum_for_name(en, &self.module)
            .cloned()
            .unwrap_or_default();
        let declared = info.variant_fields.get(vn).cloned().unwrap_or_default();
        let mut seen = BTreeSet::new();
        for field in fields {
            if !declared.iter().any(|(name, _)| name == &field.name.name)
                || !seen.insert(field.name.name.clone())
            {
                return Err(Diagnostic::new(
                    ErrorCode::Name,
                    field.name.span,
                    format!(
                        "unknown or duplicate field `{}` on `{en}::{vn}`",
                        field.name.name
                    ),
                )
                .with_subcode("UNKNOWN_NAME"));
            }
        }
        let mut subs: BTreeMap<String, TypeArg> = info
            .generics
            .iter()
            .zip(explicit)
            .map(|(name, arg)| (name.clone(), arg.clone()))
            .collect();
        if let Some(expected) = &self.expected {
            if head_name(expected) == en {
                for (name, arg) in info.generics.iter().zip(type_args(expected)) {
                    subs.entry(name.clone()).or_insert_with(|| arg.clone());
                }
            }
        }
        let mut payload = Vec::new();
        let mut label = Label::Public;
        let mut initializers = Vec::new();
        for (name, field_ty) in &declared {
            let Some(initializer) = fields.iter().find(|field| field.name.name == *name) else {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    format!("missing field `{name}` on `{en}::{vn}`"),
                )
                .with_subcode("TYPE_MISMATCH"));
            };
            let formal = substitute(field_ty, &subs);
            let value = self.lower_expr_expected(&initializer.value, Some(&formal))?;
            self.check_typed(&formal, &value, &initializer.value)?;
            infer_types(field_ty, &value.ty, &info.generics, &mut subs);
            label = label.join(value.label);
            payload.push(self.materialise(&value));
            initializers.push(initializer.value.clone());
        }
        let mut out = self.construct_variant(en, vn, payload, label, span);
        if let Operand::Value(result) = out.op.clone() {
            for (index, value) in initializers.iter().enumerate() {
                if let Some(lin) = lin_of(value) {
                    self.add_ghost_eq(
                        LinExpr::var(variant_payload_ghost(result, index as u32)),
                        lin,
                    );
                }
            }
        }
        if !info.generics.is_empty() {
            let args = info
                .generics
                .iter()
                .map(|name| {
                    subs.get(name)
                        .cloned()
                        .unwrap_or_else(|| TypeArg::Type(path_type("?", span)))
                })
                .collect();
            out.ty = named_type(en, args, span);
            if let Operand::Value(result) = out.op.clone() {
                self.set_result_ty(result, out.ty.clone());
            }
        }
        Ok(out)
    }

    fn lower_variant_call(
        &mut self,
        en: &str,
        vn: &str,
        args: &[Expr],
        explicit: &[TypeArg],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let info = self
            .table
            .enum_for_name(en, &self.module)
            .cloned()
            .unwrap_or_default();
        let fields = info
            .variants
            .iter()
            .find(|(n, _)| n == vn)
            .map(|(_, fs)| fs.clone())
            .unwrap_or_default();
        if fields.len() != args.len() {
            return Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!(
                    "variant `{en}::{vn}` expects {} argument(s), got {}",
                    fields.len(),
                    args.len()
                ),
            )
            .with_subcode("TYPE_MISMATCH"));
        }
        let mut subs: BTreeMap<String, TypeArg> = info
            .generics
            .iter()
            .zip(explicit)
            .map(|(n, a)| (n.clone(), a.clone()))
            .collect();
        if let Some(expected) = &self.expected {
            if head_name(expected) == en {
                for (n, a) in info.generics.iter().zip(type_args(expected)) {
                    subs.entry(n.clone()).or_insert(a.clone());
                }
            }
        }
        let mut payload = Vec::new();
        let mut label = Label::Public;
        for (i, a) in args.iter().enumerate() {
            let formal = fields.get(i).map(|f| substitute(f, &subs));
            let t = self.lower_expr_expected(a, formal.as_ref())?;
            if let Some(f) = &formal {
                self.check_typed(f, &t, a)?;
            }
            if let Some(f) = fields.get(i) {
                infer_types(f, &t.ty, &info.generics, &mut subs);
            }
            label = label.join(t.label);
            payload.push(self.materialise(&t));
        }
        let mut out = self.construct_variant(en, vn, payload, label, span);
        if let Operand::Value(result) = out.op.clone() {
            for (index, arg) in args.iter().enumerate() {
                if let Some(lin) = lin_of(arg) {
                    self.add_ghost_eq(
                        LinExpr::var(variant_payload_ghost(result, index as u32)),
                        lin,
                    );
                }
            }
        }
        if !info.generics.is_empty() {
            let args = info
                .generics
                .iter()
                .map(|n| {
                    subs.get(n)
                        .cloned()
                        .unwrap_or_else(|| TypeArg::Type(path_type("?", span)))
                })
                .collect();
            out.ty = named_type(en, args, span);
            if let Operand::Value(result) = out.op.clone() {
                self.set_result_ty(result, out.ty.clone());
            }
        }
        Ok(out)
    }

    /// Types are checked at their use site, not only for a hand-picked set of
    /// expression shapes. Unknown external/generic types are genuinely unknown;
    /// all other types (including references and aggregates) are comparable.
    /// Two arms agree when their types match, or when one of them is a borrow of
    /// a `Copy` scalar and the other is that scalar: the value is the same in
    /// both executors, and with no `*` in the grammar the payload of
    /// `Option[&T]` reaches the join only this way (DEVIATIONS D-79).
    fn arm_types_agree(&self, prev: &Type, body: &Typed) -> bool {
        let prev_read = scalar_behind_borrow(prev);
        let body_read = scalar_behind_borrow(&body.ty);
        self.types_match(prev, &body.ty)
            || self.types_match(
                prev_read.as_ref().unwrap_or(prev),
                body_read.as_ref().unwrap_or(&body.ty),
            )
    }

    fn check_typed(&self, declared: &Type, t: &Typed, e: &Expr) -> Result<(), Diagnostic> {
        // A borrow of a `Copy` scalar reads as the scalar at a use site: with no
        // `*` in the grammar this is how an `Option[&T]` payload reaches a value
        // position (DEVIATIONS D-79). The direction matters — the *expression*
        // is read, the declared type is not — so passing an `own` value where a
        // `&T` is declared stays a type error (that would be a borrow the
        // program never took).
        let read = scalar_behind_borrow(&t.ty);
        let actual = match declared.kind {
            // The declared type is a borrow: the borrow is what is expected, so
            // it is passed as one (and a plain value is not a borrow).
            TypeKind::Borrow { .. } => &t.ty,
            _ => read.as_ref().unwrap_or(&t.ty),
        };
        if self.types_match(declared, actual) {
            return Ok(());
        }
        let want = scalar_primitive(declared).unwrap_or_else(|| type_key(declared));
        let have = scalar_primitive(&t.ty).unwrap_or_else(|| type_key(&t.ty));
        Err(Diagnostic::new(
            ErrorCode::Type,
            e.span,
            format!("expression has type `{have}`, but `{want}` is declared"),
        )
        .with_subcode("TYPE_MISMATCH"))
    }

    fn unknown_type(&self, ty: &Type) -> bool {
        if let TypeKind::Path { path, args } = &ty.kind {
            if args.is_empty() && path.segments.len() == 1 {
                let n = &path.segments[0].name;
                let declared = self.table.struct_for_name(n, &self.module).is_some()
                    || self.table.enum_for_name(n, &self.module).is_some()
                    || self.table.opaque.contains_key(n)
                    || self.table.foreign.contains_key(n)
                    || self.table.aliases.contains_key(n);
                // An undeclared lowercase name is not a nominal type: it can be
                // the provisional result of an intrinsic whose signature is not
                // implemented (D-21). It must not masquerade as a known type in
                // D-47, and it must not hide the independent ownership diagnostic.
                let provisional = n != "str"
                    && n.chars().next().is_some_and(|c| c.is_ascii_lowercase())
                    && scalar_primitive(ty).is_none()
                    && !declared;
                return n == "?"
                    || self.generic_names.contains(n)
                    || (self.table.generics.contains(n) && !declared)
                    || provisional;
            }
        }
        false
    }

    fn types_match(&self, a: &Type, b: &Type) -> bool {
        // `Cap[k]` elaboration (`docs/TESTABILITY.md` §2): equality is
        // decided on the concrete types of this instantiation, so a
        // provider value satisfies a `&Cap[k]` parameter exactly when the
        // kind elaborated to its type here — and never in the sys
        // instantiation, where the map is empty and `&Cap[k]` means the
        // sealed token. Elaboration is idempotent (no `Cap[k]` remains),
        // so the recursive calls below re-enter harmlessly.
        if !self.table.cap_elaboration.is_empty() {
            let ea = self.table.elaborate(a);
            let eb = self.table.elaborate(b);
            return self.types_match_inner(&ea, &eb);
        }
        self.types_match_inner(a, b)
    }

    fn types_match_inner(&self, a: &Type, b: &Type) -> bool {
        if self.unknown_type(a)
            || self.unknown_type(b)
            || matches!(a.kind, TypeKind::Never)
            || matches!(b.kind, TypeKind::Never)
        {
            return true;
        }
        if let (Some(x), Some(y)) = (scalar_primitive(a), scalar_primitive(b)) {
            return x == y;
        }
        if type_key(a) == type_key(b) {
            return true;
        }
        if (matches!(head_name(a).as_str(), "Fin" | "Nat")
            && scalar_primitive(b).as_deref() == Some("u64"))
            || (matches!(head_name(b).as_str(), "Fin" | "Nat")
                && scalar_primitive(a).as_deref() == Some("u64"))
        {
            return true;
        }
        if let (TypeKind::Path { path: pa, args: aa }, TypeKind::Path { path: pb, args: ba }) =
            (&a.kind, &b.kind)
        {
            let ha = head_name(a);
            let hb = head_name(b);
            if ha != hb
                && (self
                    .table
                    .aliases
                    .get(&ha)
                    .is_some_and(|t| self.types_match(t, b))
                    || self
                        .table
                        .aliases
                        .get(&hb)
                        .is_some_and(|t| self.types_match(a, t)))
            {
                return true;
            }
            if ha != hb {
                return false;
            }
            if pa.text() != pb.text() {
                // Identity is the resolved declaration, not the spelling
                // (D-119): `inner::Mem` and a bare `Mem` denoting the
                // standard type are different types although their heads
                // match. When both sides resolve, their qualified keys
                // decide; otherwise the historical guard stands.
                let differ = match (
                    self.table.nominal_key(a, &self.module),
                    self.table.nominal_key(b, &self.module),
                ) {
                    (Some(x), Some(y)) => x != y,
                    _ => {
                        !(self.table.struct_for_name(&ha, &self.module).is_some()
                            || self.table.enum_for_name(&ha, &self.module).is_some()
                            || self.table.opaque.contains_key(&ha)
                            || self.table.foreign.contains_key(&ha))
                    }
                };
                if differ {
                    return false;
                }
            }
            if aa.len() != ba.len() {
                return aa.is_empty() || ba.is_empty();
            }
            return aa.iter().zip(ba).all(|(a, b)| match (a, b) {
                (TypeArg::Type(a), TypeArg::Type(b)) => self.types_match(a, b),
                (TypeArg::Const(a), TypeArg::Const(b)) => match (const_int(a), const_int(b)) {
                    (Some(a), Some(b)) => a == b,
                    (None, None) => expr_text(a) == expr_text(b),
                    _ => false,
                },
                (TypeArg::Type(a), TypeArg::Const(b)) | (TypeArg::Const(b), TypeArg::Type(a)) => {
                    const_int(b).is_some()
                        && type_arg_expr(&TypeArg::Type(a.clone())).and_then(|e| const_int(&e))
                            == const_int(b)
                }
                (TypeArg::Lifetime(a), TypeArg::Lifetime(b)) => a == b,
                _ => false,
            });
        }
        match (&a.kind, &b.kind) {
            (
                TypeKind::Borrow {
                    mutable: x,
                    inner: a,
                    ..
                },
                TypeKind::Borrow {
                    mutable: y,
                    inner: b,
                    ..
                },
            ) => {
                if lattice_ast::debug::dump("DERIVE_TYPES") {
                    eprintln!("borrow compare: {:?} {:?} mutable={x}/{y}", a, b);
                }
                x == y
                    && (self.types_match(a, b)
                        || self.vec_slice_borrow_matches(a, b)
                        || self.vec_slice_borrow_matches(b, a))
            }
            (TypeKind::Own(a), TypeKind::Own(b)) => self.types_match(a, b),
            // For a type with no owned resources the mode carries no
            // information: `own u64`/`own P` (a copy struct) is the same type
            // as `u64`/`P`. Keeping them distinct rejected `fn f(x: own u64)
            // -> u64 { x }` and `let q: P = take(P { .. })`.
            (TypeKind::Own(a), _) => {
                self.types_match(a, b) && (self.table.owns(a) || !self.table.is_linear(a))
            }
            (_, TypeKind::Own(b)) => {
                self.types_match(a, b) && (self.table.owns(b) || !self.table.is_linear(b))
            }
            (TypeKind::Tuple(a), TypeKind::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.types_match(a, b))
            }
            (TypeKind::Slice(a), TypeKind::Slice(b)) => self.types_match(a, b),
            (TypeKind::Unit, TypeKind::Unit) => true,
            _ => false,
        }
    }

    /// A borrowed growable byte/vector buffer has the same read-only view as
    /// the corresponding slice.  This is a borrow coercion, not an owned type
    /// conversion; the VM already represents both with their byte sequence.
    fn vec_slice_borrow_matches(&self, from: &Type, to: &Type) -> bool {
        let from = from.strip_mode();
        let to = to.strip_mode();
        let TypeKind::Path { path, args } = &from.kind else {
            return false;
        };
        if path.segments.last().map(|id| id.name.as_str()) != Some("Vec") || args.len() != 1 {
            return false;
        }
        let Some(TypeArg::Type(element)) = args.first() else {
            return false;
        };
        if lattice_ast::debug::dump("DERIVE_TYPES") {
            eprintln!("vec slice coercion: from={:?} to={:?}", from, to);
        }
        match &to.kind {
            TypeKind::Slice(slice) => self.types_match(element, slice),
            _ => false,
        }
    }

    /// Record the standard key of a nominal type the program named but
    /// never consulted through a call path (D-127). A library type named
    /// only in an annotation (`own PathBuf` parameter, `Vec[own PathBuf]`
    /// element) records no key on its own: the declaration and its impls
    /// are never spliced, so every method on it — inherent, trait or
    /// derived — is unknown downstream even though the signature table
    /// knows the type. Callers are the refusal sites that fire exactly
    /// then (unknown method, missing `Free` for drop glue): recording the
    /// nominal key splices the declaration with its impls and the next
    /// linking round resolves. A user type records nothing (`nominal`
    /// finds no library item) and the refusal stands as written.
    fn record_standard_nominal(&self, ty: &Type) {
        if let Some(key) = self.table.nominal_key(ty, &self.module) {
            let fresh = !self.table.resolved_standard.borrow().contains(&key);
            if fresh && crate::stdlib_link::nominal(&key).is_some() {
                self.table.resolved_standard.borrow_mut().insert(key);
            }
        }
    }

    fn method_signature(&self, recv: &Type, name: &str) -> Option<FnSignature> {
        if let Some(sig) = self.table.method(&self.module, recv, name) {
            return Some(sig.clone());
        }
        let head = head_name(recv);
        if scalar_primitive(recv).is_some() || self.table.foreign.contains_key(&head) {
            let tr = match name {
                "clone" => Some("Clone"),
                "eq" => Some("Eq"),
                "cmp" => Some("Ord"),
                _ => None,
            };
            if let Some(sig) = tr.and_then(|tr| self.table.standard_trait(tr, name)) {
                return Some(sig.clone());
            }
        }
        if let Some(bounds) = self.generic_bounds.get(&head) {
            for tr in bounds {
                if let Some(sig) = self
                    .table
                    .trait_method(tr, name)
                    .or_else(|| self.table.standard_trait(tr, name))
                {
                    return Some(sig.clone());
                }
            }
        }
        // Trait dispatch resolved through the trait declaration names no
        // impl body: a concrete receiver (`br.read(..)` on a
        // `BufReader[Stdin]`) executes the impl's own function, whose
        // block the linking pass must splice — record its symbol as a
        // demand, as `types::method` does for inherent calls (trait
        // dispatch bypasses that funnel). A generic receiver (`R::read`
        // inside `read_to_end[R]`) has no entry and records nothing; a
        // derived impl's body is generated from the type's declaration
        // and its `@Trait` demand would name no item, so it is skipped
        // by the same suffix check `types::method` applies.
        if let Some(sig) = self.table.impl_methods.get(&format!("{head}::{name}")) {
            let derived = sig
                .symbol
                .rsplit('@')
                .next()
                .filter(|_| sig.symbol.contains('@'))
                .is_some_and(|trait_name| {
                    self.table.derived_impls.iter().any(|(t, k)| {
                        t == trait_name
                            && (k == &head || k.rsplit("::").next() == Some(head.as_str()))
                    })
                });
            if !derived && (sig.symbol.starts_with("std::") || sig.symbol.starts_with("core::")) {
                self.table
                    .resolved_standard
                    .borrow_mut()
                    .insert(sig.symbol.clone());
            }
        }
        None
    }

    /// The type of a place without lowering it (§3.1 `Place`). A store needs the
    /// destination type *before* the value is lowered, and an `own` replacement
    /// is decided on that same type, so the walk here is type-only.
    fn place_type(&self, place: &lattice_ast::surface::Place) -> Option<Type> {
        let mut ty = self.lookup(&place.root.name)?.ty.clone();
        for step in &place.steps {
            match step {
                lattice_ast::surface::PlaceStep::Field(name) => {
                    let info = self.table.struct_for(&ty, &self.module)?;
                    let field = info.fields.iter().find(|(n, _)| n == &name.name)?.1.clone();
                    let subs = info
                        .generic_arities
                        .iter()
                        .zip(type_args(&ty))
                        .map(|(n, a)| (n.clone(), a.clone()))
                        .collect();
                    ty = substitute(&field, &subs);
                }
                lattice_ast::surface::PlaceStep::Index(_) => ty = elem_of(&ty)?,
            }
        }
        Some(ty)
    }

    fn receiver_type(&self, recv: &Expr) -> Option<Type> {
        match &recv.kind {
            ExprKind::Path { path, .. } if path.segments.len() == 1 => {
                self.lookup(&path.segments[0].name).map(|b| b.ty.clone())
            }
            ExprKind::Field { recv, name } => {
                let ty = self.receiver_type(recv)?;
                let info = self.table.struct_for(&ty, &self.module)?;
                let field = info.fields.iter().find(|(n, _)| n == &name.name)?.1.clone();
                let subs = info
                    .generic_arities
                    .iter()
                    .zip(type_args(&ty))
                    .map(|(n, a)| (n.clone(), a.clone()))
                    .collect();
                Some(substitute(&field, &subs))
            }
            _ => None,
        }
    }

    /// Store a mutated `&mut` receiver back into the place it was borrowed
    /// from (`w.c.bump()`, `self.reader.read_line(..)`).
    ///
    /// A field projection is a *copy* of the aggregate on the VM (and a
    /// materialised slot at LIR): the callee's `&mut` writebacks update the
    /// receiver slot, but the parent aggregate still holds the old field
    /// bytes, so the mutation vanished between the two executors — the
    /// native leg, which passes an interior address, kept it. Rebuilding
    /// the place outwards with `Op::FieldSet` — the same reassembly
    /// `lower_place_assign` performs for `p.f = e` — and rebinding the root
    /// makes the updated receiver the place's value on both legs. Only a
    /// field chain over a mutable (or `&mut`-borrowed) binding qualifies;
    /// anything else keeps the pre-existing behaviour.
    fn store_back_borrowed_receiver(
        &mut self,
        recv: &Expr,
        updated: ValueId,
        receiver_ty: &Type,
        label: Label,
        span: Span,
    ) {
        // Collect the field chain, outermost first, over a path root.
        let mut fields: Vec<String> = Vec::new();
        let mut cur = recv;
        let root_name = loop {
            match &cur.kind {
                ExprKind::Field { recv: inner, name } => {
                    fields.push(name.name.clone());
                    cur = inner;
                }
                ExprKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
                    break path.segments[0].name.clone();
                }
                _ => return,
            }
        };
        if self.fixed.contains(&root_name) {
            return;
        }
        let Some(binding) = self.lookup(&root_name).cloned() else {
            return;
        };
        let root_writable =
            binding.mutable || matches!(binding.ty.kind, TypeKind::Borrow { mutable: true, .. });
        if !root_writable {
            return;
        }
        fields.reverse();
        // Walk the chain once, remembering each level's base value, field
        // index and type. Intermediate values are re-read with `Op::Field`
        // (a pure read) purely to name the `FieldSet` bases below.
        let root_ty = binding.ty.strip_mode().clone();
        let mut chain: Vec<(ValueId, u32, Type)> = Vec::new();
        let mut cur_ty = root_ty.clone();
        let mut cur_val = self.materialise(&Typed {
            op: binding.op.clone(),
            ty: binding.ty.clone(),
            label: binding.label,
        });
        let mut leaf_ty: Option<Type> = None;
        for (level, field) in fields.iter().enumerate() {
            let Some(info) = self.table.struct_for(&cur_ty, &self.module).cloned() else {
                return;
            };
            let Some(index) = info.fields.iter().position(|(n, _)| n == field) else {
                return;
            };
            let field_ty = {
                let subs = info
                    .generic_arities
                    .iter()
                    .zip(type_args(&cur_ty))
                    .map(|(n, a)| (n.clone(), a.clone()))
                    .collect();
                substitute(&info.fields[index].1, &subs)
            };
            let last = level + 1 == fields.len();
            chain.push((cur_val, index as u32, cur_ty.clone()));
            if last {
                leaf_ty = Some(field_ty);
            } else {
                cur_val = self.emit_typed(
                    Op::Field {
                        index: index as u32,
                        ty: head_name(&cur_ty),
                    },
                    vec![cur_val],
                    vec![LitVal::Sym(field.clone())],
                    field_ty.clone(),
                );
                cur_ty = field_ty.strip_mode().clone();
            }
        }
        // The chain must land exactly on the receiver that was borrowed.
        if leaf_ty.as_ref().map(head_name) != Some(head_name(receiver_ty)) {
            return;
        }
        let mut rebuilt = updated;
        for (base_val, index, base_ty) in chain.iter().rev() {
            rebuilt = self.emit_typed(
                Op::FieldSet {
                    index: *index,
                    ty: head_name(base_ty),
                },
                vec![*base_val, rebuilt],
                vec![],
                base_ty.clone(),
            );
        }
        // The root now denotes the rebuilt aggregate (the rebind
        // `lower_place_assign` performs for a place store).
        self.next_binding_generation += 1;
        let generation = self.next_binding_generation;
        for scope in self.env.iter_mut().rev() {
            if let Some(entry) = scope.get_mut(&root_name) {
                entry.op = Operand::Value(rebuilt);
                entry.generation = generation;
                entry.label = label;
                break;
            }
        }
        self.invalidate_value_facts(&root_name);
        let _ = span;
    }

    fn lower_borrowed_receiver(&mut self, recv: &Expr) -> Result<Typed, Diagnostic> {
        match &recv.kind {
            ExprKind::Path { path, args }
                if args.is_empty()
                    && path.segments.len() == 1
                    && self.lookup(&path.segments[0].name).is_some() =>
            {
                self.use_binding(&path.segments[0].name, recv.span, false)
            }
            ExprKind::Field { recv: base, name } => {
                self.lower_field(base, &name.name, recv.span, true)
            }
            _ => self.lower_expr(recv),
        }
    }

    /// Resolve a field name on a named enum payload. The runtime value is an
    /// enum aggregate, so payload `i` is projected with `Op::Project` (the
    /// tag occupies slot zero). A name shared by several variants is not
    /// guessed: the source must first discriminate the variant.
    fn named_enum_field(&self, ty: &Type, name: &str) -> Option<(String, usize, Type)> {
        let info = self.table.enum_for(ty, &self.module)?;
        let mut matches = info.variant_fields.iter().filter_map(|(variant, fields)| {
            fields
                .iter()
                .position(|(field, _)| field == name)
                .map(|index| (variant, index))
        });
        let (variant, index) = matches.next()?;
        if matches.next().is_some() {
            return None;
        }
        let fields = info
            .variant_fields
            .values()
            .find(|fields| fields.iter().any(|(field, _)| field == name))?;
        let field_ty = &fields.iter().find(|(field, _)| field == name)?.1;
        let subs: BTreeMap<String, TypeArg> = info
            .generics
            .iter()
            .zip(type_args(ty))
            .map(|(name, arg)| (name.clone(), arg.clone()))
            .collect();
        Some((variant.to_string(), index, substitute(field_ty, &subs)))
    }

    /// The type a field read would produce, computed without lowering the
    /// receiver: the declared field type with the receiver's generic arguments
    /// substituted, or a named enum payload field. `None` means the checker
    /// cannot name the field's type here (unknown receiver shape, ambiguous
    /// enum field) — callers must not guess `Copy` from that.
    fn field_result_type(&self, ty: &Type, name: &str) -> Option<Type> {
        if let Some(info) = self.table.struct_for(ty, &self.module) {
            let field = info.fields.iter().find(|(n, _)| n == name)?.1.clone();
            let subs = info
                .generic_arities
                .iter()
                .zip(type_args(ty))
                .map(|(n, a)| (n.clone(), a.clone()))
                .collect();
            return Some(substitute(&field, &subs));
        }
        self.named_enum_field(ty, name).map(|(_, _, t)| t)
    }

    fn lower_field(
        &mut self,
        recv: &Expr,
        name: &str,
        span: Span,
        borrow: bool,
    ) -> Result<Typed, Diagnostic> {
        // Whether reading this field consumes the receiver is decided by the
        // FIELD's type, not the receiver's (DEVIATIONS D-120): a `Copy` field
        // (a scalar, a view, an all-`Copy` aggregate) is copied out and the
        // owner stays live, even when another field owns a `Vec`. Only a field
        // whose type itself owns a value moves — reading it is a partial move,
        // after which the whole owner is spent, exactly as before. An unknown
        // field type keeps the consuming path: reject-only means not guessing.
        let copies_field = self.receiver_type(recv).is_some_and(|ty| {
            !self.table.owns(&ty)
                || self
                    .field_result_type(&ty, name)
                    .is_some_and(|f| !self.table.owns(&f))
        });
        let t = if borrow || copies_field {
            self.lower_borrowed_receiver(recv)?
        } else {
            self.lower_expr(recv)?
        };
        let base = self.materialise(&t);
        let head = head_name(&t.ty);
        let info = self.table.struct_for(&t.ty, &self.module);
        if info.is_none() {
            if let Some((variant, index, field_ty)) = self.named_enum_field(&t.ty, name) {
                let v = self.emit_typed(
                    Op::Project {
                        index: index as u32,
                        variants: 2,
                    },
                    vec![base],
                    vec![LitVal::Sym(variant)],
                    field_ty.clone(),
                );
                self.push_value_range_facts(
                    format!("#field({}, {})", expr_text(recv), name),
                    &field_ty,
                );
                return Ok(Typed {
                    op: Operand::Value(v),
                    ty: field_ty,
                    label: t.label,
                });
            }
        }
        let index = info.and_then(|s| s.fields.iter().position(|(n, _)| n == name));
        if (info.is_some() && index.is_none())
            || (scalar_primitive(&t.ty).is_some() && !self.unknown_type(&t.ty))
        {
            return Err(self.unknown_name(&format!("{head}.{name}"), span));
        }
        let field_ty = info
            .and_then(|s| index.map(|i| (s, &s.fields[i].1)))
            .map(|(s, ty)| {
                let subs = s
                    .generic_arities
                    .iter()
                    .zip(type_args(&t.ty))
                    .map(|(n, a)| (n.clone(), a.clone()))
                    .collect();
                substitute(ty, &subs)
            })
            .unwrap_or_else(|| path_type("?", span));
        let index = index.unwrap_or(0) as u32;
        let v = self.emit_typed(
            Op::Field { index, ty: head },
            vec![base],
            vec![LitVal::Sym(name.to_string())],
            field_ty.clone(),
        );
        self.push_value_range_facts(format!("#field({}, {})", expr_text(recv), name), &field_ty);
        Ok(Typed {
            op: Operand::Value(v),
            ty: field_ty,
            label: t.label,
        })
    }

    /// Strip a borrow mode for a primitive trait operation. Borrow modes are
    /// represented by the same SSA value in Core; they affect checking and the
    /// LIR type, not the scalar payload being compared or cloned.
    fn scalar_value(&self, value: &Typed) -> Typed {
        let mut value = value.clone();
        value.ty = value.ty.strip_mode().clone();
        value
    }

    fn emit_scalar_comparison(
        &mut self,
        pred: lattice_ast::core::CmpPred,
        lhs: ValueId,
        rhs: ValueId,
        ty: &Type,
    ) -> ValueId {
        if is_float(ty) {
            self.emit(
                Op::FCmp {
                    pred,
                    ty: float_of(ty),
                },
                vec![lhs, rhs],
                vec![],
            )
        } else {
            self.emit(Op::Cmp(pred), vec![lhs, rhs], vec![])
        }
    }

    /// `Ord::cmp` is a three-way operation, unlike the Core boolean `Cmp`
    /// opcode. Lower it to the same two comparisons and three `Ordering`
    /// constructors that the surface operators express. This keeps primitive
    /// derived `Ord` implementations executable without inventing a runtime
    /// function named `i64::cmp`.
    fn lower_scalar_cmp(
        &mut self,
        lhs: &Typed,
        rhs: &Typed,
        label: Label,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let lhs = self.scalar_value(lhs);
        let rhs = self.scalar_value(rhs);
        let (lhs, rhs, ty) = self.unify_operands(&lhs, &rhs, span);
        let less = self.new_region("scalar_cmp.less");
        let equality = self.new_region("scalar_cmp.equality");
        let equal = self.new_region("scalar_cmp.equal");
        let greater = self.new_region("scalar_cmp.greater");
        let join = self.new_region("scalar_cmp.join");
        let ordering = path_type("Ordering", span);

        let lt = self.emit_scalar_comparison(lattice_ast::core::CmpPred::Lt, lhs, rhs, &ty);
        let current = self.regions[self.cur].id;
        self.set_term(
            current,
            Terminator::Br {
                cond: lt,
                then_args: vec![],
                then_region: less,
                else_args: vec![],
                else_region: equality,
            },
        );

        self.cur = self.index_of(less);
        let less_value = self.construct_variant("Ordering", "Less", vec![], label, span);
        let less_value = self.materialise(&less_value);
        self.set_term(
            less,
            Terminator::Jmp {
                target: join,
                args: vec![less_value],
            },
        );

        self.cur = self.index_of(equality);
        let eq = self.emit_scalar_comparison(lattice_ast::core::CmpPred::Eq, lhs, rhs, &ty);
        self.set_term(
            equality,
            Terminator::Br {
                cond: eq,
                then_args: vec![],
                then_region: equal,
                else_args: vec![],
                else_region: greater,
            },
        );

        self.cur = self.index_of(equal);
        let equal_value = self.construct_variant("Ordering", "Equal", vec![], label, span);
        let equal_value = self.materialise(&equal_value);
        self.set_term(
            equal,
            Terminator::Jmp {
                target: join,
                args: vec![equal_value],
            },
        );

        self.cur = self.index_of(greater);
        let greater_value = self.construct_variant("Ordering", "Greater", vec![], label, span);
        let greater_value = self.materialise(&greater_value);
        self.set_term(
            greater,
            Terminator::Jmp {
                target: join,
                args: vec![greater_value],
            },
        );

        let join_index = self.index_of(join);
        self.cur = join_index;
        let result = self.fresh_value();
        self.regions[join_index]
            .params
            .push((result, ordering.clone()));
        Ok(Typed {
            op: Operand::Value(result),
            ty: ordering,
            label,
        })
    }

    fn lower_method(
        &mut self,
        recv: &Expr,
        name: &str,
        type_args: &[TypeArg],
        args: &[Expr],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        self.lower_method_inner(recv, name, type_args, args, span, None, None)
    }

    /// Lower a method call, optionally with an already lowered receiver and
    /// an already resolved signature. UFCS uses this entry point so the
    /// receiver expression is evaluated exactly once and is checked against
    /// the concrete impl's `self` parameter rather than against `Self`.
    #[allow(clippy::too_many_arguments)] // UFCS passes both receiver and resolved signature explicitly
    fn lower_method_inner(
        &mut self,
        recv: &Expr,
        name: &str,
        type_args: &[TypeArg],
        args: &[Expr],
        span: Span,
        prelowered: Option<Typed>,
        resolved: Option<FnSignature>,
    ) -> Result<Typed, Diagnostic> {
        match name {
            "par_map" if args.len() == 1 => {
                return self.lower_fixed_par(recv, &args[0], None, false, span);
            }
            "par_reduce" if args.len() == 2 => {
                return self.lower_fixed_par(recv, &args[1], Some(&args[0]), true, span);
            }
            "par_map" | "par_reduce" => {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    "method arity does not match `par_map(f)` or `par_reduce(init, f)`",
                )
                .with_subcode("TYPE_MISMATCH"));
            }
            _ => {}
        }
        let preliminary = resolved.or_else(|| {
            self.receiver_type(recv)
                .and_then(|t| self.method_signature(&t, name))
        });
        // §12.2 `String`: `push_str`/`push`/`clear` take `&mut self` and
        // `is_empty` takes `&self`. They are runtime calls on the same object,
        // so the receiver is borrowed, never consumed: mutating a string must
        // not consume the `own` binding that holds it.
        let string_borrow = matches!(name, "push_str" | "push" | "clear" | "is_empty")
            && self
                .receiver_type(recv)
                .is_some_and(|ty| head_name(&ty) == "String");
        // `Vec::push`/`clear` take `&mut self` and `is_empty` takes `&self` for
        // the same reason: appending to an `own Vec` must not consume it.
        // `get` takes `&self`, `pop`/`push`/`clear` take `&mut self`: none of
        // them consumes the `own Vec` binding, which is still freed once.
        // `VecDeque` is the same object, so it borrows the same way — including
        // the front pair, which is the deque's whole point (D-01.3).
        let vector_borrow = matches!(
            name,
            "push"
                | "clear"
                | "is_empty"
                | "get"
                | "pop"
                | "remove"
                | "push_front"
                | "push_back"
                | "pop_front"
                | "pop_back"
        ) && self
            .receiver_type(recv)
            .is_some_and(|ty| matches!(head_name(&ty).as_str(), "Vec" | "VecDeque"));
        // `StringBuf`/`ByteBuf`/`DynVec` are fixed-capacity objects of the same
        // runtime family as `String`/`Vec`: `clear`/`try_push` take `&mut self`,
        // `is_empty`/`as_str`/`as_bytes`/`as_slice` take `&self`. None of them
        // consumes the `own` binding, which is freed once by `free`.
        let buffer_borrow = matches!(
            name,
            "is_empty"
                | "clear"
                | "try_push"
                | "as_str"
                | "as_bytes"
                | "as_mut_bytes"
                | "as_slice"
                | "get"
                | "get_mut"
        ) && self.receiver_type(recv).is_some_and(|ty| {
            matches!(head_name(&ty).as_str(), "StringBuf" | "ByteBuf" | "DynVec")
        });
        // `Box[T]` (§12.2): `get`/`is_empty` take `&self`, while `take`/`free`
        // consume the `own` binding — that is the whole point of the linear
        // receiver on `take(self) -> T`.
        let box_borrow = matches!(name, "get" | "borrow" | "as_ref" | "is_empty")
            && self
                .receiver_type(recv)
                .is_some_and(|ty| head_name(&ty) == "Box");
        let string_borrow = string_borrow || vector_borrow || buffer_borrow || box_borrow;
        let intrinsic_borrow = matches!(
            name,
            "len" | "is_some" | "is_none" | "as_str" | "as_bytes" | "cmp"
        ) || string_borrow;
        let borrows = preliminary.as_ref().is_some_and(|s| s.borrows_self()) || intrinsic_borrow;
        let r = if let Some(r) = prelowered {
            r
        } else if borrows {
            self.lower_borrowed_receiver(recv)?
        } else {
            self.lower_expr(recv)?
        };
        let head = head_name(&r.ty);
        // `f.call(x)` is the method spelling of the indirect call through a
        // `FnPtr` value (D-93); every other name on a closure stays an
        // unknown-method refusal below, where it was one before.
        if head == "FnPtr" && name == "call" {
            return self.lower_indirect_call(r, recv, args, span);
        }
        if let Some(operation) = derived_operation_for_name(name) {
            if let Some(diagnostic) = crate::derive::instantiated_diagnostic(
                r.ty.strip_mode(),
                &self.generic_names,
                self.table,
                operation,
                span,
            ) {
                return Err(diagnostic);
            }
        }
        let sig = preliminary.or_else(|| self.method_signature(&r.ty, name));
        let primitive_receiver = scalar_primitive(r.ty.strip_mode()).is_some();
        let copy_receiver = self.table.holds(&r.ty, "Copy") && !self.table.is_linear(&r.ty);
        let concrete_signature = sig.as_ref().is_some_and(|signature| {
            let Some(owner) = &signature.owner else {
                return true;
            };
            !self.table.trait_methods.contains_key(owner)
                && self
                    .table
                    .standard_trait(
                        owner,
                        signature.symbol.rsplit("::").next().unwrap_or_default(),
                    )
                    .is_none()
        });
        // `free` is an intrinsic for Copy values and for the pointer/container
        // representations that own a runtime allocation. A nominal struct or
        // enum without a resolved `Free` impl is not such a value: silently
        // treating it as a pointer would pass checking and trap only in the VM.
        let free_intrinsic = name == "free"
            && (copy_receiver
                || matches!(
                    head.as_str(),
                    "String"
                        | "StringBuf"
                        | "ByteBuf"
                        | "Vec"
                        | "VecDeque"
                        | "DynVec"
                        | "Ptr"
                        | "Mmio"
                        | "CStr"
                        | "Str"
                )
                || self.table.foreign.contains_key(&head)
                || self.table.opaque.contains_key(&head));
        let known_intrinsic = free_intrinsic
            || matches!(
                name,
                "len"
                    | "with"
                    | "sqrt"
                    | "abs"
                    | "close"
                    | "drop"
                    | "expose_raw"
                    | "split"
                    | "merge"
                    | "rebuild"
                    | "vec_load"
                    | "vec_store"
                    | "read"
                    | "write"
                    | "add"
                    | "set"
                    | "get"
                    | "is_some"
                    | "is_none"
                    | "as_str"
                    | "as_bytes"
                    | "cmp"
            );
        if sig.is_none()
            && !known_intrinsic
            && !(name == "clone" && copy_receiver)
            && head != "?"
            && (self.table.struct_for_name(&head, &self.module).is_some()
                || self.table.enum_for_name(&head, &self.module).is_some()
                || self.table.foreign.contains_key(&head)
                || self.table.opaque.contains_key(&head)
                || scalar_primitive(&r.ty).is_some()
                || self.generic_bounds.contains_key(&head))
        {
            self.record_standard_nominal(&r.ty);
            return Err(Diagnostic::new(
                ErrorCode::Name,
                span,
                format!("unknown method `{head}::{name}`"),
            )
            .with_subcode("UNKNOWN_NAME"));
        }
        let base = self.materialise(&r);
        let mut ops = vec![base];
        let mut label = r.label;
        let mut actual = Vec::new();
        let mut lowered_args = Vec::new();
        let offset = usize::from(sig.as_ref().is_some_and(|s| s.has_self()));
        for (i, a) in args.iter().enumerate() {
            let formal = sig.as_ref().and_then(|s| {
                self.instantiate(s, type_args, &actual, Some(&r.ty))
                    .1
                    .get(offset + i)
                    .cloned()
                    .flatten()
            });
            if let Some(t) = &formal {
                check_literal_against(t, a)?;
            }
            let t = self.lower_call_argument(a, formal.as_ref())?;
            // A method generic can occur in the first explicit argument (for
            // example `serialize[F: Serializer](&mut F)`).  The first pass
            // cannot know it yet, so instantiate again with this argument's
            // actual type before checking it.  Checking only the stale `F`
            // made every concrete serializer fail with TYPE_MISMATCH.
            let inferred_formal = sig.as_ref().and_then(|signature| {
                let mut with_current = actual.clone();
                with_current.push(t.ty.clone());
                self.instantiate(signature, type_args, &with_current, Some(&r.ty))
                    .1
                    .get(offset + i)
                    .cloned()
                    .flatten()
            });
            if let Some(tformal) = inferred_formal.as_ref().or(formal.as_ref()) {
                if name == "cmp"
                    && scalar_primitive(&r.ty).is_some()
                    && matches!(tformal.kind, TypeKind::Borrow { .. })
                    && scalar_primitive(&t.ty).is_some()
                {
                    self.check_typed(tformal.strip_mode(), &t, a)?;
                } else {
                    self.check_typed(tformal, &t, a)?;
                }
            }
            actual.push(t.ty.clone());
            label = label.join(t.label);
            lowered_args.push(t.clone());
            ops.push(self.materialise(&t));
        }
        if let Some(sig) = &sig {
            let count = sig.params.len().saturating_sub(offset);
            if count != args.len() {
                return Err(Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    format!(
                        "`{head}::{name}` expects {count} argument(s), got {}",
                        args.len()
                    ),
                )
                .with_subcode("TYPE_MISMATCH"));
            }
        }
        // Primitive `Clone`/`Eq`/`Ord` are operations on the value, not calls
        // to a nonexistent primitive runtime symbol. In particular, a derived
        // struct implementation contains `self.field.clone()` and
        // `self.field.eq(&other.field)`; those must lower to a copy and a
        // comparison respectively. Copy aggregates use the same value without
        // consuming their receiver.
        //
        // The owned heap objects are the exception: a `&String`/`&Vec` receiver
        // is itself `Copy`, but copying the borrow is not cloning the pointee —
        // it would alias the allocation. Those heads fall through to their
        // intrinsic deep-copy (`__lat_str_clone`/`__lat_vec_clone`) below.
        if name == "clone"
            && args.is_empty()
            && !matches!(head.as_str(), "String" | "Vec" | "VecDeque")
            && (primitive_receiver || (copy_receiver && !concrete_signature))
        {
            let ret = sig
                .as_ref()
                .map(|s| self.instantiate(s, type_args, &actual, Some(&r.ty)).0)
                .unwrap_or_else(|| r.ty.strip_mode().clone());
            let mut cloned = r.clone();
            cloned.ty = ret;
            return Ok(cloned);
        }
        if primitive_receiver && matches!(name, "eq" | "cmp") && lowered_args.len() == 1 {
            if name == "eq" {
                let lhs = self.scalar_value(&r);
                let rhs = self.scalar_value(&lowered_args[0]);
                let (lhs, rhs, ty) = self.unify_operands(&lhs, &rhs, span);
                let value =
                    self.emit_scalar_comparison(lattice_ast::core::CmpPred::Eq, lhs, rhs, &ty);
                return Ok(Typed {
                    op: Operand::Value(value),
                    ty: path_type("bool", span),
                    label,
                });
            }
            let result = self.lower_scalar_cmp(&r, &lowered_args[0], label, span)?;
            if let Operand::Value(value) = result.op.clone() {
                self.comparison_sources
                    .insert(value, (recv.clone(), args[0].clone()));
            }
            return Ok(result);
        }
        if let Some(sig) = &sig {
            // `free` is an intrinsic for pointers/containers, but a user or
            // derived `Free` impl is an ordinary statically dispatched method.
            // Keeping the intrinsic unconditional here made `h.free()` try to
            // free the aggregate itself instead of running `H::free`.
            let custom_free = name == "free" && !free_intrinsic;
            // `close` is intrinsic for the pointer containers (`String`,
            // `Vec`, buffers — answered by their lowers below), but a
            // nominal type's own `close` (a buffered writer flushing then
            // freeing its inner) is an ordinary method: dispatching it to
            // the intrinsic emitted a bare `Free` of the aggregate, which
            // traps on the VM and mistypes in native code.
            let custom_close =
                name == "close" && self.table.struct_for_name(&head, &self.module).is_some();
            if !matches!(name, "free" | "close" | "drop") || custom_free || custom_close {
                let (ret, instantiated) = self.instantiate(sig, type_args, &actual, Some(&r.ty));
                // A trait method reached through a type parameter is not a
                // runtime symbol: the trait declares a signature, and the body
                // that will run belongs to whatever type the parameter becomes.
                // Emitting `Peek::peek` here made a generic function compile and
                // then die in the VM (`no such function Peek::peek`). The call
                // is emitted on the *parameter* instead (`T::peek`), so
                // monomorphisation rewrites it to the instance's `P::peek` by the
                // same substitution that already closes `T::default` (D-80).
                let parameter_receiver = self.generic_bounds.contains_key(&head)
                    && sig.owner.as_ref().is_some_and(|owner| {
                        self.table.trait_methods.contains_key(owner)
                            || self.table.standard_trait(owner, name).is_some()
                    });
                let target = if parameter_receiver || sig.symbol.starts_with("core::") {
                    format!("{head}::{name}")
                } else {
                    sig.symbol.clone()
                };
                // The trait's own `Self` is the parameter here, so a signature
                // that mentions it must be read as mentioning `T` — otherwise a
                // `-> Self` method would carry an uninstantiable return type into
                // the instance.
                let receiver_param = r.ty.strip_mode().clone();
                let self_substitute = |ty: &Type| -> Type {
                    if parameter_receiver {
                        substitute_self_with(ty, &receiver_param)
                    } else {
                        ty.clone()
                    }
                };
                let call_params: Vec<Type> = sig
                    .params
                    .iter()
                    .zip(instantiated)
                    .filter(|(p, _)| !matches!(p.kind, ParamKind::AttrOnly(_)))
                    .map(|(_, ty)| ty.unwrap_or_else(|| path_type("?", span)))
                    .map(|ty| self_substitute(&ty))
                    .collect();
                let ret = self_substitute(&ret);
                let generic_args = self.generic_substitutions(sig, type_args, &actual, Some(&r.ty));
                let v = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin(target),
                        nargs: ops.len() as u32,
                    },
                    ops,
                    vec![],
                );
                self.annotate_call(v, call_params, vec![ret.clone()], generic_args);
                // A `&mut` method on a field projection mutates a copy of
                // the aggregate: store the receiver the call's writebacks
                // updated back into its place (see
                // `store_back_borrowed_receiver`).
                if borrows {
                    let mut_self = match sig.params.first().map(|p| &p.kind) {
                        Some(ParamKind::SelfRef { mutable: true }) => true,
                        Some(ParamKind::Named { name, ty, .. }) => {
                            name.name == "self"
                                && matches!(&ty.kind, TypeKind::Borrow { mutable: true, .. })
                        }
                        _ => false,
                    };
                    if mut_self {
                        self.store_back_borrowed_receiver(recv, base, &r.ty, label, span);
                    }
                }
                return Ok(Typed {
                    op: Operand::Value(v),
                    ty: ret,
                    label,
                });
            }
        }
        if let Some(string) = self.lower_string_method(name, &r.ty, &ops, span)? {
            return Ok(string);
        }
        if let Some(vector) = self.lower_vec_method(name, &r.ty, &ops, span)? {
            return Ok(vector);
        }
        if let Some(boxed) = self.lower_box_method(name, &r.ty, &ops, span)? {
            return Ok(boxed);
        }
        if let Some(buffer) = self.lower_buffer_method(name, &r.ty, recv, &ops, span)? {
            return Ok(buffer);
        }
        match name {
            "len" => {
                // §11.1 L5: `len(x)` where `x : &Arr[T, const n]` folds to the
                // constant `n : u64` at lowering — no field read, no parameter.
                // A slice/`Vec` length uses `Op::Len`; a fixed buffer length
                // is the runtime `u64` header described above, the other half
                // of L5.
                let head = head_name(&r.ty);
                let folded = match head.as_str() {
                    "Arr" | "Bytes" => bound_of(&r.ty).and_then(|e| e.as_constant()),
                    _ => None,
                };
                if let Some(n) = folded {
                    Ok(Typed {
                        op: Operand::Lit(LitVal::Int(n)),
                        ty: path_type("u64", span),
                        label,
                    })
                } else if matches!(head.as_str(), "StringBuf" | "ByteBuf" | "DynVec") {
                    // L5: a dynamic buffer length is the stored `u64` header,
                    // not the allocator's capacity (or its allocation length).
                    let index = self.const_operand(0, path_type("u64", span));
                    let v = self.emit_typed(
                        Op::Read { ty: "u64".into() },
                        vec![base, index],
                        Vec::new(),
                        path_type("u64", span),
                    );
                    Ok(Typed {
                        op: Operand::Value(v),
                        ty: path_type("u64", span),
                        label,
                    })
                } else {
                    // A view carries its own live count, so `Op::Len` reads the
                    // view's value — no side table and no refusal for a view
                    // that came from elsewhere (D-01.4).
                    let v = self.emit(Op::Len, vec![base], vec![]);
                    Ok(Typed {
                        op: Operand::Value(v),
                        ty: path_type("u64", span),
                        label,
                    })
                }
            }
            "with" => {
                let elem_ty = elem_of(&r.ty).unwrap_or_else(|| path_type("?", span));
                let v = self.emit_typed(
                    Op::Write {
                        ty: type_key(&elem_ty),
                    },
                    ops,
                    vec![],
                    r.ty.clone(),
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: r.ty.clone(),
                    label,
                })
            }
            "sqrt" => {
                let v = self.emit(Op::FSqrt(float_of(&r.ty)), vec![base], vec![]);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: r.ty,
                    label,
                })
            }
            "abs" => {
                let v = self.emit(Op::FAbs(float_of(&r.ty)), vec![base], vec![]);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: r.ty,
                    label,
                })
            }
            "is_some" | "is_none" => {
                let tag = self.emit(
                    Op::Field {
                        index: 0,
                        ty: "variant".into(),
                    },
                    vec![base],
                    vec![],
                );
                let sym = self.sym_operand(if name == "is_some" { "Some" } else { "None" }, span);
                let v = self.emit(
                    Op::Cmp(lattice_ast::core::CmpPred::Eq),
                    vec![tag, sym],
                    vec![],
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("bool", span),
                    label,
                })
            }
            // The receiver *is* the string for `String`, `&str` and the path
            // types: their bytes start at the pointer and the runtime header
            // sits in front of them. A buffer has no such header — its length is
            // its own eight-byte prefix — so a view of it is `SliceAt` from that
            // prefix. Declared `&str`, so the value itself says it is text
            // (DEVIATIONS D-01.4/D-01.5).
            "as_str" if head.as_str() == "StringBuf" => {
                if ops.len() != 1 {
                    return Err(Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "`as_str` takes no arguments",
                    )
                    .with_subcode("TYPE_MISMATCH"));
                }
                let header = self.const_operand(0, path_type("u64", span));
                let length = self.emit_typed(
                    Op::Read { ty: "u64".into() },
                    vec![ops[0], header],
                    Vec::new(),
                    path_type("u64", span),
                );
                let first =
                    self.const_operand(i128::from(buffer_data_offset(1)), path_type("u64", span));
                let view_ty = borrowed_type(path_type("str", span), span);
                let data = self.emit_typed(
                    Op::SliceAt { ty: "u8".into() },
                    vec![ops[0], first, length],
                    Vec::new(),
                    view_ty.clone(),
                );
                Ok(Typed {
                    op: Operand::Value(data),
                    ty: view_ty,
                    label: Label::Public,
                })
            }
            // Bytes are not text: a `ByteBuf` view says `&[u8]`, and calling
            // it a string would be the substitution this ABI exists to
            // prevent. A vector is not text either, and has `as_slice`.
            "as_str" if matches!(head.as_str(), "ByteBuf" | "DynVec") => Err(Diagnostic::new(
                ErrorCode::Type,
                span,
                format!(
                    "`{head}::as_str` is not a string: the view that carries a length \
                         exists now, and its kind is part of the type — a byte buffer is \
                         `&[u8]` (`as_bytes`) and a vector is `&[T]` (`as_slice`) \
                         (DEVIATIONS D-01.5)"
                ),
            )
            .with_subcode("TYPE_MISMATCH")),
            "as_str" => Ok(Typed {
                op: Operand::Value(base),
                ty: borrowed_type(path_type("str", span), span),
                label,
            }),
            "cmp" => {
                let v = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin(format!("{head}::{name}")),
                        nargs: ops.len() as u32,
                    },
                    ops,
                    vec![],
                );
                self.annotate_method_call(v, &r.ty, &actual, path_type("Ordering", span));
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("Ordering", span),
                    label,
                })
            }
            "set" => {
                // `set` is the mutable spelling of the same consuming array
                // update as `with`; it is a typed Write, never a call to an
                // undeclared `Arr::set` symbol (L3/L4).
                let elem_ty = elem_of(&r.ty).unwrap_or_else(|| path_type("?", span));
                let v = self.emit_typed(
                    Op::Write {
                        ty: type_key(&elem_ty),
                    },
                    ops,
                    vec![],
                    r.ty.clone(),
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: r.ty,
                    label,
                })
            }
            "get" => {
                let result_ty = elem_of(&r.ty).unwrap_or_else(|| path_type("?", span));
                let v = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin(format!("{head}::{name}")),
                        nargs: ops.len() as u32,
                    },
                    ops,
                    vec![],
                );
                self.annotate_method_call(v, &r.ty, &actual, result_ty.clone());
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: result_ty,
                    label,
                })
            }
            "free" | "close" | "drop" => {
                // Copy fields have no resource to release. This also lets the
                // generated fieldwise `Free` impl call `free()` uniformly on
                // every field without manufacturing a pointer free for a
                // scalar or Copy aggregate.
                if copy_receiver {
                    return Ok(Typed::unit(span));
                }
                self.emit_void(Op::Free, vec![base], vec![]);
                Ok(Typed::unit(span))
            }
            // §7.1 raw-memory surface. These calls move bytes through a region
            // the checker cannot see, and the lowering has no model for that:
            // it used to emit `Op::Ghost`, a named no-op, and type the result
            // as `Region`. A program could then claim §7.1, get a certificate,
            // and compute nothing it says. A surface that parses and does
            // nothing is worse than a missing one, so it is refused until the
            // real operations exist (D-87, DIRECTION §10.5).
            "expose_raw" | "split" | "merge" | "rebuild" | "vec_load" | "vec_store" => {
                Err(Diagnostic::new(
                    ErrorCode::RawEscape,
                    span,
                    format!(
                        "`{name}` is §7.1 raw-memory surface and this build has no semantics for \
                         it (D-87): nothing is emitted for the call, so a program that used it \
                         would claim §7.1 without touching memory. Remove the call and reach the \
                         bytes through an `extern \"C\"` bind or a stdlib type"
                    ),
                )
                .with_subcode("RAW_ESCAPE"))
            }
            _ => {
                // Nothing above answered, and the earlier guard only covers
                // nominal and scalar receivers. A builtin container's method
                // set is closed: the front end, the runtime and the LLVM
                // emitter know the same names, so a name none of them answers
                // became `Builtin("Vec::nonsense")` — a symbol no backend
                // defines, typed `?`, accepted by `check` and fatal only at run
                // time (1.1). Refuse it where the name is still a name.
                if head == "FnPtr" {
                    // `f.call(x)` used to become `Builtin("FnPtr::call")` — the
                    // same phantom-symbol class as 1.1, on a head that has no
                    // methods at all.
                    return Err(fnptr_unexecuted(
                        span,
                        &format!("`{name}` on a closure value"),
                    ));
                }
                if builtin_container_head(&head) {
                    // `Vec::as_slice` was the case that made this a bug rather
                    // than a typo: `check` accepted it and both executors
                    // failed with `no such function` (D-99). The refusal points
                    // at the value that does have the method.
                    let hint = if head == "Vec" && name == "as_slice" {
                        ": `Vec[T]` has no slice view — use `DynVec[T, cap]::as_slice` \
                         or index the `Vec`"
                    } else {
                        ""
                    };
                    return Err(Diagnostic::new(
                        ErrorCode::Name,
                        span,
                        format!("unknown method `{head}::{name}`{hint}"),
                    )
                    .with_subcode("UNKNOWN_NAME"));
                }
                let result_ty = if matches!(name, "read" | "write" | "add") {
                    path_type(name, span)
                } else {
                    path_type("?", span)
                };
                let v = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin(format!("{head}::{name}")),
                        nargs: ops.len() as u32,
                    },
                    ops,
                    vec![],
                );
                self.annotate_method_call(v, &r.ty, &actual, result_ty.clone());
                if borrows {
                    self.store_back_borrowed_receiver(recv, base, &r.ty, label, span);
                }
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: result_ty,
                    label,
                })
            }
        }
    }

    fn lower_index(
        &mut self,
        recv: &Expr,
        index: &Expr,
        range_end: &Option<Option<Box<Expr>>>,
        ty_arg: &Option<Type>,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        // A neighbour read of the enclosing step's source is rewritten
        // with the field's edge policy before the ordinary path sees it
        // (`docs/SIMULATION.md` §4.3); everything else falls through.
        if let Some(t) = self.try_step_read(recv, index, range_end, span)? {
            return Ok(t);
        }
        match self.lower_index_parts(recv, None, index, range_end, ty_arg, span)? {
            IndexPlace::Slice(t) => Ok(t),
            IndexPlace::Element {
                base,
                index,
                elem_ty,
                label,
                vec,
            } => {
                if vec {
                    // A vector's elements are the runtime's, not the handle's:
                    // `xs[i]` asks the same builtin `Vec::get` answers with, so
                    // the trap for a hand-written out-of-range index is the same
                    // one and the two executors read the same element.
                    let v = self.emit(
                        Op::Call {
                            target: CallTarget::Builtin("__lat_vec_at".to_string()),
                            nargs: 2,
                        },
                        vec![base, index],
                        vec![],
                    );
                    self.annotate_call(v, vec![], vec![elem_ty.clone()], BTreeMap::new());
                    return Ok(Typed {
                        op: Operand::Value(v),
                        ty: elem_ty,
                        label,
                    });
                }
                let v = self.emit_typed(
                    Op::Read {
                        ty: type_key(&elem_ty),
                    },
                    vec![base, index],
                    vec![],
                    elem_ty.clone(),
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: elem_ty,
                    label,
                })
            }
        }
    }

    /// The receiver, index operand and element type of `xs[i]`, with the §3.3
    /// index obligations already discharged.
    ///
    /// A place store (§3.4 `p[i] = e`) needs exactly these pieces and must not
    /// read the element it is about to replace, nor evaluate the index twice,
    /// so the shared prologue lives here and `lower_index` adds the read.
    /// `pre_lowered` lets a place walk hand in the receiver it has already
    /// lowered.
    #[allow(clippy::too_many_arguments)] // mirrors `lower_index`, which the place walk reuses
    fn lower_index_parts(
        &mut self,
        recv: &Expr,
        pre_lowered: Option<Typed>,
        index: &Expr,
        range_end: &Option<Option<Box<Expr>>>,
        ty_arg: &Option<Type>,
        span: Span,
    ) -> Result<IndexPlace, Diagnostic> {
        // Indexing *reads through a borrow* (§4.3): `arr[i]` does not consume
        // an `own` array, so `let arr = arr.with(i, v)` is legal after reading
        // elements of the old one. Moving an element out of an array of owned
        // values is not modelled here (see DEVIATIONS D-28).
        let r = match pre_lowered {
            Some(t) => t,
            None => self.lower_borrowed_receiver(recv)?,
        };
        let base = self.materialise(&r);
        // An index is an index/length context, not a use of the array's
        // element type or of the function's return type. In particular, the
        // outer `-> u8` must not turn the literal in `xs[1]` into an i8 SSA
        // value that LLVM then uses in an i64 address calculation.
        let old_expected = self.expected.clone();
        self.expected = Some(path_type("u64", span));
        let idx_result = self.lower_borrowed_receiver(index);
        self.expected = old_expected;
        let idx = idx_result?;
        let idx_op = self.materialise(&idx);
        self.push_field_index_facts(index);
        // The element type comes from the *array*, seen through `own` and `&`:
        // `arr[i]` on an `own Arr[u64, 2]` used to fall through to `u8`, which
        // made the backend load one byte per element and mismatch the result
        // type (D-29). Indexing never looks at the wrapper, only at the shape.
        let elem_ty = ty_arg
            .clone()
            .or_else(|| elem_of(&r.ty))
            .unwrap_or_else(|| path_type("u8", span));
        // Length: from `Arr[T, n]` when known, else the `.len()` ghost variable.
        // Use the source expression for the upper bound whenever it has a
        // linear form; `#v<id>` would disconnect it from `requires` and from
        // the binding facts introduced for a slice.
        let len_lin =
            bound_of(&r.ty).unwrap_or_else(|| LinExpr::var(format!("#len({})", expr_text(recv))));
        if let Some(end) = range_end {
            // slice view `xs[lo..hi]`: 0 <= lo <= hi <= len(xs).
            let (hi, hi_lin) = match end {
                Some(e) => {
                    let hi_lin = lin_of(e);
                    let t = self.lower_expr(e)?;
                    (self.materialise(&t), hi_lin)
                }
                None => (
                    self.emit(Op::Len, vec![base], vec![]),
                    Some(len_lin.clone()),
                ),
            };
            // The view's base is the receiver as-is only when its elements
            // live at the handle (`Arr[T, n]`, `&[T]`, `&str`); the header
            // containers keep theirs elsewhere, and a view from the handle
            // read the header words instead of the elements (D-123).
            // `slice_operands` picks the base by receiver kind — and, for
            // the inline buffers, shifts both bounds past the header.
            let (base, idx_op, hi) = self.slice_operands(&r.ty, base, idx_op, hi, span)?;
            // The view *is* the base pointer (erasure keeps the identity), so
            // the expression has a value: passing `&xs[lo..hi]` to a callee must
            // hand over that pointer, not `unit` (DEVIATIONS D-82).
            let slice_ty = Type::new(TypeKind::Slice(Box::new(elem_ty.clone())), span);
            let view = self.emit_typed(
                Op::SliceView,
                vec![base, idx_op, hi],
                vec![],
                slice_ty.clone(),
            );
            let lo = lin_of_expr(recv, index);
            if let Some(lo) = lo {
                let g = self.make_goal(
                    lo.clone().neg(),
                    &[],
                    "slice start is non-negative".to_string(),
                );
                self.obligation(ObligationKind::Index, g, span, "lia", None);
                if let Some(hi_lin) = hi_lin.clone() {
                    let g = self.make_goal(
                        lo.clone().sub(&hi_lin),
                        &[],
                        "slice start <= slice end".to_string(),
                    );
                    self.obligation(ObligationKind::Index, g, span, "lia", None);
                }
            }
            if let Some(hi_lin) = hi_lin {
                let g = self.make_goal(
                    hi_lin.sub(&len_lin),
                    &[],
                    "slice bounds within the array".to_string(),
                );
                self.obligation(ObligationKind::Index, g, span, "lia", None);
            }
            return Ok(IndexPlace::Slice(Typed {
                op: Operand::Value(view),
                ty: slice_ty,
                label: r.label,
            }));
        }
        // Obligation: index in bounds (`i < len`), plus `0 <= i` when the type
        // of the index is a plain unsigned scalar.
        let idx_lin =
            lin_of_expr(recv, index).unwrap_or_else(|| LinExpr::var(format!("#v{idx_op}")));
        let before = self.regions[self.cur].instrs.len();
        let conn = self.regions[self.cur].id;
        let nonnegative = self.make_goal(
            idx_lin.clone().neg(),
            &[],
            format!("index into {} is non-negative", expr_text(recv)),
        );
        self.obligation(
            ObligationKind::Index,
            nonnegative,
            span,
            "lia",
            Some(CertSite {
                region: conn,
                instr: before,
            }),
        );
        let g = self.make_goal(
            idx_lin.clone().sub(&len_lin).add(&LinExpr::constant(1)),
            &[],
            format!("index into {}", expr_text(recv)),
        );
        self.obligation(
            ObligationKind::Index,
            g,
            span,
            "lia",
            Some(CertSite {
                region: conn,
                instr: before,
            }),
        );
        Ok(IndexPlace::Element {
            base,
            index: idx_op,
            vec: vec_element(&r.ty).is_some(),
            elem_ty,
            label: r.label,
        })
    }

    /// The `(base, lo, hi)` a slice view is taken over, by receiver kind
    /// (D-123). `Arr[T, n]`, `&[T]` and `&str` receivers keep the handle:
    /// their elements live where it points. A `Vec[T]`'s elements live in
    /// the block its header points at (`__lat_vec_data`); a `String`'s in
    /// its byte block (the `as_str` view, then the sub-range); the fixed
    /// buffers' inline after the padded length header, so both bounds
    /// shift by the header measured in elements — the same shift
    /// `as_bytes`/`as_slice` spell with `SliceAt`.
    fn slice_operands(
        &mut self,
        receiver_ty: &Type,
        base: ValueId,
        lo: ValueId,
        hi: ValueId,
        span: Span,
    ) -> Result<(ValueId, ValueId, ValueId), Diagnostic> {
        if let Some(element) = vec_element(receiver_ty) {
            let data = self.emit(
                Op::Call {
                    target: CallTarget::Builtin("__lat_vec_data".to_string()),
                    nargs: 1,
                },
                vec![base],
                vec![],
            );
            let ret = Type::new(
                TypeKind::Borrow {
                    lifetime: None,
                    mutable: false,
                    inner: Box::new(element),
                },
                span,
            );
            self.annotate_call(data, vec![], vec![ret], BTreeMap::new());
            return Ok((data, lo, hi));
        }
        match head_name(receiver_ty).as_str() {
            "String" => {
                let view = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin("__lat_str_as_str".to_string()),
                        nargs: 1,
                    },
                    vec![base],
                    vec![],
                );
                self.annotate_call(
                    view,
                    vec![],
                    vec![borrowed_type(path_type("str", span), span)],
                    BTreeMap::new(),
                );
                Ok((view, lo, hi))
            }
            "ByteBuf" | "StringBuf" => {
                let shift = buffer_data_offset(1);
                Ok((
                    base,
                    self.shift_bound(lo, shift, span),
                    self.shift_bound(hi, shift, span),
                ))
            }
            "DynVec" => {
                let element = dynvec_element(receiver_ty).ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "a slice of `DynVec[T, cap]` needs its element type",
                    )
                    .with_subcode("TYPE_MISMATCH")
                })?;
                let stride = dynvec_stride(&element).ok_or_else(|| {
                    Diagnostic::new(
                        ErrorCode::Erasure,
                        span,
                        format!(
                            "a slice of `DynVec[{}]` needs the element's byte stride, and \
                             lowering computes one only for scalars (DEVIATIONS D-01.4)",
                            element.describe()
                        ),
                    )
                    .with_subcode("BUFFER_CAPACITY")
                })?;
                let shift = buffer_data_offset(stride) / stride;
                Ok((
                    base,
                    self.shift_bound(lo, shift, span),
                    self.shift_bound(hi, shift, span),
                ))
            }
            _ => Ok((base, lo, hi)),
        }
    }

    /// `bound + shift` — the header shift a buffer slice's bounds carry
    /// (see `slice_operands`).
    fn shift_bound(&mut self, bound: ValueId, shift: u32, span: Span) -> ValueId {
        let by = self.const_operand(i128::from(shift), path_type("u64", span));
        self.emit(
            Op::Arith {
                kind: ArithKind::Add,
                ty: PrimTy::U64,
                mode: ArithMode::Wrap,
            },
            vec![bound, by],
            vec![],
        )
    }

    fn lower_if(
        &mut self,
        cond: &Expr,
        then_block: &Block,
        else_block: Option<&Expr>,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let c = self.lower_expr(cond)?;
        self.check_typed(&path_type("bool", span), &c, cond)?;
        let cval = self.materialise(&c);
        let then_r = self.new_region("if.then");
        let else_r = self.new_region("if.else");
        let join = self.new_region("if.join");
        let cur = self.regions[self.cur].id;
        self.set_term(
            cur,
            Terminator::Br {
                cond: cval,
                then_args: vec![],
                then_region: then_r,
                else_args: vec![],
                else_region: else_r,
            },
        );
        let saved_hyps = self.hyps.clone();
        let saved_ranges = self.ranges.clone();
        let saved_contract_defs = self.contract_defs.clone();
        let saved_quantified_requires = self.quantified_requires.clone();
        let saved_entry_ghost = self.entry_ghost.clone();
        // Branch-local binding state: a consume inside one arm must not leak
        // into its sibling (`if i == j { arr } else { … arr … }` used to report
        // `arr` as already consumed in the else arm).
        let saved_env = self.env.clone();
        // then-branch
        self.hyps.assign(saved_hyps.clone());
        self.contract_defs = saved_contract_defs.clone();
        self.quantified_requires = saved_quantified_requires.clone();
        if let Some(cs) = constraints_of(cond, true) {
            self.hyps.extend(cs);
        }
        self.cur = self.index_of(then_r);
        self.capture_region_context(then_r);
        let mut t = self.lower_block(then_block)?;
        self.materialise_arm_literals(&saved_env);
        // The nested block can move control to its own join. The outer edge
        // must leave from that region, not overwrite the nested terminator.
        let then_end = self.regions[self.cur].id;
        let literal_cond = match &cond.kind {
            ExprKind::Lit(Lit::Bool(value)) => Some(*value),
            _ => None,
        };
        let then_open = matches!(self.regions[self.cur].term, Terminator::Unreachable)
            && !matches!(t.ty.kind, TypeKind::Never)
            && literal_cond != Some(false);
        let then_env = self.env.clone();
        let then_ctx = Some((
            self.hyps.clone(),
            self.ranges.clone(),
            self.contract_defs.clone(),
            self.quantified_requires.clone(),
        ));
        // else-branch
        self.env = saved_env.clone();
        self.hyps.assign(saved_hyps.clone());
        self.contract_defs = saved_contract_defs.clone();
        self.quantified_requires = saved_quantified_requires.clone();
        if let Some(cs) = constraints_of(cond, false) {
            self.hyps.extend(cs);
        }
        self.cur = self.index_of(else_r);
        self.capture_region_context(else_r);
        let inferred = if self.expected.as_ref().is_none_or(|t| head_name(t) == "?")
            && (is_unsuffixed_literal(&then_block.tail) || matches!(t.ty.kind, TypeKind::Never))
        {
            None
        } else {
            Some(t.ty.clone())
        };
        let e = match else_block {
            Some(Expr {
                kind: ExprKind::Block(b),
                ..
            }) => {
                let old = self.expected.clone();
                if self.expected.as_ref().is_none_or(|t| head_name(t) == "?") {
                    self.expected = inferred.clone();
                }
                let r = self.lower_block(b);
                self.expected = old;
                r?
            }
            Some(other) => self.lower_expr_expected(other, inferred.as_ref())?,
            None => Typed::unit(span),
        };
        if is_unsuffixed_literal(&then_block.tail)
            && !matches!(e.ty.kind, TypeKind::Never | TypeKind::Unit)
            && self.expected.as_ref().is_none_or(|ty| head_name(ty) == "?")
        {
            match t.op {
                Operand::Lit(LitVal::Int(n)) => {
                    if is_float(&e.ty) {
                        t.op = Operand::Lit(LitVal::Float(n as f64));
                    }
                    t.ty = e.ty.clone();
                }
                Operand::Lit(LitVal::Float(_)) if is_float(&e.ty) => t.ty = e.ty.clone(),
                _ => {}
            }
        }
        self.materialise_arm_literals(&saved_env);
        let else_end = self.regions[self.cur].id;
        let else_open = matches!(self.regions[self.cur].term, Terminator::Unreachable)
            && !matches!(e.ty.kind, TypeKind::Never)
            && literal_cond != Some(true);
        let missing_else_value =
            else_block.is_none() && then_open && !matches!(t.ty.kind, TypeKind::Unit);
        if missing_else_value {
            self.diags.push(
                Diagnostic::new(
                    ErrorCode::Type,
                    then_block.span,
                    format!(
                        "an `if` without `else` must have type `()`, not `{}`",
                        type_key(&t.ty)
                    ),
                )
                .with_subcode("TYPE_MISMATCH"),
            );
        }
        let else_v = if else_open && !missing_else_value {
            Some(self.materialise(&e))
        } else {
            None
        };
        let then_v = if then_open && !missing_else_value {
            self.cur = self.index_of(then_end);
            let v = self.materialise(&t);
            self.cur = self.index_of(else_end);
            Some(v)
        } else {
            None
        };
        let then_val = Some(t);
        let else_val = Some(e);
        let else_env = self.env.clone();
        let else_ctx = Some((
            self.hyps.clone(),
            self.ranges.clone(),
            self.contract_defs.clone(),
            self.quantified_requires.clone(),
        ));
        self.env = merge_branch_envs(
            &saved_env,
            &[(then_open, then_env.clone()), (else_open, else_env.clone())],
        );
        // A join may assume only facts that hold on every continuing arm.
        // In particular, do not restore the entry hypotheses after one arm
        // assigned a binding: that would resurrect the old value.  With one
        // continuing arm, its context (including the branch condition) is
        // sufficient; with two, intersect them conservatively.
        let mut contexts = Vec::new();
        if then_open {
            if let Some(ctx) = then_ctx {
                contexts.push(ctx);
            }
        }
        if else_open {
            if let Some(ctx) = else_ctx {
                contexts.push(ctx);
            }
        }
        self.preserve_entry_facts_for_join(
            &saved_hyps,
            &saved_ranges,
            &saved_quantified_requires,
            &saved_entry_ghost,
            &mut contexts,
        );
        match contexts.len() {
            0 => {
                self.hyps.assign(saved_hyps);
                self.ranges = saved_ranges;
                self.contract_defs = saved_contract_defs;
                self.quantified_requires = saved_quantified_requires;
            }
            1 => {
                self.hyps.assign(contexts[0].0.clone());
                self.ranges = contexts[0].1.clone();
                self.contract_defs = contexts[0].2.clone();
                self.quantified_requires = contexts[0].3.clone();
                if then_open != else_open {
                    if let Some(cs) = constraints_of(cond, then_open) {
                        self.hyps.extend(cs);
                    }
                }
            }
            _ => {
                let first = &contexts[0];
                self.hyps = first
                    .0
                    .iter()
                    .filter(|h| contexts[1..].iter().all(|ctx| ctx.0.contains(h)))
                    .cloned()
                    .collect();
                self.ranges = first
                    .1
                    .iter()
                    .filter(|(key, range)| {
                        contexts[1..]
                            .iter()
                            .all(|ctx| ctx.1.get(*key) == Some(range))
                    })
                    .map(|(key, range)| (key.clone(), range.clone()))
                    .collect();
                let defs: Vec<_> = contexts.iter().map(|ctx| ctx.2.clone()).collect();
                self.contract_defs = intersect_contract_defs(&defs);
                let quantified: Vec<_> = contexts.iter().map(|ctx| ctx.3.clone()).collect();
                self.quantified_requires = intersect_exprs(&quantified);
            }
        }
        self.cur = self.index_of(join);
        let (ty, label) = match (then_open, else_open, &then_val, &else_val) {
            (true, true, Some(a), Some(b)) if missing_else_value => {
                (Type::unit(span), a.label.join(b.label))
            }
            (true, true, Some(a), Some(b)) => {
                if else_block.is_some() && !self.types_match(&a.ty, &b.ty) {
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Type,
                            else_block.map(|e| e.span).unwrap_or(span),
                            format!(
                                "if branches have different types: `{}` and `{}`",
                                type_key(&a.ty),
                                type_key(&b.ty)
                            ),
                        )
                        .with_subcode("TYPE_MISMATCH"),
                    );
                }
                (merge_type(&a.ty, &b.ty, span), a.label.join(b.label))
            }
            (true, false, Some(a), _) => (a.ty.clone(), a.label),
            (false, true, _, Some(b)) => (b.ty.clone(), b.label),
            (false, false, _, _) => (Type::new(TypeKind::Never, span), Label::Public),
            _ => (Type::unit(span), Label::Public),
        };
        let mut then_args: Vec<ValueId> = Vec::new();
        let mut else_args: Vec<ValueId> = Vec::new();
        let mut params: Vec<(ValueId, Type)> = Vec::new();
        let mut op = Operand::Lit(LitVal::Unit);
        // The `if`'s own value: one join parameter, fed by whichever arms fall
        // through (one arm alone when the other `return`s or traps).
        match (then_v, else_v) {
            (Some(a), Some(b)) => {
                let pv = self.fresh_value();
                params.push((pv, ty.clone()));
                then_args.push(a);
                else_args.push(b);
                op = Operand::Value(pv);
            }
            (Some(a), None) => {
                let pv = self.fresh_value();
                params.push((pv, ty.clone()));
                then_args.push(a);
                op = Operand::Value(pv);
            }
            (None, Some(b)) => {
                let pv = self.fresh_value();
                params.push((pv, ty.clone()));
                else_args.push(b);
                op = Operand::Value(pv);
            }
            (None, None) => {}
        }
        // Variables the arms disagree about become join parameters as well.
        //
        // Without this an assignment inside an arm died at the join: the merged
        // environment kept the *old* binding, so `for i in 0..n with (acc = 0) {
        // if i % 2 == 0 { acc = acc + i; } }` re-entered the loop head with the
        // pre-branch `acc` and returned 0 for any input. The join parameter is a
        // phi: each arm passes the value it bound.
        // A literal is a value too.  `let mut n = 0; if c { n = n + 1; }` leaves
        // one arm at the constant `0` and the other at an arithmetic value, so
        // the join still has to choose between them: comparing only SSA values
        // skipped the literal arm, the merged environment kept the pre-branch
        // binding, and the read after the `if` returned the stale constant under
        // a fresh ghost id (D-64).  Each arm now materialises its own operand in
        // its own region, so both edges pass a value to the parameter.
        let mut merged_bindings: Vec<(String, Type, Bind, Bind)> = Vec::new();
        for (i, scope) in saved_env.iter().enumerate() {
            for (name, bind) in scope {
                let arm = |env: &Vec<BTreeMap<String, Bind>>| {
                    env.get(i).and_then(|s| s.get(name)).cloned()
                };
                let (Some(then_bind), Some(else_bind)) = (arm(&then_env), arm(&else_env)) else {
                    continue;
                };
                if then_open && else_open && then_bind.op != else_bind.op {
                    merged_bindings.push((name.clone(), bind.ty.clone(), then_bind, else_bind));
                }
            }
        }
        merged_bindings.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, bty, then_bind, else_bind) in &merged_bindings {
            let x = self.materialise_in(then_end, &then_bind.op, &then_bind.ty);
            let y = self.materialise_in(else_end, &else_bind.op, &else_bind.ty);
            let pv = self.fresh_value();
            params.push((pv, bty.clone()));
            then_args.push(x);
            else_args.push(y);
            for scope in self.env.iter_mut() {
                if let Some(b) = scope.get_mut(name) {
                    b.op = Operand::Value(pv);
                    b.ty = bty.clone();
                }
            }
        }
        for (pv, pt) in params {
            self.regions[self.cur].params.push((pv, pt));
        }
        if then_open {
            self.set_term(
                then_end,
                Terminator::Jmp {
                    target: join,
                    args: then_args,
                },
            );
        }
        if else_open {
            self.set_term(
                else_end,
                Terminator::Jmp {
                    target: join,
                    args: else_args,
                },
            );
        }
        self.capture_region_context(join);
        Ok(Typed { op, ty, label })
    }

    /// Install the arithmetic fact justified by one `Ordering` arm.  The
    /// source expressions are normalized through the same contract definitions
    /// as the postcondition, so aliases and pure index expressions agree.
    fn record_comparison_arm_facts(&mut self, sources: &(Expr, Expr), tag: &str) {
        let op = match tag {
            "Lt" | "Less" => BinOp::Lt,
            "Eq" | "Equal" => BinOp::Eq,
            "Gt" | "Greater" => BinOp::Gt,
            _ => return,
        };
        // `cmp(&key)` compares the borrowed scalar's value.  A reborrow is
        // not an additional ghost variable; strip only that narrow wrapper
        // before using the ordinary contract normalization.
        let lhs_source = contract_borrow_alias(&sources.0).unwrap_or_else(|| sources.0.clone());
        let rhs_source = contract_borrow_alias(&sources.1).unwrap_or_else(|| sources.1.clone());
        let (Some(lhs), Some(rhs)) = (
            self.normalize_contract_expr_versioned(&lhs_source),
            self.normalize_contract_expr_versioned(&rhs_source),
        ) else {
            return;
        };
        let (Some(a), Some(b)) = (lin_of(&lhs), lin_of(&rhs)) else {
            return;
        };
        if let Some(facts) = constraints_from_cmp(&op, &a, &b, true) {
            self.hyps.extend(facts);
        }
    }

    fn lower_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[lattice_ast::surface::Arm],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let s = self.lower_expr(scrutinee)?;
        let sval = self.materialise(&s);
        let scrutinee_enum = head_name(&s.ty);
        let comparison = self.comparison_sources.get(&sval).cloned();
        let join = self.new_region("match.join");
        let saved_hyps = self.hyps.clone();
        let saved_ranges = self.ranges.clone();
        let saved_contract_defs = self.contract_defs.clone();
        let saved_quantified_requires = self.quantified_requires.clone();
        let saved_entry_ghost = self.entry_ghost.clone();
        let mut arm_contexts: Vec<ContractJoinContext> = Vec::new();
        // Branch-local binding state, as in `lower_if`: a consume in one arm
        // must not leak into a sibling arm. The arms' moves are merged after.
        let saved_env = self.env.clone();
        let mut arm_envs = Vec::new();
        let mut arm_args = Vec::new();
        let mut arm_edges: Vec<(RegionId, Vec<ValueId>)> = Vec::new();
        let mut arm_paths: Vec<(RegionId, Vec<BTreeMap<String, Bind>>)> = Vec::new();
        let mut arm_literals = Vec::new();
        let mut result_literal = false;
        let mut bool_seen = BTreeSet::new();
        let mut fallthrough = None;
        let mut result_ty: Option<Type> = None;
        let mut seen_variants = BTreeSet::new();
        let mut exhaustive = false;
        let mut label = Label::Public;
        let mut any_unconditional = false;
        for (i, arm) in arms.iter().enumerate() {
            if any_unconditional {
                break;
            }
            let arm_reg = self.new_region(&format!("match.arm{i}"));
            let next_reg = self.new_region(&format!("match.test{i}"));
            self.env = saved_env.clone();
            // test condition
            self.hyps.assign(saved_hyps.clone());
            self.ranges = saved_ranges.clone();
            self.contract_defs = saved_contract_defs.clone();
            self.quantified_requires = saved_quantified_requires.clone();
            match &arm.pattern {
                Pattern::Lit(lit, _) => {
                    let lv = self.lower_lit(lit, span);
                    if let Lit::Bool(b) = lit {
                        if arm.guard.is_none() {
                            bool_seen.insert(*b);
                        }
                    }
                    let numeric = int_bits(&s.ty).is_some() || is_float(&s.ty);
                    if !(matches!(lit, Lit::Int { suffix: None, .. }) && numeric)
                        && !self.types_match(&s.ty, &lv.ty)
                    {
                        self.diags.push(
                            Diagnostic::new(
                                ErrorCode::Type,
                                arm.span,
                                format!(
                                    "match pattern has type `{}`, but scrutinee is `{}`",
                                    type_key(&lv.ty),
                                    type_key(&s.ty)
                                ),
                            )
                            .with_subcode("TYPE_MISMATCH"),
                        );
                    }
                    let lval = self.materialise(&lv);
                    let cond = self.emit(
                        Op::Cmp(lattice_ast::core::CmpPred::Eq),
                        vec![sval, lval],
                        vec![],
                    );
                    let cur = self.regions[self.cur].id;
                    self.set_term(
                        cur,
                        Terminator::Br {
                            cond,
                            then_args: vec![],
                            then_region: arm_reg,
                            else_args: vec![],
                            else_region: next_reg,
                        },
                    );
                }
                Pattern::Path { path, .. } => {
                    if let Some((en, v)) = self.variant_of(path) {
                        let en_ty = Type::path(Path::new(
                            en.split("::")
                                .map(|part| Ident::new(part, arm.span))
                                .collect(),
                            arm.span,
                        ));
                        let belongs = match (
                            self.table.nominal_key(&en_ty, &self.module),
                            self.table.nominal_key(&s.ty, &self.module),
                        ) {
                            (Some(x), Some(y)) => x == y,
                            _ => head_name(&s.ty) == en,
                        };
                        if self.table.enum_for(&s.ty, &self.module).is_some() && !belongs {
                            self.diags.push(
                                Diagnostic::new(
                                    ErrorCode::Type,
                                    arm.span,
                                    format!(
                                        "variant `{en}::{v}` does not belong to `{}`",
                                        head_name(&s.ty)
                                    ),
                                )
                                .with_subcode("TYPE_MISMATCH"),
                            );
                        }
                        if arm.guard.is_none() {
                            seen_variants.insert(v);
                        }
                    }
                    self.test_pattern(&arm.pattern, sval, &scrutinee_enum, span, arm_reg, next_reg);
                }
                Pattern::Bind(id) if self.variant_of(&Path::single(id.clone())).is_some() => {
                    let tag = self
                        .variant_of(&Path::single(id.clone()))
                        .map(|(_, variant)| variant)
                        .unwrap_or_else(|| id.name.clone());
                    if arm.guard.is_none() {
                        seen_variants.insert(tag.clone());
                    }
                    self.tag_branch(sval, &tag, span, arm_reg, next_reg);
                }
                _ => {
                    any_unconditional = arm.guard.is_none();
                    exhaustive |= any_unconditional;
                    let cur = self.regions[self.cur].id;
                    self.set_term(
                        cur,
                        Terminator::Jmp {
                            target: arm_reg,
                            args: vec![],
                        },
                    );
                }
            }
            // arm body
            self.cur = self.index_of(arm_reg);
            self.push_scope();
            self.bind_pattern(&arm.pattern, s.ty.clone(), Operand::Value(sval), s.label)?;
            if head_name(&s.ty) == "Ordering" {
                if let (Some(sources), Pattern::Path { path, .. }) =
                    (comparison.as_ref(), &arm.pattern)
                {
                    if let Some(tag) = path.segments.last() {
                        self.record_comparison_arm_facts(sources, &tag.name);
                    }
                }
            }
            if let Some(g) = &arm.guard {
                let gv = self.lower_expr(g)?;
                self.check_typed(&path_type("bool", g.span), &gv, g)?;
                let gv = self.materialise(&gv);
                let ok = self.new_region("match.guard");
                let cur = self.regions[self.cur].id;
                self.set_term(
                    cur,
                    Terminator::Br {
                        cond: gv,
                        then_args: vec![],
                        then_region: ok,
                        else_args: vec![],
                        else_region: next_reg,
                    },
                );
                self.cur = self.index_of(ok);
            }
            let old = self.expected.clone();
            if self.expected.as_ref().is_none_or(|t| head_name(t) == "?")
                && !result_literal
                && is_unsuffixed_literal(&arm.body.tail)
            {
                self.expected = result_ty.clone();
            }
            let arm_context_region = self.regions[self.cur].id;
            self.capture_region_context(arm_context_region);
            let body = self.lower_block(&arm.body);
            self.expected = old;
            let body = body?;
            // Literal assignments still need concrete edge values if another
            // arm assigns a different value.  The ghost instruction is emitted
            // before this arm's terminator in the final region.
            self.materialise_arm_literals(&saved_env);
            self.pop_scope();
            label = label.join(body.label);
            let open = matches!(self.current_term(), Terminator::Unreachable)
                && !matches!(body.ty.kind, TypeKind::Never);
            if open {
                let literal = is_unsuffixed_literal(&arm.body.tail);
                if let Some(prev) = &result_ty {
                    if result_literal
                        && !literal
                        && self.expected.as_ref().is_none_or(|t| head_name(t) == "?")
                        && (int_bits(&body.ty).is_some() || is_float(&body.ty))
                    {
                        for v in &arm_literals {
                            self.retype_literal(*v, &body.ty);
                        }
                        result_ty = Some(body.ty.clone());
                    } else if !self.arm_types_agree(prev, &body) {
                        self.diags.push(
                            Diagnostic::new(
                                ErrorCode::Type,
                                arm.body.span,
                                format!(
                                    "match arms have different types: `{}` and `{}`",
                                    type_key(prev),
                                    type_key(&body.ty)
                                ),
                            )
                            .with_subcode("TYPE_MISMATCH"),
                        );
                        result_ty = Some(merge_type(prev, &body.ty, span));
                    } else {
                        result_ty = Some(merge_type(prev, &body.ty, span));
                    }
                } else {
                    result_ty = Some(body.ty.clone());
                }
                let a = self.materialise(&body);
                if literal {
                    arm_literals.push(a);
                }
                result_literal = literal && result_literal
                    || result_ty.as_ref().is_some_and(|t| head_name(t) == "?");
                if arm_args.is_empty() {
                    result_literal = literal;
                }
                arm_args.push(a);
                let end = self.regions[self.cur].id;
                self.set_term(
                    end,
                    Terminator::Jmp {
                        target: join,
                        args: vec![a],
                    },
                );
                arm_edges.push((end, vec![a]));
            }
            if open {
                if let Some((end, _)) = arm_edges.last() {
                    arm_paths.push((*end, self.env.clone()));
                }
                arm_contexts.push((
                    self.hyps.clone(),
                    self.ranges.clone(),
                    self.contract_defs.clone(),
                    self.quantified_requires.clone(),
                ));
            }
            arm_envs.push((open, self.env.clone()));
            self.cur = self.index_of(next_reg);
            fallthrough = Some(next_reg);
            if any_unconditional {
                // fallthrough arm: the test region is unreachable
                self.set_term(next_reg, Terminator::Unreachable);
            }
        }
        if head_name(&s.ty) == "bool" && bool_seen.contains(&true) && bool_seen.contains(&false) {
            exhaustive = true;
        }
        if let Some(e) = self.table.enum_for(&s.ty, &self.module) {
            exhaustive |= e.variants.iter().all(|(n, _)| seen_variants.contains(n));
        }
        if !exhaustive {
            arm_envs.push((true, saved_env.clone()));
            arm_contexts.push((
                saved_hyps.clone(),
                saved_ranges.clone(),
                saved_contract_defs.clone(),
                saved_quantified_requires.clone(),
            ));
        }
        self.preserve_entry_facts_for_join(
            &saved_hyps,
            &saved_ranges,
            &saved_quantified_requires,
            &saved_entry_ghost,
            &mut arm_contexts,
        );
        // Each arm context includes its own assignments and scope exit.  The
        // intersection keeps only facts justified on every continuing path;
        // in particular, a common `x = 1` assignment is retained, while the
        // old `x = 0` fact and one-arm assignments are not.
        if let Some(first) = arm_contexts.first() {
            self.hyps = first
                .0
                .iter()
                .filter(|h| arm_contexts[1..].iter().all(|ctx| ctx.0.contains(h)))
                .cloned()
                .collect();
            self.ranges = first
                .1
                .iter()
                .filter(|(key, range)| {
                    arm_contexts[1..]
                        .iter()
                        .all(|ctx| ctx.1.get(*key) == Some(*range))
                })
                .map(|(key, range)| (key.clone(), range.clone()))
                .collect();
            let defs: Vec<_> = arm_contexts.iter().map(|ctx| ctx.2.clone()).collect();
            self.contract_defs = intersect_contract_defs(&defs);
            let quantified: Vec<_> = arm_contexts.iter().map(|ctx| ctx.3.clone()).collect();
            self.quantified_requires = intersect_exprs(&quantified);
        } else {
            self.hyps.assign(saved_hyps);
            self.ranges = saved_ranges;
            self.contract_defs = saved_contract_defs;
            self.quantified_requires = saved_quantified_requires;
        }
        self.env = merge_branch_envs(&saved_env, &arm_envs);
        self.cur = self.index_of(join);
        let ty = if !exhaustive {
            if result_ty.is_some() {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        "non-exhaustive match with a value requires a wildcard arm",
                    )
                    .with_subcode("TYPE_MISMATCH"),
                );
            }
            result_ty.unwrap_or_else(|| Type::unit(span))
        } else {
            result_ty.unwrap_or_else(|| Type::new(TypeKind::Never, span))
        };
        let mut all_edges = arm_edges;
        if let Some(fallthrough) = fallthrough.filter(|_| !exhaustive) {
            let args = if arm_args.is_empty() {
                vec![]
            } else {
                let v = self.emit_to(
                    fallthrough,
                    Op::Ghost {
                        note: "match fallthrough".into(),
                    },
                    vec![],
                    vec![],
                );
                vec![v]
            };
            self.set_term(
                fallthrough,
                Terminator::Jmp {
                    target: join,
                    args: args.clone(),
                },
            );
            all_edges.push((fallthrough, args));
        }

        self.cur = self.index_of(join);
        let result_pv = if !arm_args.is_empty() {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            Some(pv)
        } else {
            None
        };

        // A match arm is a real control-flow edge, so differing binding values
        // need the same phi treatment as an `if`.  Materialising literals in
        // their own edge regions keeps the Core terminator arguments well typed.
        let mut continuing = arm_paths;
        if !exhaustive {
            if let Some((region, _)) = all_edges.last() {
                continuing.push((*region, saved_env.clone()));
            }
        }
        let mut phis: Vec<(String, Type, ValueId, Vec<ValueId>)> = Vec::new();
        if continuing.len() > 1 {
            for (i, scope) in saved_env.iter().enumerate() {
                for (name, base) in scope {
                    let ops: Vec<Operand> = continuing
                        .iter()
                        .filter_map(|(_, env)| {
                            env.get(i).and_then(|s| s.get(name)).map(|b| b.op.clone())
                        })
                        .collect();
                    if ops.len() != continuing.len() {
                        continue;
                    }
                    let first = ops[0].clone();
                    if ops.iter().all(|op| *op == first) {
                        continue;
                    }
                    let mut values = Vec::new();
                    for ((region, _), op) in continuing.iter().zip(ops) {
                        self.cur = self.index_of(*region);
                        values.push(self.materialise(&Typed {
                            op,
                            ty: base.ty.clone(),
                            label: base.label,
                        }));
                    }
                    let pv = self.fresh_value();
                    phis.push((name.clone(), base.ty.clone(), pv, values));
                }
            }
        }
        phis.sort_by(|a, b| a.0.cmp(&b.0));
        self.cur = self.index_of(join);
        for (name, binding_ty, pv, values) in &phis {
            self.regions[self.cur]
                .params
                .push((*pv, binding_ty.clone()));
            for ((region, args), value) in all_edges.iter_mut().zip(values.iter()) {
                args.push(*value);
                let index = self.index_of(*region);
                if let Terminator::Jmp {
                    args: term_args, ..
                } = &mut self.regions[index].term
                {
                    *term_args = args.clone();
                }
            }
            for scope in self.env.iter_mut() {
                if let Some(bind) = scope.get_mut(name) {
                    bind.op = Operand::Value(*pv);
                }
            }
        }

        self.capture_region_context(join);
        if let Some(pv) = result_pv {
            Ok(Typed {
                op: Operand::Value(pv),
                ty,
                label,
            })
        } else {
            Ok(Typed {
                op: Operand::Lit(LitVal::Unit),
                ty,
                label,
            })
        }
    }

    #[allow(clippy::too_many_arguments)] // the lowering context is passed explicitly
    /// Structural scan of a step body before any of it is lowered
    /// (`docs/SIMULATION.md` §4.3): the destination is never read, the
    /// source is never written, no binding shadows the step's `i`, no
    /// loop-control statement escapes the sweep, and every column is
    /// written unconditionally at the top level — the properties that
    /// make the generated loop a synchronous step rather than an
    /// in-place sweep. The lowering hooks re-check the write/read forms
    /// as a safety net for paths this walk does not model.
    fn scan_step_body(
        &self,
        body: &Block,
        src: &str,
        dst: &str,
        columns: &[String],
        span: Span,
    ) -> Result<(), Diagnostic> {
        let mut found: Option<Diagnostic> = None;
        crate::walk::visit_block(body, &mut |e: &Expr| match &e.kind {
            ExprKind::Path { path, .. } => {
                if path.segments.first().is_some_and(|s| s.name == dst) {
                    note(
                        &mut found,
                        step_err(
                            e.span,
                            "STEP_READ_DST",
                            format!(
                                "a step body never reads its destination `{dst}`: \
                                 reads see the previous frame, so a read of the \
                                 half-written destination would be a sequential \
                                 sweep, not a synchronous step"
                            ),
                        ),
                    );
                }
            }
            ExprKind::Closure { .. } => {
                note(
                    &mut found,
                    step_err(
                        e.span,
                        "STEP_CLOSURE",
                        "closures inside a step body are not supported yet: a \
                         closure would capture the buffers outside the \
                         per-cell discipline this form checks",
                    ),
                );
            }
            ExprKind::Step { .. } => {
                note(
                    &mut found,
                    step_err(
                        e.span,
                        "STEP_NESTED",
                        "a step body does not contain another `step` in v1; \
                         name the inner buffers and step them outside",
                    ),
                );
            }
            ExprKind::For { var, .. } if var.name == "i" => {
                note(
                    &mut found,
                    step_err(
                        var.span,
                        "STEP_SHADOW_I",
                        "a step body does not rebind `i`: it is the step's \
                         own cell index, and neighbour reads are stated \
                         over it",
                    ),
                );
            }
            ExprKind::Fold { state, .. } => {
                for slot in state {
                    if slot.name.name == "i" {
                        note(
                            &mut found,
                            step_err(
                                slot.name.span,
                                "STEP_SHADOW_I",
                                "a step body does not rebind `i`: it is the \
                                 step's own cell index",
                            ),
                        );
                    }
                }
            }
            ExprKind::Match { arms, .. } => {
                for arm in arms {
                    if pattern_binds(&arm.pattern, "i") {
                        note(
                            &mut found,
                            step_err(
                                arm.pattern.span(),
                                "STEP_SHADOW_I",
                                "a step body does not rebind `i`: it is the \
                                 step's own cell index",
                            ),
                        );
                    }
                }
            }
            _ => {}
        });
        crate::walk::visit_blocks(body, &mut |b: &Block| {
            for stmt in &b.stmts {
                match stmt {
                    Stmt::AssignPlace { place, .. } => {
                        if found.is_none() {
                            if let Err(d) = validate_step_write(place, src, dst, columns) {
                                found = Some(d);
                            }
                        }
                    }
                    Stmt::Assign { name, .. } => {
                        if name.name == src {
                            note(
                                &mut found,
                                step_err(
                                    name.span,
                                    "STEP_WRITE_SRC",
                                    format!("a step body never rebinds its source `{src}`"),
                                ),
                            );
                        } else if name.name == dst {
                            note(
                                &mut found,
                                step_err(
                                    name.span,
                                    "STEP_REBIND_DST",
                                    format!(
                                        "a step body writes the destination \
                                     `{dst}` column-wise at `i`, it does not \
                                     rebind the whole buffer"
                                    ),
                                ),
                            );
                        } else if name.name == "i" {
                            note(
                                &mut found,
                                step_err(
                                    name.span,
                                    "STEP_ASSIGN_I",
                                    "`i` is the step's cell index and is not assignable",
                                ),
                            );
                        }
                    }
                    Stmt::Let { pattern, .. } if pattern_binds(pattern, "i") => {
                        note(
                            &mut found,
                            step_err(
                                pattern.span(),
                                "STEP_SHADOW_I",
                                "a step body does not rebind `i`: it is the \
                             step's own cell index",
                            ),
                        );
                    }
                    Stmt::Break { .. } => note(
                        &mut found,
                        step_err(
                            b.span,
                            "STEP_CONTROL",
                            "a step body has no `break`: the sweep runs over \
                         every cell exactly once",
                        ),
                    ),
                    Stmt::Continue { .. } => note(
                        &mut found,
                        step_err(
                            b.span,
                            "STEP_CONTROL",
                            "a step body has no `continue`: skipping a cell \
                         would leave part of the destination unwritten",
                        ),
                    ),
                    Stmt::Next { .. } => note(
                        &mut found,
                        step_err(
                            b.span,
                            "STEP_CONTROL",
                            "a step body has no `next`: it is not a fold",
                        ),
                    ),
                    Stmt::Done { span: s, .. } | Stmt::Yield { span: s, .. } => {
                        note(
                            &mut found,
                            step_err(
                                *s,
                                "STEP_CONTROL",
                                "a step body has no `done`/`yield`: it is not a fold",
                            ),
                        );
                    }
                    Stmt::Stop { span: s, .. } => note(
                        &mut found,
                        step_err(
                            *s,
                            "STEP_CONTROL",
                            "a step body has no `stop`: it is not a fold",
                        ),
                    ),
                    Stmt::Return { span: s, .. } => note(
                        &mut found,
                        step_err(
                            *s,
                            "STEP_CONTROL",
                            "a step body does not `return`: leaving mid-sweep \
                         would discard a half-written destination; guard \
                         the step instead",
                        ),
                    ),
                    _ => {}
                }
            }
        });
        if let Some(d) = found {
            return Err(d);
        }
        // Every column written unconditionally at the top level (through
        // bare nested blocks): after the sweep no cell of the destination
        // holds its caller-supplied initial value, so the destination's
        // starting content is unobservable by construction.
        let mut written: BTreeSet<String> = BTreeSet::new();
        fn collect_top(block: &Block, dst: &str, out: &mut BTreeSet<String>) {
            use lattice_ast::surface::PlaceStep;
            for stmt in &block.stmts {
                match stmt {
                    Stmt::AssignPlace { place, .. } if place.root.name == dst => {
                        if let [PlaceStep::Field(col), ..] = place.steps.as_slice() {
                            out.insert(col.name.clone());
                        }
                    }
                    Stmt::Expr(e) | Stmt::Value(e) => {
                        if let ExprKind::Block(inner) = &e.kind {
                            collect_top(inner, dst, out);
                        }
                    }
                    _ => {}
                }
            }
        }
        collect_top(body, dst, &mut written);
        let missing: Vec<&String> = columns.iter().filter(|c| !written.contains(*c)).collect();
        if !missing.is_empty() {
            return Err(step_err(
                span,
                "STEP_UNWRITTEN_COLUMN",
                format!(
                    "a step body writes every column of `{dst}` at `i` \
                     unconditionally; {} not written at the top level. \
                     Write it on every iteration (a conditional store \
                     leaves the cell at its initial value, which a \
                     synchronous step must not depend on)",
                    missing
                        .iter()
                        .map(|c| format!("`{dst}.{c}[i]`"))
                        .collect::<Vec<_>>()
                        .join(", ")
                ),
            ));
        }
        Ok(())
    }

    /// Generate the loop for `step src -> dst { … }`
    /// (`docs/SIMULATION.md` §4.3), mirroring `lower_for`'s scaffolding:
    /// a head region carrying `i` and the destination struct, a guard
    /// `i < n` with `n` the source column length, the body with `i` and
    /// `dst` declared, and a back edge. Neighbour reads of the source
    /// never reach this loop's body lowering unadjusted — the index
    /// hook rewrites them with the field's edge policy.
    fn lower_step(
        &mut self,
        src_id: &Ident,
        dst_id: &Ident,
        body: &Block,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let src_name = src_id.name.clone();
        let dst_name = dst_id.name.clone();
        if src_name == dst_name {
            return Err(step_err(
                span,
                "STEP_SAME_BUFFER",
                format!(
                    "`step {src_name} -> {dst_name}` would read and write \
                     one buffer: a step is synchronous, so it needs a \
                     second field buffer as destination — step into it, \
                     then swap the two (the caller owns the buffers; the \
                     step never allocates or copies)"
                ),
            ));
        }
        let src_bind = self
            .lookup(&src_name)
            .cloned()
            .ok_or_else(|| self.unknown_name(&src_name, src_id.span))?;
        let dst_bind = self
            .lookup(&dst_name)
            .cloned()
            .ok_or_else(|| self.unknown_name(&dst_name, dst_id.span))?;
        // The field type, seen through `own`/`&` on the source.
        let mut field_ty = src_bind.ty.clone();
        while let TypeKind::Borrow { inner, .. } | TypeKind::Own(inner) = &field_ty.kind {
            field_ty = (**inner).clone();
        }
        let head = head_name(&field_ty);
        let info = {
            let qualified_key = if self.module.is_empty() {
                head.clone()
            } else {
                format!("{}::{head}", self.module.join("::"))
            };
            self.table
                .field_infos
                .get(&qualified_key)
                .or_else(|| self.table.field_infos.get(&head))
                .cloned()
        };
        let Some(info) = info else {
            return Err(step_err(
                src_id.span,
                "STEP_NOT_A_FIELD",
                format!(
                    "`{src_name}` has type `{}`: `step` steps fields, so \
                     the source must have a `field` type",
                    src_bind.ty.describe()
                ),
            ));
        };
        if matches!(dst_bind.ty.kind, TypeKind::Borrow { .. }) {
            return Err(step_err(
                dst_id.span,
                "STEP_DST_BORROW",
                format!(
                    "step destination `{dst_name}` must be an owned local \
                     of the field type (declared `mut`, or a parameter): \
                     the sweep writes its columns cell by cell"
                ),
            ));
        }
        if !self.types_match(&dst_bind.ty, &field_ty) {
            return Err(step_err(
                dst_id.span,
                "STEP_TYPE_MISMATCH",
                format!(
                    "step destination `{dst_name}` has type `{}`, source \
                     `{src_name}` has type `{}`: a step keeps one field \
                     type for the whole frame",
                    dst_bind.ty.describe(),
                    field_ty.describe()
                ),
            ));
        }
        if !dst_bind.mutable && !dst_bind.param {
            return Err(step_err(
                dst_id.span,
                "STEP_DST_NOT_MUT",
                format!(
                    "step destination `{dst_name}` must be declared `mut`: \
                     the sweep writes into it (§3.4)"
                ),
            ));
        }
        let sinfo = self
            .table
            .struct_for(&field_ty, &self.module)
            .cloned()
            .ok_or_else(|| {
                step_err(
                    src_id.span,
                    "STEP_NOT_A_FIELD",
                    format!("`{src_name}` is not a field type"),
                )
            })?;
        self.scan_step_body(body, &src_name, &dst_name, &info.columns, span)?;
        // Column shapes under the source's instantiation.
        let subs: BTreeMap<String, TypeArg> = sinfo
            .generic_arities
            .iter()
            .zip(type_args(&field_ty))
            .map(|(n, a)| (n.clone(), a.clone()))
            .collect();
        let mut cols: Vec<StepCol> = Vec::new();
        for cname in &info.columns {
            let Some((_, fty)) = sinfo.fields.iter().find(|(n, _)| n == cname) else {
                continue;
            };
            let col_ty = substitute(fty, &subs);
            let elem_ty = elem_of(&col_ty).unwrap_or_else(|| path_type("u8", span));
            let len_lin = bound_of(&col_ty)
                .unwrap_or_else(|| LinExpr::var(format!("#len({src_name}.{cname})")));
            cols.push(StepCol {
                name: cname.clone(),
                elem_ty,
                col_ty,
                len_lin,
            });
        }
        if cols.is_empty() {
            return Err(step_err(
                src_id.span,
                "STEP_NOT_A_FIELD",
                format!("`{src_name}` is not a field type"),
            ));
        }
        let index_ty = path_type("u64", span);
        // The population size `n`, read off the first column once. The
        // guard and every boundary computation use this one value, so a
        // symbolic `N` and a concrete `N` take the same path (a closed
        // column's length folds to its constant in erasure, D-136).
        let src_typed = Typed {
            op: src_bind.op.clone(),
            ty: src_bind.ty.clone(),
            label: src_bind.label,
        };
        let src_op = self.materialise(&src_typed);
        let col0_pos = sinfo
            .fields
            .iter()
            .position(|(n, _)| n == &cols[0].name)
            .unwrap_or(0) as u32;
        let col0_op = self.emit_typed(
            Op::Field {
                index: col0_pos,
                ty: head.clone(),
            },
            vec![src_op],
            vec![LitVal::Sym(cols[0].name.clone())],
            cols[0].col_ty.clone(),
        );
        let hi_v = self.emit(Op::Len, vec![col0_op], vec![]);
        let hi_lin = cols[0].len_lin.clone();
        let dst_typed = Typed {
            op: dst_bind.op.clone(),
            ty: dst_bind.ty.clone(),
            label: dst_bind.label,
        };
        let dst_init = self.materialise(&dst_typed);
        let zero_v = self.materialise(&Typed::lit(LitVal::Int(0), index_ty.clone()));
        let dst_home = self.binding_scope(&dst_name);
        let head_r = self.new_region("step.head");
        let body_r = self.new_region("step.body");
        let exit = self.new_region("step.exit");
        let pre_region = self.regions[self.cur].id;
        self.set_term(
            pre_region,
            Terminator::Jmp {
                target: head_r,
                args: vec![zero_v, dst_init],
            },
        );
        // Head parameters: `i` and the destination frame.
        self.cur = self.index_of(head_r);
        let iv = self.fresh_value();
        self.regions[self.cur].params.push((iv, index_ty.clone()));
        let dst_param = self.fresh_value();
        self.regions[self.cur]
            .params
            .push((dst_param, field_ty.clone()));
        let guard = self.emit_to(
            head_r,
            Op::Cmp(lattice_ast::core::CmpPred::Lt),
            vec![iv, hi_v],
            vec![],
        );
        self.set_term(
            head_r,
            Terminator::Br {
                cond: guard,
                then_args: vec![],
                then_region: body_r,
                else_args: vec![dst_param],
                else_region: exit,
            },
        );
        // Body: `0 <= i < n` are the hypotheses; `i` is not assignable
        // and the destination is the carried frame.
        let saved_hyps = self.hyps.clone();
        let head_facts = vec![
            sub_const(LinExpr::var(ghost_name("i")).sub(&hi_lin), -1),
            LinExpr::var(ghost_name("i")).neg(),
        ];
        self.cur = self.index_of(body_r);
        self.push_scope();
        self.invalidate_value_facts(&dst_name);
        self.declare(
            "i",
            index_ty.clone(),
            Operand::Value(iv),
            Label::Public,
            false,
        );
        self.push_binding_facts("i", &index_ty);
        self.declare(
            &dst_name,
            field_ty.clone(),
            Operand::Value(dst_param),
            Label::Public,
            true,
        );
        self.mark_mutable(&dst_name, true);
        self.push_binding_facts(&dst_name, &field_ty);
        self.hyps.extend(head_facts);
        self.capture_region_context(body_r);
        self.fixed.push("i".to_string());
        self.loop_state_args = vec![iv, dst_param];
        self.step_ctxs.push(StepCtx {
            src: src_name.clone(),
            dst: dst_name.clone(),
            cols: cols.clone(),
            edge: info
                .edge
                .clone()
                .unwrap_or(lattice_ast::surface::FieldEdge::Clamp),
            radius: info.radius as i64,
            iv,
            hi: hi_v,
        });
        let body_result = self.lower_block(body);
        let dst_after = self.snapshot_state(&[(dst_name.clone(), field_ty.clone())]);
        self.step_ctxs.pop();
        self.fixed.pop();
        self.pop_scope();
        let _ = body_result?;
        self.hyps.assign(saved_hyps);
        // Back edge: `i + 1` and the destination frame the body produced.
        let one = self.emit(
            Op::Ghost {
                note: "const 1".into(),
            },
            vec![],
            vec![LitVal::Int(1)],
        );
        self.value_ty.insert(one, path_type("u64", span));
        let iv_next = self.emit(
            Op::Arith {
                kind: ArithKind::Add,
                ty: PrimTy::U64,
                mode: ArithMode::Wrap,
            },
            vec![iv, one],
            vec![],
        );
        if !matches!(
            self.current_term(),
            Terminator::Ret(_, _)
                | Terminator::Jmp { .. }
                | Terminator::Stop(_)
                | Terminator::Yield(_)
        ) {
            let cur = self.regions[self.cur].id;
            self.set_term(
                cur,
                Terminator::Jmp {
                    target: head_r,
                    args: vec![iv_next, dst_after.into_iter().next().unwrap_or(dst_param)],
                },
            );
        }
        // Exit: the destination name denotes the stepped frame again.
        self.cur = self.index_of(exit);
        let dst_exit = self.fresh_value();
        self.regions[self.cur]
            .params
            .push((dst_exit, field_ty.clone()));
        self.rebind_carried(
            &[dst_home],
            &[(dst_name.clone(), field_ty.clone())],
            &[dst_exit],
        );
        Ok(Typed::unit(span))
    }

    /// A neighbour read of the step source, rewritten with the field's
    /// edge policy (`docs/SIMULATION.md` §4.3). Called from `lower_index`
    /// before the ordinary path: `src.<col>[i]` (offset 0) and every
    /// non-source index fall through; `src.<col>[i ± k]` becomes a guard
    /// region — in range, the ordinary load at `i ± k` under the branch
    /// fact that proves it in bounds; past the seam, the policy's value
    /// (wrapped index, clamped index, or the declared fixed literal),
    /// with the index obligations stated over the branch facts, so the
    /// boundary logic is discharged by construction and never by an
    /// SMT search over user-shaped arithmetic.
    fn try_step_read(
        &mut self,
        recv: &Expr,
        index: &Expr,
        range_end: &Option<Option<Box<Expr>>>,
        span: Span,
    ) -> Result<Option<Typed>, Diagnostic> {
        let Some(ctx) = self.step_ctxs.last().cloned() else {
            return Ok(None);
        };
        if expr_root_name(recv).as_deref() == Some(ctx.dst.as_str()) {
            return Err(step_err(
                span,
                "STEP_READ_DST",
                format!(
                    "a step body never reads its destination `{}`: reads \
                     see the previous frame, so a read of the half-written \
                     destination would be a sequential sweep, not a \
                     synchronous step",
                    ctx.dst
                ),
            ));
        }
        let ExprKind::Field {
            recv: inner,
            name: col,
        } = &recv.kind
        else {
            return Ok(None);
        };
        let ExprKind::Path { path, .. } = &inner.kind else {
            return Ok(None);
        };
        if path.segments.len() != 1 || path.segments[0].name != ctx.src {
            return Ok(None);
        }
        let Some(colinfo) = ctx.cols.iter().find(|c| c.name == col.name).cloned() else {
            return Ok(None);
        };
        if range_end.is_some() {
            return Ok(None);
        }
        let k = step_offset(index, ctx.radius, span)?;
        if k == 0 {
            return Ok(None);
        }
        let i_is_ours = self
            .lookup("i")
            .is_some_and(|b| b.op == Operand::Value(ctx.iv));
        if !i_is_ours {
            return Err(step_err(
                span,
                "STEP_INDEX_FORM",
                "this `i` is not the step's cell index (it was shadowed); \
                 neighbour reads are stated over the step's own `i`",
            ));
        }
        // The column projection, once, in the current region: both arms
        // load from it.
        let base_t = self.lower_expr(recv)?;
        let base_op = self.materialise(&base_t);
        let base_typed = Typed {
            op: Operand::Value(base_op),
            ty: base_t.ty.clone(),
            label: base_t.label,
        };
        self.step_boundary_read(&ctx, &colinfo, recv, base_typed, k, span)
            .map(Some)
    }

    /// The two-arm region pair for one neighbour read at offset `k`
    /// (`k != 0`, `|k| <= radius`): in-range load vs. the edge policy.
    fn step_boundary_read(
        &mut self,
        ctx: &StepCtx,
        col: &StepCol,
        recv: &Expr,
        base_typed: Typed,
        k: i64,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        use lattice_ast::surface::FieldEdge;
        let index_ty = path_type("u64", span);
        let gi = LinExpr::var(ghost_name("i"));
        let len_lin = col.len_lin.clone();
        let m = k.unsigned_abs() as i128;
        let m_const = self.materialise(&Typed::lit(LitVal::Int(m), index_ty.clone()));
        let (guard, then_facts, else_facts): (ValueId, Vec<LinExpr>, Vec<LinExpr>) = if k < 0 {
            // `i - m`: in range iff `i >= m`.
            let g = self.emit(
                Op::Cmp(lattice_ast::core::CmpPred::Ge),
                vec![ctx.iv, m_const],
                vec![],
            );
            (
                g,
                vec![LinExpr::constant(m).sub(&gi)],
                vec![gi.clone().sub(&LinExpr::constant(m - 1))],
            )
        } else {
            // `i + k`: in range iff `i + k < n`.
            let ivk = self.emit_typed(
                Op::Arith {
                    kind: ArithKind::Add,
                    ty: PrimTy::U64,
                    mode: ArithMode::Wrap,
                },
                vec![ctx.iv, m_const],
                vec![],
                index_ty.clone(),
            );
            let g = self.emit(
                Op::Cmp(lattice_ast::core::CmpPred::Lt),
                vec![ivk, ctx.hi],
                vec![],
            );
            (
                g,
                vec![gi.clone().add(&LinExpr::constant(m + 1)).sub(&len_lin)],
                vec![len_lin.clone().sub(&gi).sub(&LinExpr::constant(m))],
            )
        };
        let saved_hyps = self.hyps.clone();
        let saved_ranges = self.ranges.clone();
        let then_r = self.new_region("step.read.in");
        let else_r = self.new_region("step.read.out");
        let join = self.new_region("step.read.join");
        let join_idx = self.index_of(join);
        let pv = self.fresh_value();
        self.regions[join_idx]
            .params
            .push((pv, col.elem_ty.clone()));
        let cur_id = self.regions[self.cur].id;
        self.set_term(
            cur_id,
            Terminator::Br {
                cond: guard,
                then_args: vec![],
                then_region: then_r,
                else_args: vec![],
                else_region: else_r,
            },
        );
        // In-range arm: the ordinary index machinery at `i ± k`, under
        // the branch fact that makes its obligations provable.
        self.cur = self.index_of(then_r);
        self.hyps.assign(saved_hyps.clone());
        self.hyps.extend(then_facts);
        self.capture_region_context(then_r);
        let synth = step_index_expr(k, span);
        let then_v = match self.lower_index_parts(
            recv,
            Some(base_typed.clone()),
            &synth,
            &None,
            &None,
            span,
        )? {
            IndexPlace::Element { base, index, .. } => self.emit_typed(
                Op::Read {
                    ty: type_key(&col.elem_ty),
                },
                vec![base, index],
                vec![],
                col.elem_ty.clone(),
            ),
            IndexPlace::Slice(_) => {
                return Err(step_err(
                    span,
                    "STEP_INDEX_FORM",
                    "a synthetic neighbour index unexpectedly took a slice",
                ))
            }
        };
        let then_end = self.regions[self.cur].id;
        self.set_term(
            then_end,
            Terminator::Jmp {
                target: join,
                args: vec![then_v],
            },
        );
        // Boundary arm: the edge policy, with its index obligations
        // stated over the branch facts.
        self.cur = self.index_of(else_r);
        self.hyps.assign(saved_hyps.clone());
        self.hyps.extend(else_facts);
        self.capture_region_context(else_r);
        let base_op = match base_typed.op {
            Operand::Value(v) => v,
            _ => unreachable!("base was materialised"),
        };
        let else_v = match &ctx.edge {
            FieldEdge::Fixed(lit_expr) => {
                let t = self.lower_expr_expected(lit_expr, Some(&col.elem_ty))?;
                self.materialise(&t)
            }
            FieldEdge::Tor | FieldEdge::Clamp => {
                let (idx_v, idx_lin): (ValueId, LinExpr) = if k < 0 {
                    match &ctx.edge {
                        FieldEdge::Tor => {
                            let tmp = self.emit_typed(
                                Op::Arith {
                                    kind: ArithKind::Add,
                                    ty: PrimTy::U64,
                                    mode: ArithMode::Wrap,
                                },
                                vec![ctx.iv, ctx.hi],
                                vec![],
                                index_ty.clone(),
                            );
                            let v = self.emit_typed(
                                Op::Arith {
                                    kind: ArithKind::Sub,
                                    ty: PrimTy::U64,
                                    mode: ArithMode::Wrap,
                                },
                                vec![tmp, m_const],
                                vec![],
                                index_ty.clone(),
                            );
                            (v, gi.clone().add(&len_lin).sub(&LinExpr::constant(m)))
                        }
                        _ => (
                            self.materialise(&Typed::lit(LitVal::Int(0), index_ty.clone())),
                            LinExpr::constant(0),
                        ),
                    }
                } else {
                    match &ctx.edge {
                        FieldEdge::Tor => {
                            let ivk = self.emit_typed(
                                Op::Arith {
                                    kind: ArithKind::Add,
                                    ty: PrimTy::U64,
                                    mode: ArithMode::Wrap,
                                },
                                vec![ctx.iv, m_const],
                                vec![],
                                index_ty.clone(),
                            );
                            let v = self.emit_typed(
                                Op::Arith {
                                    kind: ArithKind::Sub,
                                    ty: PrimTy::U64,
                                    mode: ArithMode::Wrap,
                                },
                                vec![ivk, ctx.hi],
                                vec![],
                                index_ty.clone(),
                            );
                            (v, gi.clone().add(&LinExpr::constant(m)).sub(&len_lin))
                        }
                        _ => {
                            let one =
                                self.materialise(&Typed::lit(LitVal::Int(1), index_ty.clone()));
                            let v = self.emit_typed(
                                Op::Arith {
                                    kind: ArithKind::Sub,
                                    ty: PrimTy::U64,
                                    mode: ArithMode::Wrap,
                                },
                                vec![ctx.hi, one],
                                vec![],
                                index_ty.clone(),
                            );
                            (v, len_lin.clone().sub(&LinExpr::constant(1)))
                        }
                    }
                };
                let before = self.regions[self.cur].instrs.len();
                let conn = self.regions[self.cur].id;
                let site = Some(CertSite {
                    region: conn,
                    instr: before,
                });
                self.obligation(
                    ObligationKind::Index,
                    self.make_goal(
                        idx_lin.clone().neg(),
                        &[],
                        "step neighbour index is non-negative".to_string(),
                    ),
                    span,
                    "lia",
                    site,
                );
                self.obligation(
                    ObligationKind::Index,
                    self.make_goal(
                        idx_lin.sub(&len_lin).add(&LinExpr::constant(1)),
                        &[],
                        "step neighbour index is within the field".to_string(),
                    ),
                    span,
                    "lia",
                    site,
                );
                self.emit_typed(
                    Op::Read {
                        ty: type_key(&col.elem_ty),
                    },
                    vec![base_op, idx_v],
                    vec![],
                    col.elem_ty.clone(),
                )
            }
        };
        let else_end = self.regions[self.cur].id;
        self.set_term(
            else_end,
            Terminator::Jmp {
                target: join,
                args: vec![else_v],
            },
        );
        self.cur = join_idx;
        self.hyps.assign(saved_hyps);
        self.ranges = saved_ranges;
        self.capture_region_context(join);
        Ok(Typed {
            op: Operand::Value(pv),
            ty: col.elem_ty.clone(),
            label: base_typed.label,
        })
    }

    fn lower_for(
        &mut self,
        var: &Ident,
        lo: &Expr,
        hi: &Expr,
        state: &[lattice_ast::surface::StateInit],
        inv: Option<&Expr>,
        body: &Block,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let lo_t = self.lower_expr(lo)?;
        let hi_t = self.lower_expr(hi)?;
        // §3.3: the induction variable is a `u64` index, and the head's guard is
        // `i < hi`. The bounds are converted once, before the head, so the guard
        // compares like with like — `for i in 0..n` with `n: u32` used to declare
        // a `u64` parameter and feed it an `i32`.
        let index_ty = path_type("u64", span);
        let lo_v = self.coerce_to(&lo_t, &index_ty);
        let hi_v = self.coerce_to(&hi_t, &index_ty);
        let lo_lin = lin_of(lo).unwrap_or_else(|| LinExpr::constant(0));
        let hi_lin = lin_of(hi).unwrap_or_else(|| LinExpr::var(format!("#v{hi_v}")));
        let mut slot_vals = Vec::new();
        let mut slot_names = Vec::new();
        for st in state {
            let expected = self.state_expected(st);
            let t = self.lower_expr_expected(&st.value, expected.as_ref())?;
            if let Some(ty) = &st.ty {
                self.check_typed(ty, &t, &st.value)?;
            }
            self.record_contract_alias(&st.name.name, &st.value);
            slot_vals.push(self.materialise(&t));
            slot_names.push((
                st.name.name.clone(),
                st.ty.clone().unwrap_or_else(|| t.ty.clone()),
            ));
        }
        // §3.3: the loop state is `(i, s…)` and the measure is the ghost `Int`
        // `hi - i`. The programmer's `inv` covers the state slots; the bounds on
        // `i` are the loop's own invariant, so they are conjoined here and the
        // entry obligation is stated under `lo <= hi` (an empty loop never
        // reaches its body, so it owes nothing on that path).
        let ivar = || {
            Expr::new(
                ExprKind::Path {
                    path: Path::single(var.clone()),
                    args: Vec::new(),
                },
                span,
            )
        };
        let cmp = |lhs: Expr, op: BinOp, rhs: Expr| {
            Expr::new(
                ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                span,
            )
        };
        let measure = cmp(hi.clone(), BinOp::Sub, ivar());
        let bounds = cmp(
            cmp(lo.clone(), BinOp::Le, ivar()),
            BinOp::And,
            cmp(ivar(), BinOp::Le, hi.clone()),
        );
        let full_inv = match inv {
            Some(i) => cmp(bounds, BinOp::And, i.clone()),
            None => bounds,
        };
        let mut init = BTreeMap::new();
        init.insert(var.name.clone(), lo.clone());
        for st in state {
            init.insert(st.name.name.clone(), st.value.clone());
        }
        let meas = (measure, Decay::Linear);
        self.fold_specs.push(FoldSpec {
            kind: "for",
            slots: std::iter::once(var.name.clone())
                .chain(state.iter().map(|st| st.name.name.clone()))
                .collect(),
            inv: Some(full_inv.clone()),
            meas: Some(meas.clone()),
            lets: Vec::new(),
            step: BTreeMap::new(),
            updates: Vec::new(),
            // Filled in once the body scope is open.
            body_depth: 0,
            body_region: 0,
            ambiguous: BTreeSet::new(),
            done_ty: None,
            function_result: self.function_tail_fold
                && self.fold_specs.is_empty()
                && matches!(self.ctx.last(), Some(Ctx::Fn)),
            carried: Vec::new(),
        });
        let entry_hyps = vec![lo_lin.clone().sub(&hi_lin)];
        self.loop_entry_obligations(
            Some(&full_inv),
            Some(&meas),
            &init,
            &entry_hyps,
            "lia",
            span,
            &format!("for {}", var.name),
        );
        let head = self.new_region("for.head");
        let body_r = self.new_region("for.body");
        let exit = self.new_region("for.exit");
        self.emit_void(
            Op::FoldBegin {
                decay: Decay::Linear,
                state_slots: (slot_vals.len() + 1) as u32,
            },
            vec![hi_v],
            vec![LitVal::Int(0)],
        );
        // An outer binding the body assigns is loop state too (D-64): the head
        // carries it so the next iteration and the code after the loop read what
        // the body assigned, exactly as for `while`.  The induction variable and
        // the declared state slots are not carried twice.
        let mut carried = self.loop_carried_locals(body);
        carried.retain(|(name, _)| name != &var.name && !slot_names.iter().any(|(n, _)| n == name));
        // Where each name lives now, i.e. before the head declares its own
        // parameters: that is the binding the code after the loop must read.
        let carried_home: Vec<Option<usize>> = carried
            .iter()
            .map(|(name, _)| self.binding_scope(name))
            .collect();
        let carried_init = self.snapshot_state(&carried);
        let mut args = vec![lo_v];
        args.extend(slot_vals.iter().copied());
        args.extend(carried_init);
        let pre_region = self.regions[self.cur].id;
        self.set_term(
            pre_region,
            Terminator::Jmp {
                target: head,
                args: args.clone(),
            },
        );
        // head parameters: `i` and the state slots
        self.cur = self.index_of(head);
        let iv = self.fresh_value();
        self.regions[self.cur]
            .params
            .push((iv, path_type("u64", span)));
        let mut state_params = Vec::new();
        for (_, ty) in &slot_names {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            state_params.push(pv);
        }
        let mut carried_params = Vec::new();
        for (_, ty) in &carried {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            carried_params.push(pv);
        }
        // guard: `i < hi`
        let guard = self.emit_to(
            head,
            Op::Cmp(lattice_ast::core::CmpPred::Lt),
            vec![iv, hi_v],
            vec![],
        );
        // The exit receives the state at the moment the guard failed, so the
        // branch has to pass it — an exit region with parameters and a branch
        // that passes none silently binds them to `()`.
        let mut exit_args = state_params.clone();
        exit_args.extend(carried_params.iter().copied());
        self.set_term(
            head,
            Terminator::Br {
                cond: guard,
                then_args: vec![],
                then_region: body_r,
                else_args: exit_args,
                else_region: exit,
            },
        );
        // body: `lo <= i < hi` and the invariant are the hypotheses; `i` itself
        // is not assignable (§3.3).
        let saved = self.hyps.clone();
        // The body guard is *strict*: `i < hi`, not `i <= hi`. As in the `while`
        // head, these facts are stated over the ghost variables the body uses, so
        // they are collected here and assumed after the body's entry definitions
        // have been dropped (D-76).
        let mut head_facts = vec![
            sub_const(LinExpr::var(ghost_name(&var.name)).sub(&hi_lin), -1),
            LinExpr::var(ghost_name(&var.name)).neg().add(&lo_lin),
        ];
        if let Some(cs) = constraints_of(&full_inv, true) {
            head_facts.extend(cs);
        }
        self.cur = self.index_of(body_r);
        self.push_scope();
        // A `for` body reasons about its own step as well; an outer binding the
        // body assigns has no entry value any more, only the head's bounds
        // (D-76, where the `while` head does the same).
        for (name, _) in &carried {
            self.invalidate_value_facts(name);
        }
        if let Some(spec) = self.fold_specs.last_mut() {
            spec.body_depth = self.env.len();
            spec.body_region = self.regions[self.cur].id;
        }
        self.declare(
            &var.name,
            path_type("u64", span),
            Operand::Value(iv),
            Label::Public,
            false,
        );
        self.push_binding_facts(&var.name, &index_ty);
        for (i, (name, ty)) in slot_names.iter().enumerate() {
            self.declare(
                name,
                ty.clone(),
                Operand::Value(state_params[i]),
                Label::Public,
                true,
            );
            // A `with (…)` slot is assigned by the body by contract, so the
            // §3.4 root rule is satisfied by the declaration itself (D-90).
            self.mark_mutable(name, true);
            self.push_binding_facts(name, ty);
        }
        for ((name, ty), pv) in carried.iter().zip(&carried_params) {
            // A carried local is the *same* binding seen from the body's scope,
            // so it inherits `mut` from the binding it shadows (§3.4): without
            // this a `let mut p` is writable in straight code and in `if`, but
            // not inside the loop that carries it (D-90).
            let mutable = self.lookup(name).is_some_and(|b| b.mutable);
            self.declare(name, ty.clone(), Operand::Value(*pv), Label::Public, true);
            if mutable {
                self.mark_mutable(name, true);
            }
            self.push_binding_facts(name, ty);
        }
        // The head's guard and invariant, restated over the body's bindings.
        self.hyps.extend(head_facts);
        // The induction hypotheses must include the actual types of the loop
        // parameters.  In particular, an unsigned accumulator cannot take a
        // negative value in a checked-arithmetic counterexample.
        let step_context = (self.hyps.clone(), self.ranges.clone());
        self.capture_region_context(body_r);
        self.fixed.push(var.name.clone());
        self.loop_state_args = {
            let mut v = vec![iv];
            v.extend(state_params.iter().copied());
            v
        };
        let body_result = self.lower_block(body);
        // Snapshot the slot *values* before the body scope is popped: the
        // bindings (and their SSA ids) live only there, and re-deriving them
        // afterwards produced a back edge with missing arguments — `LIR value …
        // is undefined` at run time.
        let state_after = self.snapshot_state(&slot_names);
        let carried_after = self.snapshot_state(&carried);
        self.fixed.pop();
        self.pop_scope();
        let _ = body_result?;
        // back edge: `i + 1` and the current values of the state slots.
        //
        // The constant is materialised as its own value: erasure reads operands only
        // (`Arith` is translated from `operands[0]` and `operands[1]`), so a literal
        // in `lits` silently dropped the instruction — `i` never advanced and the
        // loop ran on garbage.
        let one = self.emit(
            Op::Ghost {
                note: "const 1".into(),
            },
            vec![],
            vec![LitVal::Int(1)],
        );
        self.value_ty.insert(
            one,
            Type::new(
                TypeKind::Path {
                    path: Path::single(Ident::new("u64", span)),
                    args: Vec::new(),
                },
                span,
            ),
        );
        let one = self.emit(
            Op::Arith {
                kind: ArithKind::Add,
                ty: PrimTy::U64,
                mode: ArithMode::Wrap,
            },
            vec![iv, one],
            vec![],
        );
        let mut next_args = vec![one];
        next_args.extend(state_after.iter().copied());
        next_args.extend(carried_after);
        let recorded: BTreeMap<String, Expr> = self
            .fold_specs
            .last()
            .map(|s| s.step.clone())
            .unwrap_or_default();
        let mut step = BTreeMap::new();
        step.insert(
            var.name.clone(),
            cmp(
                ivar(),
                BinOp::Add,
                Expr::new(
                    ExprKind::Lit(Lit::Int {
                        value: 1,
                        suffix: None,
                    }),
                    span,
                ),
            ),
        );
        for (name, _) in &slot_names {
            // The state slot's value after the body: the assignment recorded
            // inside the loop, else the slot itself.
            let now = recorded.get(name).cloned().unwrap_or_else(|| {
                Expr::new(
                    ExprKind::Path {
                        path: Path::single(Ident::new(name.clone(), span)),
                        args: Vec::new(),
                    },
                    span,
                )
            });
            step.insert(name.clone(), now);
        }
        // The step obligations see the whole update, whatever the body left as
        // its terminator: a body that already jumps somewhere else still owes the
        // invariant and the measure.
        let unambiguous = self
            .fold_specs
            .last()
            .map(|s| s.ambiguous.is_empty())
            .unwrap_or(false);
        // `step_obligations` states both obligations over the whole iteration;
        // when a slot is assigned behind a branch the post-value is a join this
        // verifier cannot name, and the measure is reported as a skip instead of
        // being silently assumed.
        self.with_hypothesis_context(&step_context, |this| {
            if unambiguous {
                this.step_obligations(step.clone(), span);
            } else {
                this.decrease_obligation(&step, span);
            }
        });
        if !matches!(
            self.current_term(),
            Terminator::Ret(_, _)
                | Terminator::Jmp { .. }
                | Terminator::Stop(_)
                | Terminator::Yield(_)
        ) {
            let cur = self.regions[self.cur].id;
            self.set_term(
                cur,
                Terminator::Jmp {
                    target: head,
                    args: next_args,
                },
            );
        }
        self.fold_specs.pop();
        self.hyps.assign(saved);
        // exit
        self.cur = self.index_of(exit);
        let mut st_vals = Vec::new();
        for (_, ty) in &slot_names {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            st_vals.push(pv);
        }
        let mut carried_exit = Vec::new();
        for (_, ty) in &carried {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            carried_exit.push(pv);
        }
        self.rebind_carried(&carried_home, &carried, &carried_exit);
        let result = match st_vals.len() {
            0 => Typed::unit(span),
            1 => Typed {
                op: Operand::Value(st_vals[0]),
                ty: slot_names[0].1.clone(),
                label: Label::Public,
            },
            _ => {
                let tys: Vec<Type> = slot_names.iter().map(|(_, t)| t.clone()).collect();
                let v = self.emit(Op::Tuple(st_vals.len() as u32), st_vals.clone(), vec![]);
                Typed {
                    op: Operand::Value(v),
                    ty: Type::new(TypeKind::Tuple(tys), span),
                    label: Label::Public,
                }
            }
        };
        Ok(result)
    }

    /// Names a loop body assigns through a plain `name = value;` statement,
    /// collected through nested blocks, branches and inner loops.
    ///
    /// A `while`/`for` head carries its state slots (`with (…)`) as region
    /// parameters. An assignment to an *outer* binding is state too — the next
    /// iteration and the code after the loop must see it — so the body's
    /// assignments are scanned before the head is built. A name the body
    /// re-declares with `let` is not this loop's state: the shadow is
    /// iteration-local.
    fn loop_carried_locals(&self, body: &Block) -> Vec<(String, Type)> {
        let mut assigned = BTreeSet::new();
        // A body that writes an element of a vector has not assigned the vector:
        // the store goes through the handle and the binding keeps its value
        // (D-98). Carrying it anyway would thread a parameter through the loop
        // head for a local that never changed, and the head's `declare` then reads
        // as a shadowed `own` binding.
        assigned_names(
            body,
            &|place| self.is_vector_element_store(place),
            &mut assigned,
        );
        let mut declared = BTreeSet::new();
        declared_names(body, &mut declared);
        assigned
            .into_iter()
            .filter(|name| !declared.contains(name))
            .filter_map(|name| {
                let bind = self.lookup(&name)?;
                Some((name, bind.ty.clone()))
            })
            .collect()
    }

    /// Index of the innermost scope that binds `name`.
    ///
    /// A loop's own head parameters are declared into whatever scope happens to
    /// be current, and a nested loop sits inside scopes that disappear when its
    /// statement finishes. Rebinding the enclosing name to the loop's exit
    /// parameter must therefore remember *where* the name lived before the loop
    /// declared anything, or the write lands in a scope that is about to be
    /// popped and the code after the loop keeps the stale pre-loop value (D-64).
    fn binding_scope(&self, name: &str) -> Option<usize> {
        self.env.iter().rposition(|scope| scope.contains_key(name))
    }

    /// The current values of the innermost loop's carried locals, in head
    /// order.
    ///
    /// A `next` jumps to the head and a `done` to the exit, and both regions
    /// carry these locals as parameters: passing the body's values here is what
    /// makes the assignment visible to the following iteration and to the code
    /// after the loop (D-116).
    fn carried_args(&mut self) -> Vec<ValueId> {
        let carried = self
            .fold_specs
            .last()
            .map(|spec| spec.carried.clone())
            .unwrap_or_default();
        let mut args = Vec::new();
        for (name, _) in &carried {
            let Some(binding) = self.lookup(name).cloned() else {
                continue;
            };
            let value = match binding.op.clone() {
                Operand::Value(value) => value,
                Operand::Lit(_) => self.materialise(&Typed {
                    op: binding.op,
                    ty: binding.ty,
                    label: binding.label,
                }),
            };
            args.push(value);
        }
        args
    }

    /// Rebind the enclosing binding of a loop's carried local to the value the
    /// exit parameter holds, in the scope recorded by `binding_scope` before
    /// the loop declared its parameters.
    fn rebind_carried(
        &mut self,
        home: &[Option<usize>],
        carried: &[(String, Type)],
        exit: &[ValueId],
    ) {
        for (i, ((name, ty), pv)) in carried.iter().zip(exit).enumerate() {
            let Some(Some(home)) = home.get(i) else {
                continue;
            };
            if let Some(binding) = self
                .env
                .get_mut(*home)
                .and_then(|scope| scope.get_mut(name))
            {
                binding.op = Operand::Value(*pv);
                binding.ty = ty.clone();
            }
        }
    }

    #[allow(clippy::too_many_arguments)] // the lowering context is passed explicitly
    fn lower_while(
        &mut self,
        cond: &Expr,
        state: &[lattice_ast::surface::StateInit],
        meas: Option<&(Box<Expr>, String)>,
        inv: Option<&Expr>,
        init_by: Option<&lattice_ast::surface::Proof>,
        body: &Block,
        else_block: Option<&Block>,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let mut slot_vals = Vec::new();
        let mut slot_names = Vec::new();
        for st in state {
            let expected = self.state_expected(st);
            let t = self.lower_expr_expected(&st.value, expected.as_ref())?;
            if let Some(ty) = &st.ty {
                self.check_typed(ty, &t, &st.value)?;
            }
            self.record_contract_alias(&st.name.name, &st.value);
            slot_vals.push(self.materialise(&t));
            slot_names.push((
                st.name.name.clone(),
                st.ty.clone().unwrap_or_else(|| t.ty.clone()),
            ));
        }
        let head = self.new_region("while.head");
        let body_r = self.new_region("while.body");
        let exit = self.new_region("while.exit");
        let decay = match meas.map(|(_, d)| d.as_str()) {
            Some("HALF") | Some("half") => Decay::Half,
            _ => Decay::Linear,
        };
        // A `while` owes the same obligations as a `fold`: the invariant at
        // entry, the measure non-negative, and per iteration the invariant
        // preserved plus the measure decreased (§3.3, "`while` lowers
        // analogously with its declared measure and invariant"). They used to be
        // skipped entirely: `inv` was bound to `_inv` and the only obligation was
        // a context-free `-m <= 0` emitted in the exit region.
        let meas_spec = meas.map(|(m, _)| ((**m).clone(), decay));
        let mut init = BTreeMap::new();
        for st in state {
            init.insert(st.name.name.clone(), st.value.clone());
        }
        self.fold_specs.push(FoldSpec {
            kind: "while",
            slots: state.iter().map(|st| st.name.name.clone()).collect(),
            inv: inv.cloned(),
            meas: meas_spec.clone(),
            lets: Vec::new(),
            step: BTreeMap::new(),
            updates: Vec::new(),
            body_depth: 0,
            body_region: 0,
            ambiguous: BTreeSet::new(),
            done_ty: None,
            function_result: self.function_tail_fold
                && self.fold_specs.is_empty()
                && matches!(self.ctx.last(), Some(Ctx::Fn)),
            carried: Vec::new(),
        });
        let entry_hyps = constraints_of(cond, true).unwrap_or_default();
        self.loop_entry_obligations(
            inv,
            meas_spec.as_ref(),
            &init,
            &entry_hyps,
            &proof_tactic(init_by),
            span,
            "while",
        );
        // §4.2 mutation reaches an outer binding from inside the body, so the
        // head has to carry that binding: the next iteration's condition and the
        // code after the loop must both read what the body assigned.  These are
        // not the loop's declared state slots (`with (…)` is the contract-visible
        // form) — they are threaded without joining the proof obligations — but
        // they are parameters, not a stale pre-loop binding.  Without this the
        // value read after the loop came from inside the body region and the
        // entry edge of the head passed it in a circle (D-64).
        let carried = self.loop_carried_locals(body);
        let carried_home: Vec<Option<usize>> = carried
            .iter()
            .map(|(name, _)| self.binding_scope(name))
            .collect();
        let carried_init = self.snapshot_state(&carried);
        self.emit_void(
            Op::FoldBegin {
                decay,
                state_slots: slot_vals.len() as u32,
            },
            vec![],
            vec![],
        );
        let pre = self.regions[self.cur].id;
        let mut init_args = slot_vals.clone();
        init_args.extend(carried_init);
        self.set_term(
            pre,
            Terminator::Jmp {
                target: head,
                args: init_args,
            },
        );
        self.cur = self.index_of(head);
        let mut params = Vec::new();
        for (_, ty) in &slot_names {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            params.push(pv);
        }
        let mut carried_params = Vec::new();
        for (_, ty) in &carried {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            carried_params.push(pv);
        }
        // condition is evaluated in the head every iteration
        for (name, ty) in &slot_names {
            if let Some(pos) = slot_names.iter().position(|(n, _)| n == name) {
                self.declare(
                    name,
                    ty.clone(),
                    Operand::Value(params[pos]),
                    Label::Public,
                    true,
                );
                // The slot is what the body's step clause assigns (D-90).
                self.mark_mutable(name, true);
            }
        }
        for ((name, ty), pv) in carried.iter().zip(&carried_params) {
            // A carried local is the *same* binding seen from the body's scope,
            // so it inherits `mut` from the binding it shadows (§3.4): without
            // this a `let mut p` is writable in straight code and in `if`, but
            // not inside the loop that carries it (D-90).
            let mutable = self.lookup(name).is_some_and(|b| b.mutable);
            self.declare(name, ty.clone(), Operand::Value(*pv), Label::Public, true);
            if mutable {
                self.mark_mutable(name, true);
            }
            self.push_binding_facts(name, ty);
        }
        let c = self.lower_expr(cond)?;
        self.check_typed(&path_type("bool", span), &c, cond)?;
        let cval = self.materialise(&c);
        let mut exit_args = params.clone();
        exit_args.extend(carried_params.iter().copied());
        // The branch leaves from wherever the condition ended, not from
        // the head: a short-circuit `&&`/`||` (or an if-expression)
        // condition splits the head region and sets the head's own
        // terminator to reach its eval/join regions, and overwriting it
        // here orphaned them — the loop head then branched on a join
        // parameter no edge fed, and the body never ran (D-125). This is
        // the same shape `lower_if` uses after its condition.
        let cond_end = self.regions[self.cur].id;
        self.set_term(
            cond_end,
            Terminator::Br {
                cond: cval,
                then_args: vec![],
                then_region: body_r,
                else_args: exit_args,
                else_region: exit,
            },
        );
        let saved = self.hyps.clone();
        // The head's context — the guard and the declared invariant — is stated
        // over the same ghost variables the body will use, so it is collected here
        // and assumed *after* the body's definitions have been dropped (D-76).
        let mut head_facts: Vec<LinExpr> = Vec::new();
        if let Some(cs) = constraints_of(cond, true) {
            head_facts.extend(cs);
        }
        if let Some(inv_expr) = inv {
            if let Some(cs) = constraints_of(inv_expr, true) {
                head_facts.extend(cs);
            }
        }
        self.cur = self.index_of(body_r);
        self.push_scope();
        // §3.3: the body reasons about the state of *this* step, not about the
        // state on entry to the loop. `let mut i = 0u8` before the loop defines `i`
        // at the entry edge only; carrying that definition into the body made `i`
        // literally zero there, so every range check inside the body was proved
        // from a value the body never had (`i * 3u8` was `0 * 3`) — accepted
        // vacuously, while the same code outside a loop trapped (D-76). The
        // definitions of the bindings the body assigns are dropped here; the head's
        // guard and invariant, which are about the same variables, come back below,
        // so `i = i + 1u8` stays provable from `i < n`.
        for (name, _) in &carried {
            self.invalidate_value_facts(name);
        }
        if let Some(spec) = self.fold_specs.last_mut() {
            spec.body_depth = self.env.len();
            spec.body_region = self.regions[self.cur].id;
        }
        for (i, (name, ty)) in slot_names.iter().enumerate() {
            self.declare(
                name,
                ty.clone(),
                Operand::Value(params[i]),
                Label::Public,
                true,
            );
            // The slot is what the body's step clause assigns (D-90).
            self.mark_mutable(name, true);
            // A loop parameter is a new binding, not an unconstrained integer.
            // Keep its type range in the induction hypotheses as well as in the
            // body; otherwise an unsigned slot can take a negative counterexample.
            self.push_binding_facts(name, ty);
        }
        for ((name, ty), pv) in carried.iter().zip(&carried_params) {
            // A carried local is the *same* binding seen from the body's scope,
            // so it inherits `mut` from the binding it shadows (§3.4): without
            // this a `let mut p` is writable in straight code and in `if`, but
            // not inside the loop that carries it (D-90).
            let mutable = self.lookup(name).is_some_and(|b| b.mutable);
            self.declare(name, ty.clone(), Operand::Value(*pv), Label::Public, true);
            if mutable {
                self.mark_mutable(name, true);
            }
            self.push_binding_facts(name, ty);
        }
        // The head's facts, restated over the bindings the body just received.
        self.hyps.extend(head_facts);
        // Capture the incoming state after adding the slot ranges.  The step
        // obligations are proved over this context, not over facts produced by
        // assignments later in the body.
        let step_context = (self.hyps.clone(), self.ranges.clone());
        self.capture_region_context(body_r);
        let body_res = self.lower_block(body);
        // See `lower_for`: the assignments and the slot values live at the body's
        // scope depth, so both are captured before the scope goes away.
        let recorded: BTreeMap<String, Expr> = self
            .fold_specs
            .last()
            .map(|s| s.step.clone())
            .unwrap_or_default();
        let state_after = self.snapshot_state(&slot_names);
        // The carried locals' values after one iteration, read while the body's
        // bindings still exist: they are the back edge's copy of what the body
        // assigned.
        let carried_after = self.snapshot_state(&carried);
        self.pop_scope();
        let _ = body_res?;
        let step: BTreeMap<String, Expr> = slot_names
            .iter()
            .map(|(name, _)| {
                let now = recorded.get(name).cloned().unwrap_or_else(|| {
                    Expr::new(
                        ExprKind::Path {
                            path: Path::single(Ident::new(name.clone(), span)),
                            args: Vec::new(),
                        },
                        span,
                    )
                });
                (name.clone(), now)
            })
            .collect();
        let unambiguous = self
            .fold_specs
            .last()
            .map(|s| s.ambiguous.is_empty())
            .unwrap_or(false);
        self.with_hypothesis_context(&step_context, |this| {
            if unambiguous {
                this.step_obligations(step.clone(), span);
            } else {
                this.decrease_obligation(&step, span);
            }
        });
        if !matches!(
            self.current_term(),
            Terminator::Ret(_, _)
                | Terminator::Jmp { .. }
                | Terminator::Stop(_)
                | Terminator::Yield(_)
        ) {
            let mut next = state_after.clone();
            next.extend(carried_after);
            let cur = self.regions[self.cur].id;
            self.set_term(
                cur,
                Terminator::Jmp {
                    target: head,
                    args: next,
                },
            );
        }
        self.fold_specs.pop();
        self.hyps.assign(saved);
        self.cur = self.index_of(exit);
        // The exit receives the state the guard rejected, so it declares the same
        // parameters the head passes; a carried local's parameter is what the
        // code after the loop reads.
        for (_, ty) in &slot_names {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
        }
        let mut carried_exit = Vec::new();
        for (_, ty) in &carried {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            carried_exit.push(pv);
        }
        self.rebind_carried(&carried_home, &carried, &carried_exit);
        // else block runs when the condition became false
        let mut result = Typed::unit(span);
        if let Some(eb) = else_block {
            result = self.lower_block(eb)?;
        }
        Ok(result)
    }

    fn state_expected(&self, st: &lattice_ast::surface::StateInit) -> Option<Type> {
        if let Some(ty) = &st.ty {
            return Some(ty.clone());
        }
        if matches!(
            &st.value.kind,
            ExprKind::Lit(Lit::Int { suffix: None, .. } | Lit::Float { suffix: None, .. })
        ) {
            return self
                .expected
                .as_ref()
                .filter(|ty| scalar_primitive(ty).is_some())
                .cloned();
        }
        None
    }

    fn lower_fold(
        &mut self,
        state: &[lattice_ast::surface::StateInit],
        meas: Option<&(Box<Expr>, String)>,
        inv: Option<&Expr>,
        init_by: Option<&lattice_ast::surface::Proof>,
        body: &Block,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let mut slot_vals = Vec::new();
        let mut slot_tys = Vec::new();
        for st in state {
            let expected = self.state_expected(st);
            let t = self.lower_expr_expected(&st.value, expected.as_ref())?;
            if let Some(ty) = &st.ty {
                self.check_typed(ty, &t, &st.value)?;
            }
            self.record_contract_alias(&st.name.name, &st.value);
            slot_vals.push(self.materialise(&t));
            slot_tys.push((
                st.name.name.clone(),
                st.ty.clone().unwrap_or_else(|| t.ty.clone()),
            ));
        }
        // An outer binding the body assigns is loop state too (D-116). The
        // explicit `fold` used to record the assignment for the proof and then
        // drop it at the back edge and at the exit: the iteration after it and
        // the code after the loop read the pre-loop value, which is a silently
        // wrong answer (`let mut total = 0; fold … { total = total + 1; next … }
        // … total` answered `0`). `for`/`while` already carry these (D-64); the
        // head of a `fold` now does the same, so the name has one value on every
        // path — the body's.
        let mut carried = self.loop_carried_locals(body);
        carried.retain(|(name, _)| !slot_tys.iter().any(|(n, _)| n == name));
        // Where each name lives *before* the head declares its parameters: that
        // is the binding the code after the loop reads (D-64).
        let carried_home: Vec<Option<usize>> = carried
            .iter()
            .map(|(name, _)| self.binding_scope(name))
            .collect();
        let carried_init = self.snapshot_state(&carried);
        let decay = match meas.map(|(_, d)| d.as_str()) {
            Some("HALF") | Some("half") => Decay::Half,
            _ => Decay::Linear,
        };
        // What the body must discharge: the invariant at entry, the measure
        // non-negative under the invariant, and (at each `next`) preservation
        // plus decrease. The invariant is only assumed *after* it is checked at
        // entry, so the rule is the usual induction, not a wish.
        let slot_names: Vec<String> = state.iter().map(|st| st.name.name.clone()).collect();
        if let Some(inv_expr) = inv {
            if !loop_invariant_supported(inv_expr) {
                self.reject_unsupported_contract(
                    span,
                    "fold invariant is not in the linear fragment".into(),
                );
            } else {
                // Prove the actual contract expression, including quantified
                // and implication components.  Unsupported syntax was rejected
                // above rather than being hidden by a constant-folded entry case.
                let mut map = BTreeMap::new();
                for st in state {
                    map.insert(st.name.name.clone(), st.value.clone());
                }
                let at_entry = subst(inv_expr, &map);
                let tactic = proof_tactic(init_by);
                if !self.prove_contract_expr(
                    &at_entry,
                    true,
                    &[],
                    span,
                    "loop invariant holds at entry",
                    &tactic,
                ) {
                    self.reject_unsupported_contract(
                        span,
                        "fold invariant is not in the linear fragment".into(),
                    );
                }
            }
        }
        if let Some((m, _)) = meas {
            let inv_hyps = inv.map(|e| self.loop_linear_hyps(e)).unwrap_or_default();
            self.with_loop_invariant(inv, |this| match lin_div_in_context(m, &inv_hyps) {
                Some((lin, ax)) => {
                    let g = this.make_goal(
                        lin.neg(),
                        &inv_hyps.iter().cloned().chain(ax).collect::<Vec<_>>(),
                        "fold measure non-negative under the invariant".to_string(),
                    );
                    this.obligation(ObligationKind::Progress, g, span, "lia", None);
                }
                None => this.reject_unsupported_contract(span, "fold measure is not linear".into()),
            });
        }
        self.fold_specs.push(FoldSpec {
            kind: "fold",
            slots: slot_names,
            inv: inv.cloned(),
            meas: meas.map(|(m, _)| ((**m).clone(), decay)),
            lets: Vec::new(),
            step: BTreeMap::new(),
            updates: Vec::new(),
            body_depth: 0,
            body_region: 0,
            ambiguous: BTreeSet::new(),
            done_ty: None,
            function_result: self.function_tail_fold
                && self.fold_specs.is_empty()
                && matches!(self.ctx.last(), Some(Ctx::Fn)),
            carried: carried.clone(),
        });
        let head = self.new_region("fold.head");
        let body_r = self.new_region("fold.body");
        let exit = self.new_region("fold.exit");
        self.emit_void(
            Op::FoldBegin {
                decay,
                state_slots: slot_vals.len() as u32,
            },
            vec![],
            vec![],
        );
        let pre = self.regions[self.cur].id;
        let mut entry_args = slot_vals.clone();
        entry_args.extend(carried_init);
        self.set_term(
            pre,
            Terminator::Jmp {
                target: head,
                args: entry_args,
            },
        );
        self.cur = self.index_of(head);
        let mut params = Vec::new();
        for (_, ty) in &slot_tys {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            params.push(pv);
        }
        let mut carried_params = Vec::new();
        for (_, ty) in &carried {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            carried_params.push(pv);
        }
        self.set_term(
            head,
            Terminator::Jmp {
                target: body_r,
                args: vec![],
            },
        );
        self.cur = self.index_of(body_r);
        self.push_scope();
        if let Some(spec) = self.fold_specs.last_mut() {
            spec.body_depth = self.env.len();
            spec.body_region = self.regions[self.cur].id;
        }
        for (i, (name, ty)) in slot_tys.iter().enumerate() {
            self.declare(
                name,
                ty.clone(),
                Operand::Value(params[i]),
                Label::Public,
                true,
            );
            // A fold slot is assigned by the body by contract (`next i = …` and
            // the implicit back edge), so the declaration itself is the §3.4
            // permission (D-90).
            self.mark_mutable(name, true);
        }
        // A carried local is the *same* binding seen from the body's scope, so
        // it inherits `mut` from the binding it shadows (D-90): without this a
        // `let mut total` is writable everywhere except inside the loop that
        // carries it. Its entry value is gone — the head parameter is the
        // body's value (D-76).
        for ((name, ty), pv) in carried.iter().zip(&carried_params) {
            self.invalidate_value_facts(name);
            let mutable = self.lookup(name).is_some_and(|b| b.mutable);
            self.declare(name, ty.clone(), Operand::Value(*pv), Label::Public, true);
            if mutable {
                self.mark_mutable(name, true);
            }
        }
        // The slots' own ranges (an unsigned slot is `>= 0`) so that a
        // counterexample reads `i=0, n=0` rather than `i=-1`, and so the
        // decrease goal is not proved by a spurious negative state.
        let saved_hyps = self.hyps.len();
        for (name, ty) in slot_tys.iter().chain(carried.iter()) {
            self.push_binding_facts(name, ty);
        }
        if let Some(inv) = inv {
            self.hyps.extend(self.loop_linear_hyps(inv));
        }
        self.capture_region_context(body_r);
        let saved_ctx = self.ctx.clone();
        self.ctx.push(Ctx::Fold);
        let prev_head = self.loop_head;
        let prev_exit = self.loop_exit;
        self.loop_head = Some(head);
        self.loop_exit = Some(exit);
        let body_res = self.with_loop_invariant(inv, |this| this.lower_block(body));
        let state_after = self.snapshot_state(&slot_tys);
        let carried_after = self.snapshot_state(&carried);
        let current = self.regions[self.cur].id;
        let barriers: Vec<RegionId> = [self.loop_head, self.loop_exit]
            .into_iter()
            .flatten()
            .collect();
        let reachable = self.region_reaches(body_r, current, &barriers);
        let implicit_back_edge = reachable
            && !matches!(
                self.current_term(),
                Terminator::Ret(_, _)
                    | Terminator::Jmp { .. }
                    | Terminator::Stop(_)
                    | Terminator::Yield(_)
            );
        if implicit_back_edge {
            self.fold_fallthrough_step(span);
        }
        let done_ty = self.fold_specs.last().and_then(|s| s.done_ty.clone());
        self.ctx = saved_ctx;
        self.loop_head = prev_head;
        self.loop_exit = prev_exit;
        self.pop_scope();
        self.hyps.truncate(saved_hyps);
        let _ = body_res?;
        let done_ty = done_ty.or_else(|| self.fold_specs.last().and_then(|s| s.done_ty.clone()));
        let done_paths = self.fold_done_paths.remove(&exit).unwrap_or_default();
        self.fold_specs.pop();
        if implicit_back_edge {
            // Falling off the body end repeats with the current state, not
            // with the old head parameters.  Ordinary assignments therefore
            // have both a runtime effect and a checked proof obligation.
            let cur = self.regions[self.cur].id;
            let mut back_args = state_after;
            back_args.extend(carried_after);
            self.set_term(
                cur,
                Terminator::Jmp {
                    target: head,
                    args: back_args,
                },
            );
        }
        self.cur = self.index_of(exit);
        let result_ty = done_ty.unwrap_or_else(|| Type::unit(span));
        let pv = self.fresh_value();
        if !done_paths.is_empty() {
            self.fold_results.insert(pv, done_paths);
        }
        self.regions[self.cur].params.push((pv, result_ty.clone()));
        // The exit parameters come after the result, in head order, so every
        // `done` passes its own values and the code after the loop reads them.
        let mut carried_exit = Vec::new();
        for (_, ty) in &carried {
            let cv = self.fresh_value();
            self.regions[self.cur].params.push((cv, ty.clone()));
            carried_exit.push(cv);
        }
        self.rebind_carried(&carried_home, &carried, &carried_exit);
        Ok(Typed {
            op: Operand::Value(pv),
            ty: result_ty,
            label: Label::Public,
        })
    }

    /// Match a result pattern to the expression produced by a `done` path.
    /// Only path components can be renamed soundly: an arbitrary expression
    /// does not provide a name for substituting through the path's hypotheses.
    fn fold_result_bindings(
        pattern: &Pattern,
        value: &Expr,
        map: &mut BTreeMap<String, String>,
    ) -> bool {
        match pattern {
            Pattern::Bind(id) | Pattern::Own(id) | Pattern::Ref(id) => {
                if let Some(old) = contract_path_name(value) {
                    if map.get(&old).is_some_and(|new| new != &id.name) {
                        return false;
                    }
                    map.insert(old, id.name.clone());
                }
                true
            }
            Pattern::Wild(_) => true,
            Pattern::Tuple(patterns, _) => {
                let ExprKind::Tuple(values) = &value.kind else {
                    return false;
                };
                if patterns.len() != values.len() {
                    return false;
                }
                for (pattern, value) in patterns.iter().zip(values) {
                    if !Self::fold_result_bindings(pattern, value, map) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }

    /// Transfer facts from a fold's `done` paths to the bindings of its
    /// result.  A fact mentioning a local that is not represented by the
    /// result is dropped.  With multiple exits, only identical transferred
    /// facts are retained, so no path-specific guard or update is assumed at
    /// the join.  This is deliberately weaker than inventing a postcondition
    /// for an arbitrary fold expression.
    fn record_fold_result_facts(&mut self, pattern: &Pattern, typed: &Typed) {
        let Operand::Value(result) = typed.op.clone() else {
            return;
        };
        let Some(done_paths) = self.fold_results.get(&result).cloned() else {
            return;
        };
        if done_paths.is_empty() {
            return;
        }
        let mut contexts = Vec::new();
        for done in done_paths {
            let mut map = BTreeMap::new();
            if !Self::fold_result_bindings(pattern, &done.value, &mut map) {
                return;
            }
            // Sequential ghost renaming is safe only when no replacement is
            // itself a source name that a later rename could capture.
            if map.keys().any(|old| map.values().any(|new| new == old)) {
                return;
            }
            let replacement: BTreeMap<String, Expr> = map
                .iter()
                .map(|(old, new)| (old.clone(), contract_path(new.clone(), done.value.span)))
                .collect();
            let mapped: BTreeSet<String> = map.keys().cloned().collect();
            let unmapped: BTreeSet<String> =
                done.local_names.difference(&mapped).cloned().collect();
            let mut hyps = Vec::new();
            for hyp in done.hyps {
                let mut hyp = hyp;
                for (old, new) in &map {
                    hyp = rename_ghost_expr(&hyp, old, new);
                }
                if hyp
                    .coeffs
                    .keys()
                    .any(|key| unmapped.iter().any(|name| ghost_mentions(key, name)))
                {
                    continue;
                }
                hyps.push(hyp);
            }
            let mut ranges = BTreeMap::new();
            for (key, range) in done.ranges {
                let mut key = key;
                for (old, new) in &map {
                    key = rename_ghost_symbol(&key, old, new);
                }
                if unmapped.iter().any(|name| ghost_mentions(&key, name)) {
                    continue;
                }
                ranges.insert(key, range);
            }
            let mut invariants = Vec::new();
            for invariant in done.loop_invariants {
                let invariant = subst(&invariant, &replacement);
                if expr_mentions_any(&invariant, &unmapped) {
                    continue;
                }
                invariants.push(invariant);
            }
            contexts.push((hyps, ranges, invariants));
        }
        if contexts.is_empty() {
            return;
        }
        let mut common_hyps = contexts[0].0.clone();
        let mut common_ranges = contexts[0].1.clone();
        let mut common_invariants = contexts[0].2.clone();
        for (_, ranges, _) in &contexts[1..] {
            common_ranges.retain(|key, range| ranges.get(key) == Some(range));
        }
        for (hyps, _, _) in &contexts[1..] {
            common_hyps.retain(|hyp| hyps.contains(hyp));
        }
        for (_, _, invariants) in &contexts[1..] {
            common_invariants.retain(|inv| invariants.contains(inv));
        }
        for hyp in common_hyps {
            if !self.hyps.contains(&hyp) {
                self.hyps.push(hyp);
            }
        }
        for (key, range) in common_ranges {
            self.ranges.entry(key).or_insert(range);
        }
        for invariant in common_invariants {
            if !self.loop_invariants.contains(&invariant) {
                self.loop_invariants.push(invariant);
            }
        }
    }

    /// Remember a `let` inside a `fold` body as a definition, and assume it.
    ///
    /// The equality is assumed rather than proved: the binding was just created
    /// from that expression, so it holds by construction; what the verifier
    /// needs is the *link*, so that a later `a[mid]` can be bounded.
    fn record_fold_let(
        &mut self,
        pattern: &Pattern,
        value: &Expr,
        ty: &Type,
        rebound: &BTreeMap<String, String>,
    ) {
        let value = retired_value_expr(value, rebound);
        let value = &value;
        let Some(name) = (match pattern {
            Pattern::Bind(id) | Pattern::Own(id) | Pattern::Ref(id) => Some(id.name.clone()),
            _ => None,
        }) else {
            return;
        };
        let depth = self.env.len();
        if let Some(spec) = self.fold_specs.last_mut() {
            spec.lets.push((name.clone(), value.clone(), depth));
        }
        // The context is only needed to decide the sign of a division, and it is
        // a full copy of the hypothesis list: building it for every `let` — which
        // the previous version did — made the cost of lowering follow the length
        // of the function (D-72). It is built only when the initialiser actually
        // contains a division.
        let rewritten = if expr_has_division(value) {
            let division_contexts: Vec<Vec<LinExpr>> = self
                .require_cases
                .iter()
                .map(|case| {
                    self.hyps
                        .iter()
                        .cloned()
                        .chain(case.iter().cloned())
                        .collect()
                })
                .collect();
            lin_div_in_contexts(value, &division_contexts)
        } else {
            None
        };
        if let Some((lin, axioms)) = rewritten {
            self.hyps.extend(axioms);
            let v = LinExpr::var(ghost_name(&name));
            if let (Some(lin_v), Some(v_lin)) = (lin.clone().checked_sub(&v), v.checked_sub(&lin)) {
                self.hyps.push(lin_v);
                self.hyps.push(v_lin);
            }
        }
        self.push_binding_facts(&name, ty);
    }

    /// Remember `s = e` for the enclosing loop, so its step obligation can be
    /// stated over the same variables as its invariant.
    fn record_state_assign(&mut self, name: &str, value: &Expr, span: Span) {
        // A local `let` may shadow a state slot.  Assignments to that local
        // are not updates of the loop's back-edge state.
        if !self.lookup(name).is_some_and(|binding| binding.is_state) {
            return;
        }
        // An inner loop cannot silently update an outer loop's state: the
        // outer induction hypothesis and back-edge update map would otherwise
        // describe different values.  Reject this unsupported nested mutation
        // instead of dropping the outer preservation obligation.
        if self.fold_specs.len() > 1
            && self.fold_specs[..self.fold_specs.len() - 1]
                .iter()
                .any(|spec| spec.slots.iter().any(|slot| slot == name))
        {
            self.reject_unsupported_contract(
                span,
                "assignment to an outer loop state slot inside a nested loop".into(),
            );
            return;
        }
        self.remember_quantifier_candidates(value);
        let _depth = self.env.len();
        let region = self.regions[self.cur].id;
        let expanded = self.expanded_lets();
        if let Some(spec) = self.fold_specs.last_mut() {
            if spec.slots.iter().any(|s| s == name) {
                if region != spec.body_region {
                    // Keep the old conservative marker for for/while.  An
                    // explicit fold resolves these records per CFG path below.
                    spec.ambiguous.insert(name.to_string());
                }
                let next = subst(value, &expanded);
                if spec.kind == "fold" {
                    // Do not compose through the global `step` map here: it
                    // contains assignments from sibling arms.  The source-
                    // ordered records are composed only after path selection.
                    spec.updates.push(StateUpdate {
                        name: name.to_string(),
                        value: next.clone(),
                        region,
                    });
                }
                spec.step.insert(name.to_string(), next);
            }
        }
    }

    /// The current SSA values of a loop's state slots, as the back edge needs
    /// them. Must be called while the body scope is still open.
    /// Literal-valued bindings an arm changed have to become values *inside that
    /// arm*, before control leaves it: the join merges values, not literals, and
    /// materialising afterwards would put the constant in the wrong region.
    fn retype_literal(&mut self, value: ValueId, ty: &Type) {
        self.value_ty.insert(value, ty.clone());
        for r in &mut self.regions {
            if let Some(i) = r.instrs.iter_mut().find(|i| i.result == Some(value)) {
                if is_float(ty) && matches!(i.op, Op::Ghost { .. }) {
                    let n = match i.lits.first() {
                        Some(LitVal::Int(n)) => Some(*n),
                        _ => None,
                    };
                    if let Some(n) = n {
                        i.lits[0] = LitVal::Float(n as f64);
                    }
                }
            }
        }
    }

    fn materialise_arm_literals(&mut self, base: &[BTreeMap<String, Bind>]) {
        let mut updates: Vec<(usize, String, ValueId)> = Vec::new();
        for (i, scope) in base.iter().enumerate() {
            for (name, before) in scope {
                let Some(now) = self.env.get(i).and_then(|s| s.get(name)).cloned() else {
                    continue;
                };
                if now.op == before.op || !matches!(now.op, Operand::Lit(_)) {
                    continue;
                }
                if matches!(now.op, Operand::Lit(LitVal::Unit)) {
                    continue;
                }
                let t = Typed {
                    op: now.op.clone(),
                    ty: now.ty.clone(),
                    label: now.label,
                };
                let v = self.materialise(&t);
                updates.push((i, name.clone(), v));
            }
        }
        for (i, name, v) in updates {
            if let Some(b) = self.env.get_mut(i).and_then(|s| s.get_mut(&name)) {
                b.op = Operand::Value(v);
                b.moved = false;
            }
        }
    }

    fn snapshot_state(&mut self, slots: &[(String, Type)]) -> Vec<ValueId> {
        let mut out = Vec::new();
        for (name, _) in slots {
            if let Some(b) = self.lookup(name) {
                let op = b.op.clone();
                let ty = b.ty.clone();
                let label = b.label;
                match op {
                    Operand::Value(v) => out.push(v),
                    Operand::Lit(_) => {
                        let lv = self.materialise(&Typed { op, ty, label });
                        out.push(lv);
                    }
                }
            }
        }
        out
    }

    /// The invariant-preservation part of a loop's step, checked *at the
    /// assignment* rather than at the back edge.
    ///
    /// For `for`/`while` the state changes through `s = e;` statements, possibly
    /// inside branches; the rule is then per assignment site, under the path
    /// conditions in force there. That is both more precise than substituting at
    /// the back edge and the only sound option when a slot is assigned under a
    /// conditional (where the post-value is a join this verifier cannot name).
    fn preserve_inv_at_assign(&mut self, name: &str, _value: &Expr, span: Span) {
        let Some(spec) = self.fold_specs.last() else {
            return;
        };
        if !self.lookup(name).is_some_and(|binding| binding.is_state) {
            return;
        }
        if spec.kind == "fold" || !spec.slots.iter().any(|s| s == name) {
            return;
        }
        // An unconditional assignment is checked once, at the back edge, over the
        // *whole* state update: `i = i + 1; k = k - 1;` preserves `i + k == n`,
        // but the first assignment alone does not, so per-statement checking
        // would reject a correct loop. A conditional assignment has no such
        // composite, and is checked here, under its path conditions.
        if !spec.ambiguous.contains(name) {
            return;
        }
        let kind = spec.kind;
        let inv = spec.inv.clone();
        let lets = self.expanded_lets();
        if let Some(inv_expr) = inv {
            let after = subst(&inv_expr, &lets);
            match constraint_goals_of_div(&after, true) {
                Some((cs, axioms)) => {
                    self.emit_constraint_goals(
                        cs,
                        &axioms,
                        span,
                        &format!("{kind} invariant is preserved"),
                        "lia",
                    );
                }
                None => self.reject_unsupported_contract(
                    span,
                    format!("{kind} invariant is not in the linear fragment"),
                ),
            }
        }
    }

    /// The measure part of a loop's step, at the back edge.
    ///
    /// Skipped (and recorded as a skip) when a slot the measure depends on is
    /// assigned under a conditional: the post-value is a join, not an expression.
    fn decrease_obligation(&mut self, map: &BTreeMap<String, Expr>, span: Span) {
        let Some(spec) = self.fold_specs.last() else {
            return;
        };
        let kind = spec.kind;
        let (Some((m, decay)), meas_vars) = (spec.meas.clone(), spec.meas_vars()) else {
            return;
        };
        if meas_vars.iter().any(|v| spec.ambiguous.contains(v)) {
            self.reject_unsupported_contract(
                span,
                format!("{kind} measure touches conditionally assigned state"),
            );
            return;
        }
        let inv_hyps = spec
            .inv
            .clone()
            .and_then(|e| constraints_of(&e, true))
            .unwrap_or_default();
        let after = subst(&m, map);
        let (Some((before_lin, ax0)), Some((after_lin, ax1))) = (
            lin_div_in_context(&m, &inv_hyps),
            lin_div_in_context(&after, &inv_hyps),
        ) else {
            self.reject_unsupported_contract(span, format!("{kind} measure is not linear"));
            return;
        };
        let concl = match decay {
            Decay::Half => after_lin.scale(2).sub(&before_lin),
            Decay::Linear => after_lin.sub(&before_lin).add(&LinExpr::constant(1)),
        };
        let mut hyps = inv_hyps;
        hyps.extend(ax0);
        hyps.extend(ax1);
        let g = self.make_goal(concl, &hyps, format!("{kind} measure decreases"));
        self.obligation(ObligationKind::Progress, g, span, "lia", None);
    }

    /// The two obligations a `fold` step owes: the invariant survives the
    /// `next` assignment, and the measure decreases w.r.t. the declared decay.
    ///
    /// Emitted *here* rather than at the end of the loop, because this is the
    /// only point where the path hypotheses are in force: the `next` sits inside
    /// `if i < n`, so `i < n` is a legitimate hypothesis for `i + 1 <= n`.
    fn fold_step(&mut self, assigns: &[lattice_ast::surface::NamedAssign], span: Span) {
        self.fold_step_inner(assigns, span, false);
    }

    /// A body that falls through also takes the back edge.  Check that edge
    /// with an empty explicit update; in particular, an unchanged positive
    /// measure must not be accepted merely because there was no `next` statement.
    fn fold_fallthrough_step(&mut self, span: Span) {
        self.fold_step_inner(&[], span, true);
    }

    fn fold_step_inner(
        &mut self,
        assigns: &[lattice_ast::surface::NamedAssign],
        span: Span,
        implicit_back_edge: bool,
    ) {
        let Some(spec) = self.fold_specs.last() else {
            return;
        };
        let slots = spec.slots.clone();
        let updates = spec.updates.clone();
        let body = spec.body_region;
        let current = self.regions[self.cur].id;
        let barriers: Vec<RegionId> = [self.loop_head, self.loop_exit]
            .into_iter()
            .flatten()
            .collect();

        // Local `let`s first (oldest first, so a later definition may use an
        // earlier one).  Validate targets once; each CFG path below gets its
        // own simultaneous substitution of these right-hand sides.
        // Fold clauses are declared outside the body's local scope.  Without
        // a capture-avoiding rewrite, a body local that shadows an outer
        // parameter cannot be substituted soundly; reject rather than proving
        // the clause against the wrong binding.
        if spec
            .lets
            .iter()
            .any(|(name, _, _)| self.entry_names.contains(name))
        {
            self.reject_unsupported_contract(span, "fold local shadows an outer parameter".into());
            return;
        }
        let lets = self.expanded_lets();
        let mut next_values = Vec::new();
        let mut seen_targets = BTreeSet::new();
        let mut valid_targets = true;
        for a in assigns {
            // `next` explicitly targets state slots.  A same-named local
            // shadow must not silently redirect it or make an invalid update
            // disappear from the proof.
            if !slots.contains(&a.name.name)
                || !self
                    .lookup(&a.name.name)
                    .is_some_and(|binding| binding.is_state)
                || !seen_targets.insert(a.name.name.clone())
            {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Name,
                        a.name.span,
                        format!(
                            "`next` target `{}` is not a unique fold state slot",
                            a.name.name
                        ),
                    )
                    .with_subcode("NOT_STATE"),
                );
                valid_targets = false;
                continue;
            }
            let value = subst(&a.value, &lets);
            next_values.push((a.name.name.clone(), value));
        }
        if !valid_targets {
            return;
        }

        let mut paths = Vec::new();
        let mut path = vec![body];
        let mut seen = BTreeSet::new();
        if !self.collect_cfg_paths(body, current, &barriers, &mut path, &mut seen, &mut paths)
            || paths.is_empty()
        {
            self.reject_unsupported_contract(
                span,
                "fold state update requires a bounded CFG path".into(),
            );
            return;
        }

        for path in paths {
            // Compose only assignments on this path, in execution order.  A
            // sibling arm's record is not allowed to become an assumption.
            let mut positioned = Vec::new();
            for (index, update) in updates.iter().enumerate() {
                if let Some(position) = path.iter().position(|region| *region == update.region) {
                    positioned.push((position, index, update.clone()));
                }
            }
            positioned.sort_by_key(|(position, index, _)| (*position, *index));
            let mut map = BTreeMap::new();
            for (_, _, update) in positioned {
                let value = subst(&update.value, &map);
                map.insert(update.name, value);
            }

            // Every right-hand side in `next` uses the same pre-`next` state,
            // not another assignment in the same tuple.
            let mut path_next_values = Vec::new();
            for (name, value) in &next_values {
                path_next_values.push((name.clone(), subst(value, &map)));
            }
            for (name, value) in path_next_values {
                map.insert(name, value);
            }
            if map.is_empty() && !implicit_back_edge {
                continue;
            }

            // A join's merged context is intentionally too weak for a
            // path-specific induction proof.  Use the last non-join region on
            // this path, whose snapshot contains that arm's incoming guard.
            let context_region = path
                .iter()
                .rev()
                .find(|region| {
                    self.regions
                        .iter()
                        .find(|core| core.id == **region)
                        .is_some_and(|core| !core.label.ends_with(".join"))
                })
                .copied()
                .unwrap_or(current);
            let context = self
                .incoming_region_context(context_region)
                .unwrap_or_else(|| (self.hyps.clone(), self.ranges.clone()));
            self.with_hypothesis_context(&context, |this| {
                this.step_obligations(map.clone(), span);
            });
        }
    }

    /// The obligations a loop owes *before* its first iteration: the invariant
    /// holds (under the entry condition, because an empty loop never reaches the
    /// body), and the measure is non-negative there.
    #[allow(clippy::too_many_arguments)] // the lowering context is passed explicitly
    fn loop_entry_obligations(
        &mut self,
        inv: Option<&Expr>,
        meas: Option<&(Expr, Decay)>,
        init: &BTreeMap<String, Expr>,
        entry_hyps: &[LinExpr],
        tactic: &str,
        span: Span,
        what: &str,
    ) {
        if let Some(inv_expr) = inv {
            if constraint_goals_of_div(inv_expr, true).is_none() {
                self.reject_unsupported_contract(
                    span,
                    format!("{what} invariant is not in the linear fragment"),
                );
            } else {
                let at_entry = subst(inv_expr, init);
                match constraint_goals_of_div(&at_entry, true) {
                    Some((cs, axioms)) => {
                        let mut hyps = entry_hyps.to_vec();
                        hyps.extend(axioms);
                        self.emit_constraint_goals(
                            cs,
                            &hyps,
                            span,
                            &format!("loop invariant holds at entry ({what})"),
                            tactic,
                        );
                    }
                    None => self.reject_unsupported_contract(
                        span,
                        format!("{what} invariant is not in the linear fragment"),
                    ),
                }
            }
        }
        if let Some((m, _)) = meas {
            if lin_div(m).is_none() {
                self.reject_unsupported_contract(span, format!("{what} measure is not linear"));
            } else {
                let after = subst(m, init);
                match lin_div(&after) {
                    Some((lin, axioms)) => {
                        let mut hyps = entry_hyps.to_vec();
                        hyps.extend(axioms);
                        let g = self.make_goal(
                            lin.neg(),
                            &hyps,
                            format!("loop measure non-negative at entry ({what})"),
                        );
                        self.obligation(ObligationKind::Progress, g, span, "lia", None);
                    }
                    None => self
                        .reject_unsupported_contract(span, format!("{what} measure is not linear")),
                }
            }
        }
    }

    /// The `let` definitions and state assignments recorded for the innermost
    /// looping construct, expanded so that each definition refers only to slots
    /// and parameters.
    fn expanded_lets(&self) -> BTreeMap<String, Expr> {
        let mut lets: BTreeMap<String, Expr> = BTreeMap::new();
        if let Some(spec) = self.fold_specs.last() {
            for (name, value, _) in spec.lets.iter() {
                lets.insert(name.clone(), subst(value, &lets));
            }
        }
        lets
    }

    /// The obligations one loop step owes, given the state update `map`
    /// (slot → its value after the step, already expanded through the `let`s).
    fn step_obligations(&mut self, map: BTreeMap<String, Expr>, span: Span) {
        let Some(spec) = self.fold_specs.last() else {
            return;
        };
        let lets = self.expanded_lets();
        let kind = spec.kind;
        let inv = spec.inv.clone().map(|e| subst(&e, &lets));
        let meas = spec.meas.clone();
        let inv_hyps = inv
            .as_ref()
            .map(|e| self.loop_linear_hyps(e))
            .unwrap_or_default();
        if let Some(inv_expr) = &inv {
            let after = subst(inv_expr, &map);
            let Some(after) = self.normalize_contract_expr_versioned(&after) else {
                self.reject_unsupported_contract(
                    span,
                    format!("{kind} invariant is not in the supported contract fragment"),
                );
                return;
            };
            let mut step_hyps = self.hyps.clone();
            step_hyps.extend(inv_hyps.clone());
            let context = (step_hyps, self.ranges.clone());
            // The current path may have invalidated the invariant after an
            // ordinary assignment.  The induction step still starts at the
            // loop head, so temporarily restore exactly this declared invariant
            // for the incoming-state proof, then restore the path context.
            let saved_loop_invariants = self.loop_invariants.clone();
            if !self.loop_invariants.iter().any(|old| old == inv_expr) {
                self.loop_invariants.push(inv_expr.clone());
            }
            let proved = self.with_hypothesis_context(&context, |this| {
                this.prove_contract_expr(
                    &after,
                    true,
                    &[],
                    span,
                    &format!("{kind} invariant is preserved"),
                    "lia",
                )
            });
            self.loop_invariants = saved_loop_invariants;
            if !proved {
                self.reject_unsupported_contract(
                    span,
                    format!("{kind} invariant is not in the supported contract fragment"),
                );
            }
        }
        if let Some((m, decay)) = meas {
            // `next` values are already substituted, so the measure after the
            // step is a linear form over the same variables.
            let after = subst(&m, &map);
            let (Some((before_lin, ax0)), Some((after_lin, ax1))) = (
                lin_div_in_context(&m, &inv_hyps),
                lin_div_in_context(&after, &inv_hyps),
            ) else {
                self.reject_unsupported_contract(span, format!("{kind} measure is not linear"));
                return;
            };
            // Linear: `m' < m`, i.e. `m' - m + 1 <= 0`. HALF: `2*m' <= m`.
            let concl = match decay {
                Decay::Half => after_lin.scale(2).sub(&before_lin),
                Decay::Linear => after_lin.sub(&before_lin).add(&LinExpr::constant(1)),
            };
            // `make_goal` already includes the incoming path hypotheses
            // installed by `with_hypothesis_context`; add only the invariant
            // and division axioms here.  Omitting the path guard would make a
            // conditional fold update unprovable (or prove it from a false
            // post-state assumption).
            let mut extra = inv_hyps.clone();
            extra.extend(ax0);
            extra.extend(ax1);
            let g = self.make_goal(concl, &extra, format!("{kind} measure decreases"));
            self.obligation(ObligationKind::Progress, g, span, "lia", None);
        }
    }

    fn lower_par(
        &mut self,
        within: Option<&Ident>,
        lanes: &[lattice_ast::surface::Lane],
        destination: Option<&lattice_ast::surface::Pattern>,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        // §4.6.5 explicitly permits a sequential schedule. Lower each lane in
        // source order into the current region, then make the fork/join value
        // explicit. Keeping the lane values on `ParJoin` (rather than jumping
        // through an unbound join parameter) is what makes both the VM and the
        // LLVM backend observe the same tuple.
        let _ = within;
        if lanes.is_empty() {
            self.diags.push(
                Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    "`par` needs at least one lane".to_string(),
                )
                .with_subcode("PAR_EMPTY"),
            );
            return Ok(Typed::unit(span));
        }

        let mut destination_names = BTreeSet::new();
        if let Some(pattern) = destination {
            pattern_binding_names(pattern, &mut destination_names);
        }
        let mut seen_names = BTreeSet::new();
        let outer_names: BTreeSet<String> = self
            .env
            .iter()
            .flat_map(|scope| scope.keys().cloned())
            .collect();
        // Shared reads may coexist; a move, mutation, or mutable borrow must
        // not overlap any other lane's footprint. Keep the two sets separate:
        // treating every free variable as an overlapping footprint would reject
        // ordinary Copy arguments such as `consume(x)` in two lanes.
        let mut footprints: Vec<(BTreeSet<String>, BTreeSet<String>)> =
            Vec::with_capacity(lanes.len());
        let mut lane_values = Vec::with_capacity(lanes.len());
        let mut lane_types = Vec::with_capacity(lanes.len());
        let mut label = Label::Public;
        for lane in lanes {
            // Lane result names become visible only after the join. Compute
            // captures against the fixed outer environment so one lane cannot
            // accidentally become another lane's input.
            let analysis = capture::analyse(&[], &lane.value, &outer_names, false);
            let mut shared = BTreeSet::new();
            let mut exclusive = BTreeSet::new();
            for name in &analysis.free {
                let Some(bind) = self.lookup(name) else {
                    continue;
                };
                let mutable_reference = matches!(
                    bind.ty.strip_mode().kind,
                    TypeKind::Borrow { mutable: true, .. }
                );
                let shared_borrow = analysis.borrowed.contains(name)
                    && !analysis.mutated.contains(name)
                    && !analysis.moved.contains(name);
                let is_exclusive = analysis.mutated.contains(name)
                    || mutable_reference
                    || (bind.linear && !shared_borrow);
                if is_exclusive {
                    exclusive.insert(name.clone());
                } else {
                    shared.insert(name.clone());
                }
            }
            let mut overlap = None;
            for (previous_shared, previous_exclusive) in &footprints {
                for name in &exclusive {
                    if previous_shared.contains(name) || previous_exclusive.contains(name) {
                        overlap = Some(name.clone());
                        break;
                    }
                }
                if overlap.is_none() {
                    for name in &shared {
                        if previous_exclusive.contains(name) {
                            overlap = Some(name.clone());
                            break;
                        }
                    }
                }
                if overlap.is_some() {
                    break;
                }
            }
            if let Some(name) = overlap {
                return Err(Diagnostic::new(
                    ErrorCode::Leak,
                    lane.span,
                    format!("par lane footprints overlap on `{name}`"),
                )
                .with_subcode("PAR_ALIAS"));
            }
            footprints.push((shared, exclusive));
            if !seen_names.insert(lane.name.name.clone()) {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Name,
                        lane.span,
                        format!("duplicate `par` lane binding `{}`", lane.name.name).to_string(),
                    )
                    .with_subcode("PAR_DUPLICATE"),
                );
            }
            let typed = self.lower_expr(&lane.value)?;
            if let Some(proof) = &lane.by {
                self.record_proof(proof);
            }
            label = label.join(typed.label);
            lane_values.push(self.materialise(&typed));
            lane_types.push(typed.ty);
        }

        // A single-lane `par` yields that binding directly; multiple lanes
        // yield their tuple in lane order (§4.6.5, G-13).
        let result_ty = if lane_types.len() == 1 {
            lane_types[0].clone()
        } else {
            Type::new(TypeKind::Tuple(lane_types.clone()), span)
        };
        let joined = self.emit_typed(
            Op::ParJoin {
                lanes: lane_values.len() as u32,
            },
            lane_values.clone(),
            vec![],
            result_ty.clone(),
        );

        // The lane names are visible after the expression. When the surrounding
        // `let` pattern already binds a name, leave that binding to the pattern;
        // otherwise project the corresponding component of the joined tuple.
        for (index, (lane, ty)) in lanes.iter().zip(lane_types.iter()).enumerate() {
            if destination_names.contains(&lane.name.name) {
                continue;
            }
            let operand = if matches!(ty.kind, TypeKind::Unit | TypeKind::Never) {
                Operand::Lit(LitVal::Unit)
            } else if lane_values.len() == 1 {
                Operand::Value(joined)
            } else {
                let field = self.emit(
                    Op::Field {
                        index: index as u32,
                        ty: type_key(&result_ty),
                    },
                    vec![joined],
                    vec![],
                );
                self.set_result_ty(field, ty.clone());
                Operand::Value(field)
            };
            self.declare(&lane.name.name, ty.clone(), operand, label, false);
            self.binding_span(&lane.name.name, lane.name.span);
            self.push_binding_facts(&lane.name.name, ty);
        }

        Ok(Typed {
            op: if matches!(result_ty.kind, TypeKind::Unit | TypeKind::Never) {
                Operand::Lit(LitVal::Unit)
            } else {
                Operand::Value(joined)
            },
            ty: result_ty,
            label,
        })
    }

    fn lower_closure(
        &mut self,
        is_async: bool,
        is_move: bool,
        params: &[lattice_ast::surface::ClosureParam],
        ret: Option<&Type>,
        body: &Expr,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let outer: BTreeSet<String> = self.env.iter().flat_map(|s| s.keys().cloned()).collect();
        let pats: Vec<Pattern> = params.iter().map(|p| p.pattern.clone()).collect();
        let analysis = capture::analyse(&pats, body, &outer, false);
        let mut copy_names = BTreeSet::new();
        let mut send_names = BTreeMap::new();
        let mut sync_names = BTreeMap::new();
        for name in &analysis.free {
            if let Some(b) = self.lookup(name) {
                if !b.linear {
                    copy_names.insert(name.clone());
                }
                let ty = b.ty.clone();
                send_names.insert(name.clone(), self.table.holds(&ty, "Send"));
                sync_names.insert(name.clone(), self.table.holds(&ty, "Sync"));
            } else {
                send_names.insert(name.clone(), false);
                sync_names.insert(name.clone(), false);
            }
        }
        let cert = capture::build_cert(
            &analysis,
            is_move,
            &copy_names,
            &send_names,
            &sync_names,
            false,
        )
        .map_err(|d| Diagnostic::new(d.code, span, d.message.clone()).with_subcode("CAPTURE"))?;
        // Re-check with the TCB (discovery is untrusted, §6.1).
        let mutated: Vec<String> = analysis.mutated.iter().cloned().collect();
        let moved: Vec<String> = analysis.moved.iter().cloned().collect();
        lattice_core::check_capture(&cert, is_move, &analysis.free, &mutated, &moved, false)
            .map_err(|e| {
                Diagnostic::new(
                    ErrorCode::MutBorrow,
                    span,
                    format!("capture check failed: {e}"),
                )
                .with_subcode("CAPTURE")
            })?;
        self.captures.push((self.fn_name.clone(), cert));
        // Two capture shapes have no executable closure environment yet, and
        // both are refused where the closure is written rather than answered
        // wrongly by one executor (D-93, §10.5):
        //
        // * an `async` closure returns a future, and no driver exists here;
        // * a body that *mutates* a capture needs that mutation to persist in
        //   the environment across calls. The VM could write it back, native
        //   code cannot through a by-value scalar parameter, so the two legs
        //   would disagree. Mutation through a handle (a `Vec` method) mutates
        //   the shared object and is not in this set only when the analysis
        //   names the binding itself — conservative by design.
        if is_async {
            return Err(fnptr_unexecuted(span, "an `async` closure"));
        }
        if !analysis.mutated.is_empty() {
            // §3.4 outranks the env limitation below: a mutated capture that
            // is not even `let mut` is an immutable-place assignment (D-90),
            // whatever body shape it sits in. The body becomes a function
            // whose parameters are exempt from that rule, so it is named here.
            for name in &analysis.mutated {
                if let Some(bind) = self.lookup(name) {
                    if !bind.mutable && !bind.param {
                        return Err(Diagnostic::new(
                            ErrorCode::MutBorrow,
                            span,
                            format!(
                                "`{name}` is not declared `mut`, so it cannot be reassigned \
                                 (§3.4); declare it as `let mut {name} = …`"
                            ),
                        )
                        .with_subcode("IMMUTABLE_PLACE"));
                    }
                }
            }
            return Err(Diagnostic::new(
                ErrorCode::MutBorrow,
                span,
                format!(
                    "this closure mutates captured `{}`: a mutation of a captured value must \
                     persist in the closure environment across calls, and that environment is \
                     not written back by both executors yet (DEVIATIONS D-93). Read the capture, \
                     or return the new value and assign it at the call site",
                    analysis
                        .mutated
                        .iter()
                        .cloned()
                        .collect::<Vec<_>>()
                        .join("`, `")
                ),
            )
            .with_subcode("CAPTURE"));
        }
        // The probe only *types* the body, to learn the `FnPtr[ret]` this
        // value carries. The body is lowered again below as a real function
        // (D-93), which reports its own diagnostics in its own frame, so the
        // probe's are discarded.
        let mut probe = Lowerer::new(self.table, self.module.clone(), self.fn_name.clone());
        let entry = probe.new_region("closure.probe");
        probe.cur = probe.index_of(entry);
        probe.env = self.env.clone();
        probe.generic_names = self.generic_names.clone();
        probe.generic_bounds = self.generic_bounds.clone();
        probe.self_ty = self.self_ty.clone();
        probe.push_scope();
        for p in params {
            let ty = p.ty.clone().unwrap_or_else(|| path_type("?", span));
            probe.bind_pattern(&p.pattern, ty, Operand::Lit(LitVal::Unit), Label::Public)?;
        }
        let result = probe.lower_expr_expected(body, ret);
        if let (Some(ret), Ok(t)) = (ret, &result) {
            if let Err(d) = probe.check_typed(ret, t, body) {
                probe.diags.push(d);
            }
        }
        let ret_ty = match result {
            Ok(t) => ret.cloned().unwrap_or(t.ty),
            Err(_) => ret.cloned().unwrap_or_else(|| path_type("?", span)),
        };
        // The body becomes a real Core function (D-93): its parameters are the
        // captures first (in the analysis's deterministic order — the same
        // order `MakeClosure` below passes them), then the closure's own
        // parameters. A non-binding parameter pattern rides in as `__arg{i}`
        // and is destructured by a prelude `let`, so every pattern the probe
        // accepted keeps its meaning.
        let seq = self.closure_seq;
        self.closure_seq += 1;
        let target = format!("{}$closure{seq}", self.fn_name);
        let named_param = |name: String, ty: Type| lattice_ast::surface::Param {
            attrs: Vec::new(),
            kind: ParamKind::Named {
                name: Ident::new(name, span),
                node: None,
                ty,
            },
            span,
        };
        let mut synth_params: Vec<lattice_ast::surface::Param> = Vec::new();
        let mut capture_tys: Vec<Type> = Vec::new();
        for name in &analysis.free {
            let ty = self
                .lookup(name)
                .map(|b| b.ty.clone())
                .unwrap_or_else(|| path_type("?", span));
            capture_tys.push(ty.clone());
            synth_params.push(named_param(name.clone(), ty));
        }
        let capture_count = synth_params.len();
        let mut visible_tys: Vec<Type> = Vec::new();
        let mut prelude: Vec<Stmt> = Vec::new();
        for (i, p) in params.iter().enumerate() {
            let pty = p.ty.clone().unwrap_or_else(|| path_type("?", span));
            visible_tys.push(pty.clone());
            match &p.pattern {
                Pattern::Bind(name) | Pattern::Ref(name) | Pattern::Own(name) => {
                    synth_params.push(named_param(name.name.clone(), pty));
                }
                _ => {
                    let arg = Ident::new(format!("__arg{i}"), span);
                    synth_params.push(named_param(arg.name.clone(), pty));
                    prelude.push(Stmt::Let {
                        pattern: p.pattern.clone(),
                        ty: None,
                        value: Expr::new(
                            ExprKind::Path {
                                path: Path::new(vec![arg], span),
                                args: Vec::new(),
                            },
                            span,
                        ),
                        by: None,
                        mutable: false,
                        span,
                    });
                }
            }
        }
        let decl = FnDecl {
            name: Ident::new(format!("closure{seq}"), span),
            generics: lattice_ast::surface::Generics::default(),
            params: synth_params,
            ret: Some(lattice_ast::surface::RetTy {
                components: vec![lattice_ast::surface::NamedType {
                    name: None,
                    ty: ret_ty.clone(),
                    node: None,
                }],
                span,
            }),
            clauses: Clauses::default(),
            body: Block {
                stmts: prelude,
                tail: Some(Box::new(body.clone())),
                span,
            },
            is_async: false,
            is_unsafe: false,
            is_stream: false,
            state: Vec::new(),
            chor: None,
            derived: false,
            span,
        };
        let mut body_lowerer = Lowerer::new(self.table, self.module.clone(), target.clone());
        body_lowerer.generic_names = self.generic_names.clone();
        body_lowerer.generic_bounds = self.generic_bounds.clone();
        body_lowerer.self_ty = self.self_ty.clone();
        let closure_fn = body_lowerer.lower_fn(&decl, FnKind::Sync);
        self.diags.extend(body_lowerer.take_diags());
        self.reqs.extend(body_lowerer.take_requests());
        self.captures.extend(body_lowerer.take_captures());
        let nested = body_lowerer.take_closures();
        match closure_fn {
            Some(f) => self.closure_fns.push(f),
            None => {
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Erasure,
                        span,
                        format!(
                            "closure body could not be lowered as a function \
                             `{target}` (DEVIATIONS D-93)"
                        ),
                    )
                    .with_subcode("FNPTR_UNEXECUTED"),
                );
            }
        }
        self.closure_fns.extend(nested);
        // The environment: one operand per capture, in declaration order. A
        // `move` capture of a linear binding is consumed here, exactly as a
        // consuming use of the name would be — the closure owns it now.
        let mut cap_ops = Vec::with_capacity(capture_count);
        for name in &analysis.free {
            let bind = self.lookup(name).cloned();
            match &bind {
                Some(b) => {
                    let t = Typed {
                        op: b.op.clone(),
                        ty: b.ty.clone(),
                        label: b.label,
                    };
                    cap_ops.push(self.materialise(&t));
                    if analysis.moved.contains(name) && b.linear {
                        for scope in self.env.iter_mut().rev() {
                            if let Some(slot) = scope.get_mut(name) {
                                slot.moved = true;
                                slot.live = false;
                                break;
                            }
                        }
                    }
                }
                None => {
                    let t = Typed::lit(LitVal::Unit, path_type("?", span));
                    cap_ops.push(self.materialise(&t));
                }
            }
        }
        let fnptr_ty = Type::new(
            TypeKind::Path {
                path: lattice_ast::surface::Path {
                    segments: vec![Ident::new("FnPtr", span)],
                    span,
                },
                args: vec![TypeArg::Type(ret_ty.clone())],
            },
            span,
        );
        let v = self.emit_typed(
            Op::MakeClosure {
                target: target.clone(),
            },
            cap_ops,
            vec![],
            fnptr_ty.clone(),
        );
        // The enclosing function's generics, as identities: monomorphisation
        // substitutes the real arguments when it instantiates this function,
        // and the closure template is instantiated with the same map (D-93).
        let generic_args: BTreeMap<String, TypeArg> = self
            .generic_names
            .iter()
            .map(|g| (g.clone(), TypeArg::Type(path_type(g, span))))
            .collect();
        // The signature is the closure function's own: captures first (the
        // operands erasure types each capture from), then the visible
        // parameters both executors check a call against.
        let mut full_tys = capture_tys;
        full_tys.extend(visible_tys);
        self.annotate_closure_value(v, full_tys, ret_ty.clone(), fnptr_ty, generic_args);
        self.closure_targets.insert(
            v,
            (
                target,
                capture_count,
                self.generic_names.iter().cloned().collect(),
            ),
        );
        Ok(Typed {
            op: Operand::Value(v),
            ty: Type::new(
                TypeKind::Path {
                    path: lattice_ast::surface::Path {
                        segments: vec![Ident::new("FnPtr", span)],
                        span,
                    },
                    args: vec![TypeArg::Type(ret_ty)],
                },
                span,
            ),
            label: Label::Public,
        })
    }

    fn lower_builtin(
        &mut self,
        b: &lattice_ast::surface::Builtin,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        use lattice_ast::surface::Builtin;
        match b {
            Builtin::Alloc { args } => {
                let mut ops = Vec::new();
                for a in args {
                    let t = self.lower_expr(a)?;
                    ops.push(self.materialise(&t));
                }
                // `round_up_64(count * size) ≤ 2^64 - 1` (§4.7)
                if let Some(count) = args.first().and_then(lin_of) {
                    let g = self.make_goal(
                        count.scale(64).sub(&LinExpr::constant(i64::MAX as i128)),
                        &[],
                        "allocation size fits in the address space".to_string(),
                    );
                    self.obligation(ObligationKind::Alloc, g, span, "lia", None);
                }
                let v = self.emit(
                    Op::Alloc {
                        ty: "u8".into(),
                        count: 1,
                    },
                    ops,
                    vec![],
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("Region", span),
                    label: Label::Public,
                })
            }
            Builtin::TryAlloc { args } => {
                let mut ops = Vec::new();
                for a in args {
                    let t = self.lower_expr(a)?;
                    ops.push(self.materialise(&t));
                }
                let v = self.emit(
                    Op::TryAlloc {
                        ty: "u8".into(),
                        count: 1,
                    },
                    ops,
                    vec![],
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("Region", span),
                    label: Label::Public,
                })
            }
            Builtin::Send {
                value, src, dst, ..
            } => {
                let t = self.lower_expr(value)?;
                let a = self.materialise(&t);
                self.emit_void(
                    Op::Send {
                        src: src.name.clone(),
                        dst: dst.name.clone(),
                    },
                    vec![a],
                    vec![],
                );
                Ok(Typed::unit(span))
            }
        }
    }
}

/// Whether a value of `ty` is a handle at runtime in *both* executors.
///
/// These are the types that erase to `LirTy::Ptr`: the VM keeps them in the
/// arena or in a byte/string payload and the native backend passes the same
/// pointer, so a store through `&mut` reaches the owner in both. A struct or an
/// enum is carried by value in the VM (`Value::Agg`), which is exactly why it is
/// not here (DEVIATIONS D-79).
fn is_addressable_at_runtime(ty: &Type) -> bool {
    match &ty.kind {
        TypeKind::Slice(_) => true,
        TypeKind::Own(inner) => is_addressable_at_runtime(inner),
        TypeKind::Path { .. } => matches!(
            head_name(ty).as_str(),
            "Arr" | "Bytes" | "Str" | "str" | "String" | "Vec" | "DynVec" | "StringBuf" | "ByteBuf"
        ),
        _ => false,
    }
}

/// Capacity expression of `StringBuf[cap]` or `ByteBuf[cap]`, including their
/// `own` and borrowed forms. Unlike an array's element/capacity pair, a buffer
/// has only the capacity type argument.
fn buffer_capacity(ty: &Type) -> Option<lattice_ast::surface::Expr> {
    match head_name(ty).as_str() {
        "StringBuf" | "ByteBuf" => type_args(ty).first().and_then(type_arg_expr),
        // `DynVec[T, cap]` carries the element first, the capacity second.
        "DynVec" => type_args(ty).get(1).and_then(type_arg_expr),
        _ => None,
    }
}

/// Element type of `DynVec[T, cap]`, through `own` and `&`.
fn dynvec_element(ty: &Type) -> Option<Type> {
    if head_name(ty) != "DynVec" {
        return None;
    }
    match type_args(ty).first()? {
        TypeArg::Type(ty) => Some(ty.clone()),
        _ => None,
    }
}

/// Element type of `Vec[T]`/`VecDeque[T]`, through `own` and `&`.
fn vec_element(ty: &Type) -> Option<Type> {
    if !matches!(head_name(ty).as_str(), "Vec" | "VecDeque") {
        return None;
    }
    match type_args(ty).first()? {
        TypeArg::Type(ty) => Some(ty.clone()),
        _ => None,
    }
}

/// `&[T]` — the declared type of a view value. An address has to be declared as
/// a borrow of a slice: erasure derives the LIR type of a value from its declared
/// type, and a pointee type would make the value an element, not a pointer.
fn slice_view_ty(element: Type, span: Span) -> Type {
    Type::new(
        TypeKind::Borrow {
            lifetime: None,
            mutable: false,
            inner: Box::new(Type::new(TypeKind::Slice(Box::new(element)), span)),
        },
        span,
    )
}

/// Byte stride of a `DynVec` element, or `None` when the element needs a layout
/// lowering does not compute (a struct with its padding, a nested aggregate).
fn dynvec_stride(ty: &Type) -> Option<u32> {
    match head_name(ty).as_str() {
        "u8" | "i8" | "bool" => Some(1),
        "u16" | "i16" => Some(2),
        "u32" | "i32" | "f32" | "char" => Some(4),
        "u64" | "i64" | "f64" | "usize" | "isize" => Some(8),
        _ => None,
    }
}

/// Where a fixed-capacity buffer's elements start, given the stride of one
/// element: the eight-byte length header padded up to a whole number of
/// elements, so `index = i + shift` addresses element `i` with the ordinary
/// element scaling (DEVIATIONS D-01.4).
fn buffer_data_offset(stride: u32) -> u32 {
    let stride = stride.max(1);
    stride * (8u32.div_ceil(stride))
}

/// `n` from `Arr[T, n]`, `&Arr[T, n]`, `Vec[T, n]` — a linear form.
fn bound_of(ty: &Type) -> Option<LinExpr> {
    let head = head_name(ty);
    let args = match &ty.kind {
        TypeKind::Path { args, .. } => args.as_slice(),
        TypeKind::Borrow { inner, .. } | TypeKind::Own(inner) => return bound_of(inner),
        _ => return None,
    };
    // `ByteBuf[cap]` and `DynVec[T, cap]` are capacity-carrying types: their
    // second argument is how much they *can* hold, not how much they do hold.
    // Reading it as a length would assert `buf.len() == cap` about a buffer that
    // is empty, so those two answer no bound and their length stays the atom the
    // header read produces (D-01.4).
    if !matches!(head.as_str(), "Arr" | "Tensor" | "Bytes" | "Vec") {
        return None;
    }
    let arg = args.get(1)?;
    match arg {
        TypeArg::Range(lo, Some(hi)) => lin_of(hi)?.checked_sub(&lin_of(lo)?),
        _ => type_arg_expr(arg).and_then(|e| lin_of(&e)),
    }
}

/// Linear form of an index expression, keyed to the ghost variable of the
/// underlying binding when it is a plain path.
fn lin_of_expr(_recv: &Expr, index: &Expr) -> Option<LinExpr> {
    lin_of(index)
}

/// The upper bound a constant mask puts on `x & m`, when one operand of the
/// `&` is a constant that fits the result type.
///
/// Only the constant side matters: `x & m <= m` holds for every bit pattern of
/// `x`, signed or not, because `&` can only clear bits. A mask whose top bit is
/// set for a *signed* type would make the signed value negative, so the bound is
/// kept only while `m` is inside the type's own range.
fn mask_limit(lhs: &Expr, rhs: &Expr, ty: &Type) -> Option<i128> {
    let (_, max) = fixed_integer_bounds(ty)?;
    let of = |e: &Expr| lin_of(e).and_then(|l| l.as_constant());
    let mask = of(rhs).or_else(|| of(lhs))?;
    (mask >= 0 && mask <= max).then_some(mask)
}

/// Short type name for debug dumps / diagnostics.
fn tyname(t: &Type) -> String {
    match &t.kind {
        TypeKind::Unit => "()".to_string(),
        TypeKind::Path { path, args } => {
            let head = path
                .segments
                .last()
                .map(|s| s.name.clone())
                .unwrap_or_default();
            if args.is_empty() {
                head
            } else {
                let a: Vec<String> = args
                    .iter()
                    .map(|t| match t {
                        lattice_ast::TypeArg::Type(t) => tyname(t),
                        other => format!("{other:?}").chars().take(12).collect(),
                    })
                    .collect();
                format!("{head}<{}>", a.join(","))
            }
        }
        TypeKind::Tuple(ts) => format!("({})", ts.iter().map(tyname).collect::<Vec<_>>().join(",")),
        other => format!("{other:?}").chars().take(20).collect(),
    }
}

/// The nominal name of a `Result[T, E]`'s error type `E`, when it is a plain
/// path type (`None` for other types, aliases are resolved by the caller).
fn result_error_name(ty: &Type) -> Option<String> {
    match &ty.kind {
        TypeKind::Path { path, args } if path.segments.last()?.name == "Result" => {
            match args.get(1)? {
                TypeArg::Type(Type {
                    kind: TypeKind::Path { path, .. },
                    ..
                }) if path.segments.len() == 1 => Some(path.segments[0].name.clone()),
                _ => None,
            }
        }
        _ => None,
    }
}

/// Heads whose method set is closed: the front end plans each one explicitly
/// (`lower_vec_method`, `lower_buffer_method`, `lower_box_method` and the
/// `match` arms beside them) and both backends have a fixed vocabulary for
/// them. A name outside that vocabulary is a typo, not a user extension —
/// there is no impl for it to attach to. The raw-memory heads (`Ptr`, `Mmio`)
/// and `CStr` are deliberately absent: §7.1's `read`/`write`/`add` are typed by
/// the fallback's known-name rule, and that typing gap is D-21a's to close,
/// measured by `corpus/min/unknown_callee_type.lat`.
fn builtin_container_head(head: &str) -> bool {
    matches!(
        head,
        "Vec"
            | "VecDeque"
            | "String"
            | "StringBuf"
            | "ByteBuf"
            | "DynVec"
            | "Box"
            | "Arr"
            | "Slice"
            | "Bytes"
            | "Str"
    )
}

/// The `FnPtr` shapes that still have no executor (D-93): an `async` closure
/// (its body is a future, and no driver exists here) and a method other than
/// `call` on a closure value. Ordinary `FnPtr` calls are indirect calls since
/// D-93; what used to be refused everywhere is refused only here, where
/// executing it would mean answering a different question than the program
/// asked.
fn fnptr_unexecuted(span: Span, what: &str) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Erasure,
        span,
        format!(
            "{what} has no executor in this build (DEVIATIONS D-93): it is not an \
             ordinary `FnPtr` call, which both executors run as an indirect call. \
             Call the closure where it is written, or pass a named function to \
             `par_map` / `par_reduce`"
        ),
    )
    .with_subcode("FNPTR_UNEXECUTED")
}
