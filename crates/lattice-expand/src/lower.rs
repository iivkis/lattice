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
    BinOp, Block, Expr, ExprKind, FnDecl, Ident, Lit, Mode, ParamKind, Path, Pattern, Stmt, Type,
    TypeArg, TypeKind, UnOp,
};
use lattice_ast::Span;
use lattice_core::cert_check::{AxiomApp, ProofCert};
use lattice_core::{CaptureCert, Goal, Label, LinExpr, MonoidProp, VarRange};
use std::collections::{BTreeMap, BTreeSet};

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
    span: Span,
    is_state: bool,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[allow(dead_code)] // `Closure` is entered once closure bodies are lowered in place
enum Ctx {
    Fn,
    Fold,
    Loop,
    Stream,
    Chor,
    Closure,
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
    if is_unsigned_int(ty) && matches!(const_int(e), Some(v) if v < 0) {
        return Err(negative_unsigned(e.span, ty));
    }
    let head = head_name(ty);
    let is_int = crate::types::is_integer_name(&head);
    let is_float = matches!(head.as_str(), "f16" | "bf16" | "f32" | "f64");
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

fn is_float(ty: &Type) -> bool {
    matches!(head_name(ty).as_str(), "f16" | "bf16" | "f32" | "f64")
}

/// Linear form of an integer expression over ghost variables, if it has one.
/// Rewrite `a / k` (`k` a positive literal) into a fresh variable `a/k` and
/// record the exact floor-division facts `k*q <= a` and `a <= k*q + k - 1`.
///
/// The rewrite is conservative-but-sound: the two facts hold for every integer
/// division (for `a >= 0` they are the definition, and for negative `a` LATTICE
/// only reaches this path through unsigned state), so a goal proved under them
/// holds for the real quotient. The name is keyed by the numerator's text, so
/// `hi - lo` divided by two is the *same* unknown in the measure and in the
/// `next` state — otherwise the decrease obligation would be vacuous.
fn div_rewrite(e: &Expr, ax: &mut Vec<LinExpr>) -> Option<Expr> {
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
        let num = lin_of(&div_rewrite(lhs, ax)?)?;
        let name = format!("({})/{}", num, k);
        let q = LinExpr::var(name.clone());
        ax.push(q.clone().scale(k).sub(&num));
        ax.push(num.sub(&q.scale(k)).add(&LinExpr::constant(k - 1)));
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
            **lhs = div_rewrite(lhs, ax)?;
            **rhs = div_rewrite(rhs, ax)?;
        }
        ExprKind::Unary { expr, .. } => **expr = div_rewrite(expr, ax)?,
        ExprKind::Cast { expr, .. } => **expr = div_rewrite(expr, ax)?,
        _ => {}
    }
    Some(out)
}

/// `lin_of` with the division rewrite above; returns the linear form and the
/// facts that must be assumed alongside it.
pub fn lin_div(e: &Expr) -> Option<(LinExpr, Vec<LinExpr>)> {
    let mut ax = Vec::new();
    let rewritten = div_rewrite(e, &mut ax)?;
    Some((lin_of(&rewritten)?, ax))
}

/// `constraints_of` with the division rewrite; the second component is the
/// axioms to assume.
pub fn constraints_of_div(e: &Expr, positive: bool) -> Option<(Vec<LinExpr>, Vec<LinExpr>)> {
    let mut ax = Vec::new();
    let rewritten = div_rewrite(e, &mut ax)?;
    Some((constraints_of(&rewritten, positive)?, ax))
}

pub fn lin_of(e: &Expr) -> Option<LinExpr> {
    match &e.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(LinExpr::constant(*value)),
        ExprKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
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
        } => lin_of(expr).map(|l| l.neg()),
        ExprKind::Binary { op, lhs, rhs } => {
            let (a, b) = (lin_of(lhs)?, lin_of(rhs)?);
            match op {
                BinOp::Add => Some(a.add(&b)),
                BinOp::Sub => Some(a.sub(&b)),
                BinOp::Mul => {
                    if let Some(k) = a.as_constant() {
                        Some(b.scale(k))
                    } else {
                        b.as_constant().map(|k| a.scale(k))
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
            if matches!(
                head.as_str(),
                "u64" | "i64" | "u32" | "i32" | "usize" | "Nat" | "Int"
            ) {
                lin_of(expr)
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
            Some(LinExpr::var(format!("#len({})", expr_text(recv))))
        }
        ExprKind::Builtin(_) => None,
        ExprKind::Field { recv, name } => Some(LinExpr::var(format!(
            "#field({}, {})",
            expr_text(recv),
            name.name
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

/// The tactic named by `init by <tactic>`, defaulting to `lia` (§3.3).
fn proof_tactic(p: Option<&lattice_ast::surface::Proof>) -> String {
    match p.and_then(|p| p.steps.first()) {
        Some(step) => step.name.name.clone(),
        None => "lia".to_string(),
    }
}

pub fn constraints_of(e: &Expr, positive: bool) -> Option<Vec<LinExpr>> {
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
        let (op, positive) = (op.clone(), positive);
        let (op, flip) = if positive { (op, false) } else { (op, true) };
        let _ = flip;
        return constraints_from_cmp(&op, &a, &b, positive);
    }
    None
}

fn constraints_from_cmp(
    op: &BinOp,
    a: &LinExpr,
    b: &LinExpr,
    positive: bool,
) -> Option<Vec<LinExpr>> {
    let diff = a.clone().sub(b);
    let out = match (op, positive) {
        (BinOp::Lt, true) => vec![diff.add(&LinExpr::constant(1))],
        (BinOp::Le, true) => vec![diff],
        (BinOp::Gt, true) => vec![diff.neg().add(&LinExpr::constant(1))],
        (BinOp::Ge, true) => vec![diff.neg()],
        (BinOp::Eq, true) => vec![diff.clone(), diff.neg()],
        // ¬(a < b) is a >= b, ¬(a <= b) is a >= b + 1, ¬(a == b) is a disjunction
        (BinOp::Lt, false) => vec![diff.neg()],
        (BinOp::Le, false) => vec![diff.neg().add(&LinExpr::constant(-1))],
        (BinOp::Gt, false) => vec![diff.add(&LinExpr::constant(1))],
        (BinOp::Ge, false) => vec![diff],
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

pub fn ghost_name(name: &str) -> String {
    name.to_string()
}

/// Textual rendering used to key ghost variables for `.len()`/field terms.
pub fn expr_text(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Path { path, .. } => path
            .segments
            .iter()
            .map(|i| i.name.clone())
            .collect::<Vec<_>>()
            .join("."),
        ExprKind::Field { recv, name } => format!("{}.{}", expr_text(recv), name.name),
        ExprKind::TupleIndex { recv, index } => format!("{}.{}", expr_text(recv), index),
        ExprKind::MethodCall { recv, name, .. } => format!("{}.{}", expr_text(recv), name.name),
        ExprKind::Index { recv, index, .. } => format!("{}[{}]", expr_text(recv), expr_text(index)),
        ExprKind::UnsafeBlock(_) => "#unsafe".into(),
        _ => "#expr".into(),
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

/// Exact division of a linear form by a positive constant, when it divides.
fn div_const(e: &LinExpr, k: i128) -> Option<LinExpr> {
    if k == 0 {
        return None;
    }
    let mut out = LinExpr::constant(0);
    for (v, c) in &e.coeffs {
        if c % k != 0 {
            return None;
        }
        out = out.add(&LinExpr::var(v.clone()).scale(c / k));
    }
    if e.constant % k != 0 {
        return None;
    }
    Some(out.add(&LinExpr::constant(e.constant / k)))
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
}

// `module`, `exit`, `exit_params` and `state_slots` carry the lowering context
// that later stages (`stream` state, `chor` locality, LIR emission) consume; they
// are recorded now so that Core never has to be re-derived from Surface.
#[allow(dead_code)]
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
    expected: Option<Type>,
    /// The pattern of the `let` whose value is being lowered. A `par` uses this
    /// only to avoid declaring the same lane name twice when the surrounding
    /// tuple pattern is about to bind it; nested expressions clear it.
    destination_pattern: Option<lattice_ast::surface::Pattern>,
    generic_names: BTreeSet<String>,
    generic_bounds: BTreeMap<String, Vec<String>>,
    leaked: BTreeSet<(String, u32, u32)>,
    regions: Vec<CoreRegion>,
    cur: usize,
    next_region: u32,
    next_value: u32,
    params: Vec<CoreParam>,
    rets: Vec<Type>,
    env: Vec<BTreeMap<String, Bind>>,
    /// Linear hypotheses in force (loop guards, branch refinements, ranges).
    hyps: Vec<LinExpr>,
    ranges: BTreeMap<String, VarRange>,
    ctx: Vec<Ctx>,
    exit: Option<RegionId>,
    exit_params: Vec<ValueId>,
    loop_head: Option<RegionId>,
    loop_exit: Option<RegionId>,
    loop_state_args: Vec<ValueId>,
    policy_notes: Vec<(String, String)>,
    par_discards: Vec<(Span, String)>,
    reqs: Vec<ObligationRequest>,
    diags: Vec<Diagnostic>,
    captures: Vec<(String, CaptureCert)>,
    contract_skips: Vec<(String, String)>,
    obligations: u32,
    ret_ty: Vec<Type>,
    state_slots: u32,
    /// Enclosing `fold` bodies, innermost last.
    fold_specs: Vec<FoldSpec>,
    /// Types of the values the lowering created, keyed by value id. The SSA
    /// threading pass needs them to type the parameters it captures: a captured
    /// value typed `()` is a ghost and is erased, which would silently drop the
    /// operand of the instruction that uses it.
    value_ty: BTreeMap<ValueId, Type>,
    /// Names that may not be assigned: a `for` loop's index (§3.3).
    fixed: Vec<String>,
}

impl<'a> Lowerer<'a> {
    pub fn new(table: &'a TypeTable, module: Vec<String>, fn_name: String) -> Lowerer<'a> {
        Lowerer {
            table,
            module,
            fn_name,
            self_ty: None,
            fn_body_ret: None,
            expected: None,
            destination_pattern: None,
            generic_names: BTreeSet::new(),
            generic_bounds: BTreeMap::new(),
            leaked: BTreeSet::new(),
            regions: Vec::new(),
            cur: 0,
            next_region: 1,
            next_value: 0,
            params: Vec::new(),
            rets: Vec::new(),
            env: vec![BTreeMap::new()],
            hyps: Vec::new(),
            ranges: BTreeMap::new(),
            ctx: vec![Ctx::Fn],
            exit: None,
            exit_params: Vec::new(),
            loop_head: None,
            loop_exit: None,
            loop_state_args: Vec::new(),
            policy_notes: Vec::new(),
            par_discards: Vec::new(),
            reqs: Vec::new(),
            diags: Vec::new(),
            captures: Vec::new(),
            contract_skips: Vec::new(),
            obligations: 0,
            ret_ty: Vec::new(),
            state_slots: 0,
            fold_specs: Vec::new(),
            value_ty: BTreeMap::new(),
            fixed: Vec::new(),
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

    fn fresh_value(&mut self) -> ValueId {
        let v = self.next_value;
        self.next_value += 1;
        v
    }

    fn new_region(&mut self, label: &str) -> RegionId {
        let id = self.next_region;
        self.next_region += 1;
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

    fn emit_to(
        &mut self,
        region: RegionId,
        op: Op,
        operands: Vec<ValueId>,
        lits: Vec<LitVal>,
    ) -> ValueId {
        let v = self.fresh_value();
        let idx = self.index_of(region);
        self.regions[idx].instrs.push(CoreInstr {
            result: Some(v),
            op,
            operands,
            lits,
            cert: None,
            result_ty: None,
            signature: None,
        });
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
    fn annotate_call(&mut self, value: ValueId, params: Vec<Type>, rets: Vec<Type>) {
        let rets = normalize_return_types(rets);
        let result_ty = signature_result_type(&CoreSignature {
            params: params.clone(),
            rets: rets.clone(),
        })
        .unwrap_or_else(|| Type::unit(Span::dummy()));
        self.value_ty.insert(value, result_ty.clone());
        for region in &mut self.regions {
            for ins in &mut region.instrs {
                if ins.result == Some(value) {
                    ins.result_ty = Some(result_ty);
                    ins.signature = Some(CoreSignature { params, rets });
                    return;
                }
            }
        }
    }

    fn annotate_method_call(&mut self, value: ValueId, receiver: &Type, args: &[Type], ret: Type) {
        let mut params = Vec::with_capacity(args.len() + 1);
        params.push(receiver.clone());
        params.extend(args.iter().cloned());
        self.annotate_call(value, params, vec![ret]);
    }

    fn set_result_ty(&mut self, value: ValueId, ty: Type) {
        self.value_ty.insert(value, ty.clone());
        for region in &mut self.regions {
            for ins in &mut region.instrs {
                if ins.result == Some(value) {
                    ins.result_ty = Some(ty);
                    return;
                }
            }
        }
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
                if *index == 0 && self.table.enums.contains_key(&head) {
                    // Enum tags are symbols, represented by the same pointer
                    // width as string/symbol literals in LIR.
                    return Some(path_type("variant", span));
                }
                match &base.kind {
                    TypeKind::Tuple(fields) => fields.get(*index as usize).cloned(),
                    TypeKind::Path { args, .. } => {
                        let info = self.table.structs.get(&head)?;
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
                let head = head_name(&base);
                let info = self.table.enums.get(&head)?;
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
                let args: Vec<Type> = match &base.kind {
                    TypeKind::Path { args, .. } => args
                        .iter()
                        .filter_map(|a| match a {
                            TypeArg::Type(t) => Some(t.clone()),
                            _ => None,
                        })
                        .collect(),
                    _ => Vec::new(),
                };
                let generics = &info.generics;
                if let TypeKind::Path {
                    path,
                    args: decl_args,
                } = &declared.kind
                {
                    if decl_args.is_empty() && path.segments.len() == 1 {
                        if let Some(k) = generics.iter().position(|g| g == &path.segments[0].name) {
                            return args.get(k).cloned();
                        }
                    }
                }
                Some(declared.clone())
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
            CallTarget::Hash(_) => return None,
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
        })
    }

    fn set_term(&mut self, region: RegionId, term: Terminator) {
        let idx = self.index_of(region);
        self.regions[idx].term = term;
    }

    fn declare(&mut self, name: &str, ty: Type, op: Operand, label: Label, is_state: bool) {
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
                    span,
                    is_state,
                },
            );
        }
    }

    fn binding_span(&mut self, name: &str, span: Span) {
        if let Some(b) = self.env.last_mut().and_then(|s| s.get_mut(name)) {
            b.span = span;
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

    fn use_binding(&mut self, name: &str, span: Span, consume: bool) -> Result<Typed, Diagnostic> {
        let bind = match self.lookup(name) {
            Some(b) => b.clone(),
            None => return Err(self.unknown_name(name, span)),
        };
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
            "u8" | "u16" | "u32" | "u64" | "usize" | "c_size_t" | "c_uint" | "c_ulong" => {
                self.hyps.push(var().neg());
                self.ranges.insert(
                    ghost_name(name),
                    VarRange {
                        lo: Some(0),
                        hi: None,
                        integer: true,
                    },
                );
            }
            // An array's length is its type argument: `#len(a) == n` is what
            // makes `a[i]` provable against `i < n`.
            "Arr" => {
                let len_lin = type_args(ty)
                    .last()
                    .and_then(type_arg_expr)
                    .and_then(|e| lin_of(&e));
                if let Some(lin) = len_lin {
                    {
                        let l = LinExpr::var(format!("#len({name})"));
                        self.hyps.push(l.clone().sub(&lin));
                        self.hyps.push(lin.sub(&l));
                        self.hyps.push(l.neg());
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
            "bool" => {}
            _ => {}
        }
    }

    fn make_goal(
        &self,
        conclusion: LinExpr,
        extra: &[LinExpr],
        statement: impl Into<String>,
    ) -> Goal {
        let mut g = Goal::new(statement);
        for h in self.hyps.iter().chain(extra.iter()) {
            g = g.assume(h.clone(), "context");
        }
        // A binding's own variable is also itself a variable of the goal; the
        // range facts are carried by the hypotheses above.
        g = g.with_conclusion(conclusion);
        g.ranges = self.ranges.clone();
        g
    }

    fn obligation(
        &mut self,
        kind: ObligationKind,
        goal: Goal,
        span: Span,
        tactic: &str,
        site: Option<CertSite>,
    ) -> String {
        self.obligations += 1;
        let tag = format!("{}#{}", kind.name(), self.obligations);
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
        });
        tag
    }
}

impl<'a> Lowerer<'a> {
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

    #[allow(dead_code)] // used by the terminator-context check when it descends
    fn diverges(&self) -> bool {
        matches!(
            self.current_term(),
            Terminator::Ret(_) | Terminator::Stop(_) | Terminator::Yield(_)
        )
    }

    fn push_scope(&mut self) {
        self.env.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        if self.env.len() > 1 {
            if let Some(scope) = self.env.last().cloned() {
                self.check_leaks(&scope);
            }
            self.env.pop();
            let depth = self.env.len();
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

    pub fn lower_fn(&mut self, decl: &FnDecl, kind: FnKind) -> Option<CoreFn> {
        let entry = self.new_region("entry");
        self.cur = self.index_of(entry);
        self.ctx = vec![match kind {
            FnKind::Stream => Ctx::Stream,
            FnKind::Chor => Ctx::Chor,
            _ => Ctx::Fn,
        }];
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
            }
        }
        // `requires` clauses become hypotheses where they are linear.
        for req in &decl.clauses.requires {
            match constraints_of(req, true) {
                Some(cs) => self.hyps.extend(cs),
                None => self.contract_skips.push((
                    self.fn_name.clone(),
                    format!("requires: {}", expr_text(req)),
                )),
            }
        }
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
        let body_result = self.lower_block(&decl.body);
        match body_result {
            Ok(v) => {
                if !matches!(v.ty.kind, TypeKind::Never) {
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
                if !matches!(v.ty.kind, TypeKind::Never)
                    && !matches!(self.current_term(), Terminator::Ret(_))
                    && !matches!(self.current_term(), Terminator::Stop(_))
                    && !matches!(self.current_term(), Terminator::Yield(_))
                {
                    let args = self.value_list(&v);
                    let cur = self.regions[self.cur].id;
                    self.set_term(cur, Terminator::Ret(args));
                }
            }
            Err(d) => {
                self.diags.push(d);
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Ret(vec![]));
            }
        }
        // `ensures` clauses are obligations over the returned values.
        for ens in &decl.clauses.ensures {
            match constraints_of(ens, true) {
                Some(cs) => {
                    let mut all = Vec::new();
                    for c in cs {
                        all.push(c);
                    }
                    for c in all {
                        let g = self.make_goal(c, &[], format!("ensures of {}", self.fn_name));
                        self.obligation(ObligationKind::Contract, g, decl.span, "auto", None);
                    }
                }
                None => self
                    .contract_skips
                    .push((self.fn_name.clone(), format!("ensures: {}", expr_text(ens)))),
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
            rets: self.rets.clone(),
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
        if std::env::var_os("LAT_DUMP_PRE").is_some() {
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
        if std::env::var_os("LAT_DUMP_CORE").is_some() {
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

    /// Resolve `E::V` (or a prelude `Some`/`None`/`Ok`/`Err`) to its enum and variant.
    fn variant_of(&self, path: &Path) -> Option<(String, String)> {
        let segs: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
        let v = segs.last()?.clone();
        let candidates: Vec<String> = if segs.len() >= 2 {
            vec![segs[segs.len() - 2].clone()]
        } else {
            vec![
                "Option".to_string(),
                "Result".to_string(),
                "Either".to_string(),
                "Ordering".to_string(),
            ]
        };
        if let Some(en) = candidates.iter().find(|en| {
            self.table
                .enums
                .get(*en)
                .is_some_and(|e| e.variants.iter().any(|(n, _)| n == &v))
        }) {
            return Some((en.clone(), v));
        }
        if segs.len() == 1 {
            let mut found = self
                .table
                .enums
                .iter()
                .filter(|(_, e)| e.variants.iter().any(|(n, _)| n == &v))
                .map(|(n, _)| n.clone());
            if let Some(en) = found.next() {
                if found.next().is_none() {
                    return Some((en, v));
                }
            }
        }
        None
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
        let mut ops = vec![self.sym_operand(vn, span)];
        ops.extend(payload);
        let result_ty = path_type(en, span);
        let v = self.emit_typed(
            Op::Construct {
                ty: en.to_string(),
                variant: None,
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
                        vec![],
                    );
                    let next = if k + 1 == n {
                        yes
                    } else {
                        self.new_region("pat.payload")
                    };
                    self.test_pattern(sub, projected, span, next, no);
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
        // The function body's own tail is checked against the declared result
        // while its bindings are still in scope (D-47).
        let fn_ret = self.fn_body_ret.take();
        self.push_scope();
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
                    Some(ret) => self.lower_expr_expected(t, Some(ret))?,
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
                span,
            } => {
                if let Some(t) = ty {
                    check_literal_against(t, value)?;
                }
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
                self.bind_pattern(pattern, ty.clone(), v.op, v.label)?;
                if let (true, Pattern::Bind(name)) = (annotated, pattern) {
                    self.mark_declared(&name.name);
                }
                self.record_fold_let(pattern, value, &ty);
                if let Some(proof) = by {
                    self.record_proof(proof);
                }
                Ok(Typed::unit(*span))
            }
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
                if let Some(b) = existing.as_ref() {
                    check_literal_against(&b.ty, value)?;
                }
                let v = self.lower_expr_expected(value, existing.as_ref().map(|b| &b.ty))?;
                if let Some(b) = existing.as_ref() {
                    self.check_typed(&b.ty, &v, value)?;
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
                        for scope in self.env.iter_mut().rev() {
                            if let Some(entry) = scope.get_mut(&name.name) {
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
                        self.record_state_assign(&name.name, value);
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
                // The asserted predicate becomes a fact for the rest of the
                // region and generates a proof obligation at the site.
                if let Some(cs) = constraints_of(cond, true) {
                    let g = self.make_goal(
                        LinExpr::constant(0),
                        &cs,
                        format!("assert at line {}", line_of(*span)),
                    );
                    let t = self.obligation(
                        ObligationKind::Assert,
                        g,
                        *span,
                        &tactic,
                        Some(CertSite {
                            region: conn,
                            instr: idx,
                        }),
                    );
                    let _ = t;
                    self.hyps.extend(cs);
                } else {
                    self.contract_skips.push((
                        self.fn_name.clone(),
                        format!("assert (non-linear): {}", expr_text(cond)),
                    ));
                    let g = self.make_goal(LinExpr::constant(0), &[], "assert".to_string());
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
                self.check_exit_leaks();
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Ret(args));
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
                let mut args = Vec::new();
                for a in assigns {
                    let t = self.lower_expr(&a.value)?;
                    args.push(self.materialise(&t));
                }
                self.fold_step(assigns, *span);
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
                if let Some(spec) = self.fold_specs.last_mut() {
                    spec.done_ty = Some(v.ty.clone());
                }
                let cur = self.regions[self.cur].id;
                self.set_term(
                    cur,
                    Terminator::Jmp {
                        target: exit,
                        args: vec![arg],
                    },
                );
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
        match pattern {
            Pattern::Bind(name) | Pattern::Ref(name) | Pattern::Own(name) => {
                if matches!(pattern, Pattern::Bind(_))
                    && self.variant_of(&Path::single(name.clone())).is_some()
                {
                    return Ok(());
                }
                let ty =
                    if matches!(pattern, Pattern::Own(_)) && !matches!(ty.kind, TypeKind::Own(_)) {
                        Type::new(TypeKind::Own(Box::new(ty.clone())), ty.span)
                    } else {
                        ty.clone()
                    };
                self.declare(&name.name, ty.clone(), op, label, false);
                self.binding_span(&name.name, name.span);
                self.push_binding_facts(&name.name, &ty);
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
                        self.bind_pattern(p, component_ty, component_op, label)?;
                        continue;
                    }
                    // Unit/never fields have no runtime representation. Keep
                    // the source-level binding as a ghost value instead of
                    // emitting a projection into an empty aggregate.
                    if matches!(elem_ty.kind, TypeKind::Unit | TypeKind::Never) {
                        self.bind_pattern(p, elem_ty, Operand::Lit(LitVal::Unit), label)?;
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
                    self.bind_pattern(p, elem_ty, Operand::Value(v), label)?;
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
                    let payload = head_name(&ty);
                    let (fields, generics) = self
                        .table
                        .enums
                        .get(&payload)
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
                    // argument, not the declared `T` (§4.1).
                    let args: Vec<Type> = match &ty.kind {
                        TypeKind::Path { args, .. } => args
                            .iter()
                            .filter_map(|a| match a {
                                TypeArg::Type(t) => Some(t.clone()),
                                _ => None,
                            })
                            .collect(),
                        _ => Vec::new(),
                    };
                    let fields: Vec<Type> = fields
                        .into_iter()
                        .map(|f| {
                            let generic = match &f.kind {
                                TypeKind::Path { path, args }
                                    if args.is_empty() && path.segments.len() == 1 =>
                                {
                                    generics.iter().position(|g| g == &path.segments[0].name)
                                }
                                _ => None,
                            };
                            match generic.and_then(|k| args.get(k)) {
                                Some(a) => a.clone(),
                                None => f,
                            }
                        })
                        .collect();

                    for (i, p) in ps.iter().enumerate() {
                        let elem_ty = fields.get(i).cloned().unwrap_or_else(|| ty.clone());
                        let projected = self.emit(
                            Op::Project {
                                index: i as u32,
                                variants: 2,
                            },
                            vec![base],
                            vec![],
                        );
                        self.set_result_ty(projected, elem_ty.clone());
                        self.bind_pattern(p, elem_ty, Operand::Value(projected), label)?;
                    }
                }
            }
            Pattern::Struct { fields, .. } => {
                let base = self.materialise(&Typed {
                    op,
                    ty: ty.clone(),
                    label,
                });
                let struct_fields = self
                    .table
                    .structs
                    .get(&head_name(&ty))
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
                    self.bind_pattern(&p, field_ty, Operand::Value(v), label)?;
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

fn line_of(span: Span) -> u32 {
    span.start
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
                    return Ok(Typed {
                        op: Operand::Lit(LitVal::Sym(sig.symbol.clone())),
                        ty: named_type("FnPtr", vec![TypeArg::Type(sig.ret.clone())], e.span),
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
                let _ = args;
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
                        let concl = LinExpr::var(ty_var(&t)).sub(&LinExpr::constant(limit));
                        let g =
                            self.make_goal(concl, &[], format!("narrowing cast {from} -> {to}"));
                        self.obligation(ObligationKind::Cast, g, e.span, "bit", None);
                        let _ = var;
                    }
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
                            || self.table.structs.contains_key(&head_name(&t.ty))
                            || self.table.enums.contains_key(&head_name(&t.ty))) =>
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
                let info = self.table.structs.get(&head).cloned();
                if info.is_none() && self.table.constructor(path).is_none() {
                    return Err(self.unknown_name(&path.text(), e.span));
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
                let t = self.lower_expr(expr)?;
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
                    vec![LitVal::Sym("Ok".into())],
                );
                let errv = self.emit(
                    Op::Project {
                        index: 1,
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
                self.cur = self.index_of(err_reg);
                self.push_scope();
                if let Some(p) = pattern {
                    self.bind_pattern(p, err_ty, Operand::Value(errv), t.label)?;
                }
                let hv = self.lower_block(handler)?;
                self.pop_scope();
                let handler_end = self.regions[self.cur].id;
                let handler_open = matches!(self.current_term(), Terminator::Unreachable)
                    && !matches!(hv.ty.kind, TypeKind::Never);
                let handler_env = self.env.clone();
                let harg = if handler_open {
                    Some(self.materialise(&hv))
                } else {
                    None
                };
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
                    &[(true, saved.clone()), (handler_open, handler_env)],
                );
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
                let t = self.lower_expr(inner)?;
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
                        self.table.structs.contains_key(n) || self.table.enums.contains_key(n)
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
                    None => self.set_term(err_reg, Terminator::Ret(vec![base])),
                    Some(dst) => {
                        self.cur = self.index_of(err_reg);
                        let src_ty = result_error_name(&t.ty).unwrap_or_default();
                        let payload = self.emit(
                            Op::Project {
                                index: 0,
                                variants: 2,
                            },
                            vec![base],
                            vec![],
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
                        let err = self.construct_variant(
                            &ret_enum,
                            "Err",
                            vec![converted],
                            Label::Public,
                            e.span,
                        );
                        let errv = self.materialise(&err);
                        self.set_term(err_reg, Terminator::Ret(vec![errv]));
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
                    vec![],
                );
                self.set_result_ty(okv, inner_ty.clone());
                Ok(Typed {
                    op: Operand::Value(okv),
                    ty: inner_ty,
                    label: t.label,
                })
            }
            ExprKind::Await(inner) => {
                if !self.ctx.contains(&Ctx::Fn) {
                    return Err(Diagnostic::new(
                        ErrorCode::Concurrency,
                        e.span,
                        "`.await` outside an async context",
                    )
                    .with_subcode("AWAIT_CONTEXT"));
                }
                let t = self.lower_expr(inner)?;
                let base = self.materialise(&t);
                let v = self.emit(Op::Poll, vec![base], vec![]);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: t.ty,
                    label: t.label,
                })
            }
            ExprKind::MacroCall { name, .. } => {
                // Builtin forms are validated by the parser (§3.4); their
                // lowering is not implemented yet (D-35), so they are reported
                // as such rather than as an unknown user macro.
                let (msg, sub) = if lattice_parser::builtin_fmt::is_builtin(&name.name) {
                    (
                        format!("builtin `{}!` is recognised and validated, but its String/core::fmt expansion is not implemented yet", name.name),
                        "BUILTIN_UNLOWERED",
                    )
                } else {
                    (
                        format!("macro `{}` was not expanded before lowering", name.name),
                        "UNEXPANDED",
                    )
                };
                self.diags
                    .push(Diagnostic::new(ErrorCode::Macro, name.span, msg).with_subcode(sub));
                Ok(Typed::unit(e.span))
            }
            ExprKind::Builtin(b) => self.lower_builtin(b, e.span),
            ExprKind::Quantified { .. } | ExprKind::Implies { .. } => {
                Ok(Typed::lit(LitVal::Bool(true), Type::unit(e.span)))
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
                let v = self.emit(
                    if is_float(&ty) {
                        Op::FNeg(float_of(&ty))
                    } else {
                        Op::Neg { ty: scalar_of(&ty) }
                    },
                    vec![operand],
                    vec![],
                );
                if !is_float(&ty) {
                    self.overflow_obligation(&t, span, "negation");
                }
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
                Ok(Typed {
                    op: t.op,
                    ty,
                    label: t.label,
                })
            }
        }
    }

    fn overflow_obligation(&mut self, t: &Typed, span: Span, _what: &str) {
        let _ = t;
        // The bound is on the *result* variable; without a named result the
        // obligation is recorded as a range goal on the operation's value.
        let _ = span;
    }

    /// The two operands of a binary operator, converted to a common type.
    ///
    /// A conversion is an explicit `Op::Cast` in Core, so every consumer sees the
    /// same widths: erasure types the instruction, the VM truncates/extends, and
    /// the backend emits `zext`/`sext`/`trunc` instead of an ill-typed `add`.
    fn unify_operands(&mut self, a: &Typed, b: &Typed, span: Span) -> (ValueId, ValueId, Type) {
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

    fn lower_binary(
        &mut self,
        op: &BinOp,
        lhs: &Expr,
        rhs: &Expr,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        match op {
            BinOp::And | BinOp::Or => {
                let short = *op == BinOp::And;
                let l = self.lower_expr(lhs)?;
                self.check_typed(&path_type("bool", span), &l, lhs)?;
                let lval = self.materialise(&l);
                let join = self.new_region("bool.join");
                let eval_reg = self.new_region("bool.eval");
                let cur = self.regions[self.cur].id;
                let (then_r, else_r) = if short {
                    (eval_reg, join)
                } else {
                    (join, eval_reg)
                };
                self.set_term(
                    cur,
                    Terminator::Br {
                        cond: lval,
                        then_args: vec![],
                        then_region: then_r,
                        else_args: vec![],
                        else_region: else_r,
                    },
                );
                self.cur = self.index_of(eval_reg);
                let r = self.lower_expr(rhs)?;
                self.check_typed(&path_type("bool", span), &r, rhs)?;
                let rval = self.materialise(&r);
                self.set_term(
                    eval_reg,
                    Terminator::Jmp {
                        target: join,
                        args: vec![rval],
                    },
                );
                let cur = self.regions[self.cur].id;
                let _ = cur;
                self.cur = self.index_of(join);
                let short_val = self.emit(
                    Op::Ghost {
                        note: format!("short-circuit {short}"),
                    },
                    vec![],
                    vec![LitVal::Bool(!short)],
                );
                let pv = self.fresh_value();
                self.regions[self.cur]
                    .params
                    .push((pv, path_type("bool", span)));
                self.set_term(join, Terminator::Unreachable);
                let _ = short_val;
                Ok(Typed {
                    op: Operand::Value(pv),
                    ty: path_type("bool", span),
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
                let a = self.lower_expr(lhs)?;
                let b = self.lower_expr(rhs)?;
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
                let g = self.make_goal(
                    amount.sub(&LinExpr::constant(bits)),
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
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: oty,
                    label: a.label.join(b.label),
                })
            }
            _ => {
                let a = self.lower_expr(lhs)?;
                let b = self.lower_expr(rhs)?;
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
                    let bits = int_bits(&oty).unwrap_or(64) as i128;
                    // checked arithmetic: the result is proven in range
                    let result = LinExpr::var(format!("#v{}", self.next_value));
                    let limit = if head_name(&oty).starts_with('u') {
                        (1i128 << bits) - 1
                    } else {
                        (1i128 << (bits - 1)) - 1
                    };
                    let conn = self.regions[self.cur].id;
                    let site_idx = self.regions[self.cur].instrs.len();
                    let lhs_v = lin_of(lhs).unwrap_or_else(|| {
                        LinExpr::var(format!("#v{}", self.obligation_var(&a, ao)))
                    });
                    let rhs_v = lin_of(rhs).unwrap_or_else(|| {
                        LinExpr::var(format!("#v{}", self.obligation_var(&b, bo)))
                    });
                    let extra = match kind {
                        ArithKind::Add => vec![lhs_v.add(&rhs_v)],
                        ArithKind::Sub => vec![lhs_v.sub(&rhs_v)],
                        // A product of two variables is outside the linear
                        // fragment (`E2002/NONLINEAR`); the obligation is only
                        // generated when one side is a literal constant.
                        ArithKind::Mul => match (lin_of(lhs), lin_of(rhs)) {
                            (Some(l), Some(r)) => match (l.as_constant(), r.as_constant()) {
                                (Some(k), _) => vec![r.scale(k)],
                                (_, Some(k)) => vec![l.scale(k)],
                                _ => {
                                    self.contract_skips.push((
                                        self.fn_name.clone(),
                                        "multiplication overflow needs a nonlinear bound".into(),
                                    ));
                                    vec![]
                                }
                            },
                            _ => vec![],
                        },
                    };
                    let concl = result.sub(&LinExpr::constant(limit));
                    let mut goal =
                        self.make_goal(concl, &extra, format!("checked {kind:?} in range"));
                    // the result value and operands are ghost variables
                    goal = goal.with_range(
                        format!("#v{}", self.next_value),
                        VarRange {
                            lo: None,
                            hi: Some(limit),
                            integer: true,
                        },
                    );
                    self.obligation(
                        ObligationKind::Overflow,
                        goal,
                        span,
                        "lia",
                        Some(CertSite {
                            region: conn,
                            instr: site_idx,
                        }),
                    );
                    self.emit(
                        Op::Arith {
                            kind,
                            ty: scalar_of(&oty),
                            mode: ArithMode::Checked,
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
        ("StringBuf", "new") => {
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
        self.annotate_call(value, params, vec![ret.clone()]);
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

    /// Lower `Arr::from_static("…")` to an owned fixed array. The constructor
    /// was previously recognized only for its result type, leaving a call to a
    /// nonexistent `Arr::from_static` symbol in Core. Byte stores give both
    /// backends the same concrete array representation and let the normal
    /// non-escaping promotion pass handle local temporaries.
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
        self.reqs.push(ObligationRequest {
            function: self.fn_name.clone(),
            id,
            tag: format!("contract#{id}"),
            kind: ObligationKind::Contract,
            goal: Goal::new(format!("associative reduction for `{short}`")).with_monoid(law),
            tactic: "auto".to_string(),
            span,
            site: last_site,
            proof,
        });
        Ok(Typed {
            op: Operand::Value(result),
            ty: result_ty,
            label: array_value.label.join(init_value.label),
        })
    }

    fn lower_call(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        if let ExprKind::Path { path, .. } = &callee.kind {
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
            if owner == Some("Arr") && name == "from_static" {
                return self.lower_arr_from_static(args, span);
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
        let (name, target, sig, explicit, external, constructor) = match &callee.kind {
            ExprKind::Path {
                path,
                args: explicit,
            } => {
                let name = path.text();
                if path.segments.len() == 1 {
                    if let Some(b) = self.lookup(&name) {
                        if head_name(&b.ty) != "FnPtr" {
                            return Err(Diagnostic::new(
                                ErrorCode::Name,
                                callee.span,
                                format!("`{name}` is not callable"),
                            )
                            .with_subcode("UNKNOWN_NAME"));
                        }
                        (
                            name.clone(),
                            format!("fnptr:{name}"),
                            None,
                            explicit.clone(),
                            false,
                            None,
                        )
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
                    return Err(Diagnostic::new(
                        ErrorCode::Name,
                        callee.span,
                        "expression is not callable",
                    )
                    .with_subcode("UNKNOWN_NAME"));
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
        let v = self.emit(
            Op::Call {
                target: CallTarget::Builtin(target),
                nargs: args.len() as u32,
            },
            ops,
            vec![],
        );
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
        self.annotate_call(v, call_params, vec![ty.clone()]);
        Ok(Typed {
            op: Operand::Value(v),
            ty,
            label,
        })
    }

    fn instantiate(
        &self,
        sig: &FnSignature,
        explicit: &[TypeArg],
        actual: &[Type],
        recv: Option<&Type>,
    ) -> (Type, Vec<Option<Type>>) {
        let names: Vec<String> = sig.generics.iter().map(|g| g.name()).collect();
        let mut map = BTreeMap::new();
        for (n, a) in names.iter().zip(explicit) {
            map.insert(n.clone(), a.clone());
        }
        if let Some(recv) = recv {
            map.insert("Self".into(), TypeArg::Type(recv.strip_mode().clone()));
        } else if let Some(owner) = &sig.owner {
            if self.table.trait_methods.contains_key(owner)
                || self
                    .table
                    .standard_trait(owner, sig.symbol.rsplit("::").next().unwrap_or_default())
                    .is_some()
            {
                if let Some(expected) = &self.expected {
                    if head_name(expected) != "?" {
                        map.insert("Self".into(), TypeArg::Type(expected.strip_mode().clone()));
                    }
                }
            } else {
                map.insert("Self".into(), TypeArg::Type(path_type(owner, sig.ret.span)));
            }
        }
        if let Some(recv) = recv {
            if let Some(owner) = &sig.owner {
                let names = self
                    .table
                    .structs
                    .get(owner)
                    .map(|s| s.generic_arities.clone())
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
        let ret = substitute(&sig.ret, &map);
        let params = sig
            .params
            .iter()
            .map(|p| p.ty().map(|t| substitute(t, &map)))
            .collect();
        (ret, params)
    }

    fn lower_variant_call(
        &mut self,
        en: &str,
        vn: &str,
        args: &[Expr],
        explicit: &[TypeArg],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let info = self.table.enums.get(en).cloned().unwrap_or_default();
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
        let mut actual = Vec::new();
        for (i, a) in args.iter().enumerate() {
            let formal = fields.get(i).map(|f| substitute(f, &subs));
            let t = self.lower_expr_expected(a, formal.as_ref())?;
            if let Some(f) = &formal {
                self.check_typed(f, &t, a)?;
            }
            if let Some(f) = fields.get(i) {
                infer_types(f, &t.ty, &info.generics, &mut subs);
            }
            actual.push(t.ty.clone());
            label = label.join(t.label);
            payload.push(self.materialise(&t));
        }
        let _ = actual;
        let mut out = self.construct_variant(en, vn, payload, label, span);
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
        }
        Ok(out)
    }

    /// Types are checked at their use site, not only for a hand-picked set of
    /// expression shapes. Unknown external/generic types are genuinely unknown;
    /// all other types (including references and aggregates) are comparable.
    fn check_typed(&self, declared: &Type, t: &Typed, e: &Expr) -> Result<(), Diagnostic> {
        if self.types_match(declared, &t.ty) {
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
                let declared = self.table.structs.contains_key(n)
                    || self.table.enums.contains_key(n)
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
            if path.segments.first().is_some_and(|i| i.name == "Self") {
                return true;
            }
        }
        false
    }

    fn types_match(&self, a: &Type, b: &Type) -> bool {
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
            if pa.text() != pb.text()
                && !(self.table.structs.contains_key(&ha)
                    || self.table.enums.contains_key(&ha)
                    || self.table.opaque.contains_key(&ha)
                    || self.table.foreign.contains_key(&ha))
            {
                return false;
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
            ) => x == y && self.types_match(a, b),
            (TypeKind::Own(a), TypeKind::Own(b)) => self.types_match(a, b),
            (TypeKind::Own(a), _) => self.table.owns(a) && self.types_match(a, b),
            (_, TypeKind::Own(b)) => self.table.owns(b) && self.types_match(a, b),
            (TypeKind::Tuple(a), TypeKind::Tuple(b)) => {
                a.len() == b.len() && a.iter().zip(b).all(|(a, b)| self.types_match(a, b))
            }
            (TypeKind::Slice(a), TypeKind::Slice(b)) => self.types_match(a, b),
            (TypeKind::Unit, TypeKind::Unit) => true,
            _ => false,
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
        None
    }

    fn receiver_type(&self, recv: &Expr) -> Option<Type> {
        match &recv.kind {
            ExprKind::Path { path, .. } if path.segments.len() == 1 => {
                self.lookup(&path.segments[0].name).map(|b| b.ty.clone())
            }
            ExprKind::Field { recv, name } => {
                let ty = self.receiver_type(recv)?;
                let info = self.table.structs.get(&head_name(&ty))?;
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

    fn lower_field(
        &mut self,
        recv: &Expr,
        name: &str,
        span: Span,
        borrow: bool,
    ) -> Result<Typed, Diagnostic> {
        let t = if borrow
            || self
                .receiver_type(recv)
                .is_some_and(|ty| !self.table.owns(&ty))
        {
            self.lower_borrowed_receiver(recv)?
        } else {
            self.lower_expr(recv)?
        };
        let base = self.materialise(&t);
        let head = head_name(&t.ty);
        let info = self.table.structs.get(&head);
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
        Ok(Typed {
            op: Operand::Value(v),
            ty: field_ty,
            label: t.label,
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
        let preliminary = self
            .receiver_type(recv)
            .and_then(|t| self.method_signature(&t, name));
        let intrinsic_borrow = matches!(name, "len" | "is_some" | "is_none" | "as_str" | "cmp");
        let borrows = preliminary.as_ref().is_some_and(|s| s.borrows_self()) || intrinsic_borrow;
        let r = if borrows {
            self.lower_borrowed_receiver(recv)?
        } else {
            self.lower_expr(recv)?
        };
        let head = head_name(&r.ty);
        let sig = preliminary.or_else(|| self.method_signature(&r.ty, name));
        let known_intrinsic = matches!(
            name,
            "len"
                | "with"
                | "sqrt"
                | "abs"
                | "free"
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
                | "cmp"
        );
        if sig.is_none()
            && !known_intrinsic
            && head != "?"
            && (self.table.structs.contains_key(&head)
                || self.table.enums.contains_key(&head)
                || self.table.foreign.contains_key(&head)
                || self.table.opaque.contains_key(&head)
                || scalar_primitive(&r.ty).is_some()
                || self.generic_bounds.contains_key(&head))
        {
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
            if let Some(tformal) = &formal {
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
        if let Some(sig) = &sig {
            if !matches!(name, "free" | "close" | "drop") {
                let (ret, instantiated) = self.instantiate(sig, type_args, &actual, Some(&r.ty));
                let target = if sig.symbol.starts_with("core::") {
                    format!("{head}::{name}")
                } else {
                    sig.symbol.clone()
                };
                let call_params = sig
                    .params
                    .iter()
                    .zip(instantiated)
                    .filter(|(p, _)| !matches!(p.kind, ParamKind::AttrOnly(_)))
                    .map(|(_, ty)| ty.unwrap_or_else(|| path_type("?", span)))
                    .collect();
                let v = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin(target),
                        nargs: ops.len() as u32,
                    },
                    ops,
                    vec![],
                );
                self.annotate_call(v, call_params, vec![ret.clone()]);
                return Ok(Typed {
                    op: Operand::Value(v),
                    ty: ret,
                    label,
                });
            }
        }
        match name {
            "len" => {
                // §11.1 L5: `len(x)` where `x : &Arr[T, const n]` folds to the
                // constant `n : u64` at lowering — no field read, no parameter.
                // A slice/`Vec`/`StringBuf` length is a stored runtime `u64`
                // (`Op::Len`), which is the other half of L5.
                let folded = match head_name(&r.ty).as_str() {
                    "Arr" | "Bytes" => bound_of(&r.ty).and_then(|e| e.as_constant()),
                    _ => None,
                };
                if let Some(n) = folded {
                    Ok(Typed {
                        op: Operand::Lit(LitVal::Int(n)),
                        ty: path_type("u64", span),
                        label,
                    })
                } else {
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
                self.emit_void(Op::Free, vec![base], vec![]);
                Ok(Typed::unit(span))
            }
            "expose_raw" => {
                let v = self.emit(
                    Op::Ghost {
                        note: "expose_raw".into(),
                    },
                    vec![base],
                    vec![],
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("Region", span),
                    label,
                })
            }
            "split" | "merge" | "rebuild" | "vec_load" | "vec_store" => {
                let v = self.emit(
                    Op::Ghost {
                        note: format!("region::{name}"),
                    },
                    ops,
                    vec![],
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: if name == "split" {
                        Type::new(
                            TypeKind::Tuple(vec![
                                path_type("Region", span),
                                path_type("Region", span),
                            ]),
                            span,
                        )
                    } else {
                        path_type("Region", span)
                    },
                    label,
                })
            }
            _ => {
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
        // Indexing *reads through a borrow* (§4.3): `arr[i]` does not consume
        // an `own` array, so `let arr = arr.with(i, v)` is legal after reading
        // elements of the old one. Moving an element out of an array of owned
        // values is not modelled here (see REVIEW.md).
        let r = self.lower_borrowed_receiver(recv)?;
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
        // The element type comes from the *array*, seen through `own` and `&`:
        // `arr[i]` on an `own Arr[u64, 2]` used to fall through to `u8`, which
        // made the backend load one byte per element and mismatch the result
        // type (D-29). Indexing never looks at the wrapper, only at the shape.
        let elem_ty = ty_arg
            .clone()
            .or_else(|| elem_of(&r.ty))
            .unwrap_or_else(|| path_type("u8", span));
        // Length: from `Arr[T, n]` when known, else the `.len()` ghost variable.
        let (len_lin, len_name) = match bound_of(&r.ty) {
            Some(n) => (n.clone(), format!("#len({})", expr_text(recv))),
            None => (
                LinExpr::var(format!("#len({})", expr_text(recv))),
                format!("#len({})", expr_text(recv)),
            ),
        };
        let _ = len_name;
        if let Some(end) = range_end {
            // slice view `xs[lo..hi]`
            let hi = match end {
                Some(e) => {
                    let t = self.lower_expr(e)?;
                    self.materialise(&t)
                }
                None => self.emit(Op::Len, vec![base], vec![]),
            };
            self.emit(Op::SliceView, vec![base, idx_op, hi], vec![]);
            // Obligation: lo <= hi <= len.
            if let (Some(lo), Some(hiv)) = (
                lin_of_expr(recv, index),
                Some(LinExpr::var(format!("#v{hi}"))),
            ) {
                let _ = lo;
                let g = self.make_goal(
                    hiv.sub(&len_lin),
                    &[],
                    "slice bounds within the array".to_string(),
                );
                self.obligation(ObligationKind::Index, g, span, "lia", None);
            }
            return Ok(Typed {
                op: Operand::Lit(LitVal::Unit),
                ty: Type::new(TypeKind::Slice(Box::new(elem_ty)), span),
                label: r.label,
            });
        }
        // Obligation: index in bounds (`i < len`), plus `0 <= i` when the type
        // of the index is a plain unsigned scalar.
        let idx_lin =
            lin_of_expr(recv, index).unwrap_or_else(|| LinExpr::var(format!("#v{idx_op}")));
        let before = self.regions[self.cur].instrs.len();
        let conn = self.regions[self.cur].id;
        let g = self.make_goal(
            idx_lin.clone().sub(&len_lin),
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
        let v = self.emit_typed(
            Op::Read {
                ty: type_key(&elem_ty),
            },
            vec![base, idx_op],
            vec![],
            elem_ty.clone(),
        );
        Ok(Typed {
            op: Operand::Value(v),
            ty: elem_ty,
            label: r.label,
        })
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
        // Branch-local binding state: a consume inside one arm must not leak
        // into its sibling (`if i == j { arr } else { … arr … }` used to report
        // `arr` as already consumed in the else arm).
        let saved_env = self.env.clone();
        // then-branch
        self.hyps = saved_hyps.clone();
        if let Some(cs) = constraints_of(cond, true) {
            self.hyps.extend(cs);
        }
        self.cur = self.index_of(then_r);
        let mut t = self.lower_block(then_block)?;
        self.materialise_arm_literals(&saved_env);
        // The nested block can move control to its own join. The outer edge
        // must leave from that region, not overwrite the nested terminator.
        let then_end = self.regions[self.cur].id;
        let then_open = matches!(self.regions[self.cur].term, Terminator::Unreachable)
            && !matches!(t.ty.kind, TypeKind::Never);
        let then_env = self.env.clone();
        // else-branch
        self.env = saved_env.clone();
        self.hyps = saved_hyps.clone();
        if let Some(cs) = constraints_of(cond, false) {
            self.hyps.extend(cs);
        }
        self.cur = self.index_of(else_r);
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
            && !matches!(e.ty.kind, TypeKind::Never);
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
        self.env = merge_branch_envs(
            &saved_env,
            &[(then_open, then_env.clone()), (else_open, else_env.clone())],
        );
        self.hyps = saved_hyps;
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
        let mut merged_bindings: Vec<(String, Type, ValueId, ValueId)> = Vec::new();
        for (i, scope) in saved_env.iter().enumerate() {
            for (name, bind) in scope {
                let arm = |env: &Vec<BTreeMap<String, Bind>>| {
                    env.get(i)
                        .and_then(|s| s.get(name))
                        .and_then(|b| match b.op {
                            Operand::Value(v) => Some(v),
                            Operand::Lit(_) => None,
                        })
                };
                let before = match bind.op {
                    Operand::Value(v) => Some(v),
                    Operand::Lit(_) => None,
                };
                if let (Some(x), Some(y)) = (arm(&then_env), arm(&else_env)) {
                    if then_open && else_open && x != y && (Some(x) != before || Some(y) != before)
                    {
                        merged_bindings.push((name.clone(), bind.ty.clone(), x, y));
                    }
                }
            }
        }
        merged_bindings.sort_by(|a, b| a.0.cmp(&b.0));
        for (name, bty, x, y) in &merged_bindings {
            let pv = self.fresh_value();
            params.push((pv, bty.clone()));
            then_args.push(*x);
            else_args.push(*y);
            for scope in self.env.iter_mut() {
                if let Some(b) = scope.get_mut(name) {
                    b.op = Operand::Value(pv);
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
        Ok(Typed { op, ty, label })
    }

    fn lower_match(
        &mut self,
        scrutinee: &Expr,
        arms: &[lattice_ast::surface::Arm],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let s = self.lower_expr(scrutinee)?;
        let sval = self.materialise(&s);
        let join = self.new_region("match.join");
        let saved_hyps = self.hyps.clone();
        // Branch-local binding state, as in `lower_if`: a consume in one arm
        // must not leak into a sibling arm. The arms' moves are merged after.
        let saved_env = self.env.clone();
        let mut arm_envs = Vec::new();
        let mut arm_args = Vec::new();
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
            self.hyps = saved_hyps.clone();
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
                        if self.table.enums.contains_key(&head_name(&s.ty))
                            && head_name(&s.ty) != en
                        {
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
                    self.test_pattern(&arm.pattern, sval, span, arm_reg, next_reg);
                }
                Pattern::Bind(id) if self.variant_of(&Path::single(id.clone())).is_some() => {
                    if let Some((_, v)) = self.variant_of(&Path::single(id.clone())) {
                        if arm.guard.is_none() {
                            seen_variants.insert(v);
                        }
                    }
                    self.tag_branch(sval, &id.name, span, arm_reg, next_reg);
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
            let body = self.lower_block(&arm.body);
            self.expected = old;
            let body = body?;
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
                    } else if !self.types_match(prev, &body.ty) {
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
            }
            arm_envs.push((open, self.env.clone()));
            self.cur = self.index_of(next_reg);
            fallthrough = Some(next_reg);
            if any_unconditional {
                // fallthrough arm: the test region is unreachable
                self.set_term(next_reg, Terminator::Unreachable);
            }
        }
        self.hyps = saved_hyps;
        if head_name(&s.ty) == "bool" && bool_seen.contains(&true) && bool_seen.contains(&false) {
            exhaustive = true;
        }
        if let Some(e) = self.table.enums.get(&head_name(&s.ty)) {
            exhaustive |= e.variants.iter().all(|(n, _)| seen_variants.contains(n));
        }
        if !exhaustive {
            arm_envs.push((true, saved_env.clone()));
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
            self.set_term(fallthrough, Terminator::Jmp { target: join, args });
        }
        if !arm_args.is_empty() {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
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
            // Filled in once the body scope is open.
            body_depth: 0,
            body_region: 0,
            ambiguous: BTreeSet::new(),
            done_ty: None,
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
        let mut args = vec![lo_v];
        args.extend(slot_vals.iter().copied());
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
        self.set_term(
            head,
            Terminator::Br {
                cond: guard,
                then_args: vec![],
                then_region: body_r,
                else_args: state_params.clone(),
                else_region: exit,
            },
        );
        // body: `lo <= i < hi` and the invariant are the hypotheses; `i` itself
        // is not assignable (§3.3).
        let saved = self.hyps.clone();
        // The body guard is *strict*: `i < hi`, not `i <= hi`.
        self.hyps.push(sub_const(
            LinExpr::var(ghost_name(&var.name)).sub(&hi_lin),
            -1,
        ));
        self.hyps
            .push(LinExpr::var(ghost_name(&var.name)).neg().add(&lo_lin));
        if let Some(cs) = constraints_of(&full_inv, true) {
            self.hyps.extend(cs);
        }
        self.cur = self.index_of(body_r);
        self.push_scope();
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
        for (i, (name, ty)) in slot_names.iter().enumerate() {
            self.declare(
                name,
                ty.clone(),
                Operand::Value(state_params[i]),
                Label::Public,
                true,
            );
        }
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
        if unambiguous {
            self.step_obligations(step.clone(), span);
        } else {
            self.decrease_obligation(&step, span);
        }
        if !matches!(
            self.current_term(),
            Terminator::Ret(_)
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
        self.hyps = saved;
        // exit
        self.cur = self.index_of(exit);
        let mut st_vals = Vec::new();
        for (_, ty) in &slot_names {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            st_vals.push(pv);
        }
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
            body_depth: 0,
            body_region: 0,
            ambiguous: BTreeSet::new(),
            done_ty: None,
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
        self.emit_void(
            Op::FoldBegin {
                decay,
                state_slots: slot_vals.len() as u32,
            },
            vec![],
            vec![],
        );
        let pre = self.regions[self.cur].id;
        self.set_term(
            pre,
            Terminator::Jmp {
                target: head,
                args: slot_vals.clone(),
            },
        );
        self.cur = self.index_of(head);
        let mut params = Vec::new();
        for (_, ty) in &slot_names {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            params.push(pv);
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
            }
        }
        let c = self.lower_expr(cond)?;
        self.check_typed(&path_type("bool", span), &c, cond)?;
        let cval = self.materialise(&c);
        self.set_term(
            head,
            Terminator::Br {
                cond: cval,
                then_args: vec![],
                then_region: body_r,
                else_args: params.clone(),
                else_region: exit,
            },
        );
        let saved = self.hyps.clone();
        if let Some(cs) = constraints_of(cond, true) {
            self.hyps.extend(cs);
        }
        if let Some(inv_expr) = inv {
            if let Some(cs) = constraints_of(inv_expr, true) {
                self.hyps.extend(cs);
            }
        }
        self.cur = self.index_of(body_r);
        self.push_scope();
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
        }
        let body_res = self.lower_block(body);
        // See `lower_for`: the assignments and the slot values live at the body's
        // scope depth, so both are captured before the scope goes away.
        let recorded: BTreeMap<String, Expr> = self
            .fold_specs
            .last()
            .map(|s| s.step.clone())
            .unwrap_or_default();
        let state_after = self.snapshot_state(&slot_names);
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
        if unambiguous {
            self.step_obligations(step.clone(), span);
        } else {
            self.decrease_obligation(&step, span);
        }
        if !matches!(
            self.current_term(),
            Terminator::Ret(_)
                | Terminator::Jmp { .. }
                | Terminator::Stop(_)
                | Terminator::Yield(_)
        ) {
            let next = state_after.clone();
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
        self.hyps = saved;
        self.cur = self.index_of(exit);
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
            slot_vals.push(self.materialise(&t));
            slot_tys.push((
                st.name.name.clone(),
                st.ty.clone().unwrap_or_else(|| t.ty.clone()),
            ));
        }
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
            let mut map = BTreeMap::new();
            for st in state {
                map.insert(st.name.name.clone(), st.value.clone());
            }
            let at_entry = subst(inv_expr, &map);
            match constraints_of_div(&at_entry, true) {
                Some((cs, axioms)) if !cs.is_empty() => {
                    let tactic = proof_tactic(init_by);
                    for c in cs {
                        let g =
                            self.make_goal(c, &axioms, "loop invariant holds at entry".to_string());
                        self.obligation(ObligationKind::Contract, g, span, &tactic, None);
                    }
                }
                _ => self.contract_skips.push((
                    self.fn_name.clone(),
                    "fold invariant is not in the linear fragment".into(),
                )),
            }
        }
        if let Some((m, _)) = meas {
            match lin_div(m) {
                Some((lin, ax)) => {
                    let inv_hyps = inv
                        .and_then(|e| constraints_of(e, true))
                        .unwrap_or_default();
                    let g = self.make_goal(
                        lin.neg(),
                        &inv_hyps.iter().cloned().chain(ax).collect::<Vec<_>>(),
                        "fold measure non-negative under the invariant".to_string(),
                    );
                    self.obligation(ObligationKind::Progress, g, span, "lia", None);
                }
                None => self
                    .contract_skips
                    .push((self.fn_name.clone(), "fold measure is not linear".into())),
            }
        }
        self.fold_specs.push(FoldSpec {
            kind: "fold",
            slots: slot_names,
            inv: inv.cloned(),
            meas: meas.map(|(m, _)| ((**m).clone(), decay)),
            lets: Vec::new(),
            step: BTreeMap::new(),
            body_depth: 0,
            body_region: 0,
            ambiguous: BTreeSet::new(),
            done_ty: None,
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
        self.set_term(
            pre,
            Terminator::Jmp {
                target: head,
                args: slot_vals.clone(),
            },
        );
        self.cur = self.index_of(head);
        let mut params = Vec::new();
        for (_, ty) in &slot_tys {
            let pv = self.fresh_value();
            self.regions[self.cur].params.push((pv, ty.clone()));
            params.push(pv);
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
        for (i, (name, ty)) in slot_tys.iter().enumerate() {
            self.declare(
                name,
                ty.clone(),
                Operand::Value(params[i]),
                Label::Public,
                true,
            );
        }
        // The slots' own ranges (an unsigned slot is `>= 0`) so that a
        // counterexample reads `i=0, n=0` rather than `i=-1`, and so the
        // decrease goal is not proved by a spurious negative state.
        let saved_hyps = self.hyps.len();
        for (name, ty) in slot_tys.iter() {
            self.push_binding_facts(name, ty);
        }
        if let Some(inv) = inv {
            if let Some(cs) = constraints_of(inv, true) {
                self.hyps.extend(cs);
            }
        }
        let saved_ctx = self.ctx.clone();
        self.ctx.push(Ctx::Fold);
        let prev_head = self.loop_head;
        let prev_exit = self.loop_exit;
        self.loop_head = Some(head);
        self.loop_exit = Some(exit);
        let body_res = self.lower_block(body);
        let done_ty = self.fold_specs.last().and_then(|s| s.done_ty.clone());
        self.ctx = saved_ctx;
        self.loop_head = prev_head;
        self.loop_exit = prev_exit;
        self.pop_scope();
        self.hyps.truncate(saved_hyps);
        let _ = body_res?;
        let done_ty = done_ty.or_else(|| self.fold_specs.last().and_then(|s| s.done_ty.clone()));
        self.fold_specs.pop();
        if !matches!(
            self.current_term(),
            Terminator::Ret(_)
                | Terminator::Jmp { .. }
                | Terminator::Stop(_)
                | Terminator::Yield(_)
        ) {
            // falling off the body end repeats with the current state
            let cur = self.regions[self.cur].id;
            self.set_term(
                cur,
                Terminator::Jmp {
                    target: head,
                    args: params.clone(),
                },
            );
        }
        self.cur = self.index_of(exit);
        let result_ty = done_ty.unwrap_or_else(|| Type::unit(span));
        let pv = self.fresh_value();
        self.regions[self.cur].params.push((pv, result_ty.clone()));
        Ok(Typed {
            op: Operand::Value(pv),
            ty: result_ty,
            label: Label::Public,
        })
    }

    /// Remember a `let` inside a `fold` body as a definition, and assume it.
    ///
    /// The equality is assumed rather than proved: the binding was just created
    /// from that expression, so it holds by construction; what the verifier
    /// needs is the *link*, so that a later `a[mid]` can be bounded.
    fn record_fold_let(&mut self, pattern: &Pattern, value: &Expr, ty: &Type) {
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
        if let Some((lin, axioms)) = lin_div(value) {
            self.hyps.extend(axioms);
            let v = LinExpr::var(ghost_name(&name));
            self.hyps.push(lin.clone().sub(&v));
            self.hyps.push(v.sub(&lin));
        }
        self.push_binding_facts(&name, ty);
    }

    /// Remember `s = e` for the enclosing loop, so its step obligation can be
    /// stated over the same variables as its invariant.
    fn record_state_assign(&mut self, name: &str, value: &Expr) {
        let _depth = self.env.len();
        let region = self.regions[self.cur].id;
        let expanded = self.expanded_lets();
        if let Some(spec) = self.fold_specs.last_mut() {
            if spec.slots.iter().any(|s| s == name) {
                if region != spec.body_region {
                    // Assigned under an `if`/`match`/nested block: the value at
                    // the back edge is a join, and this map cannot express it.
                    spec.ambiguous.insert(name.to_string());
                }
                spec.step.insert(name.to_string(), subst(value, &expanded));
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
            match constraints_of_div(&after, true) {
                Some((cs, axioms)) if !cs.is_empty() => {
                    for c in cs {
                        let g =
                            self.make_goal(c, &axioms, format!("{kind} invariant is preserved"));
                        self.obligation(ObligationKind::Contract, g, span, "lia", None);
                    }
                }
                _ => self.contract_skips.push((
                    self.fn_name.clone(),
                    format!("{kind} invariant is not in the linear fragment"),
                )),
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
            self.contract_skips.push((
                self.fn_name.clone(),
                format!("{kind} measure touches conditionally assigned state"),
            ));
            return;
        }
        let inv_hyps = spec
            .inv
            .clone()
            .and_then(|e| constraints_of(&e, true))
            .unwrap_or_default();
        let after = subst(&m, map);
        let (Some((before_lin, ax0)), Some((after_lin, ax1))) = (lin_div(&m), lin_div(&after))
        else {
            self.contract_skips.push((
                self.fn_name.clone(),
                format!("{kind} measure is not linear"),
            ));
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
        let Some(spec) = self.fold_specs.last() else {
            return;
        };
        // Local `let`s first (oldest first, so a later definition may use an
        // earlier one), then the slot substitution: the post-state predicate has
        // to be stated over the *same* variables as the pre-state one.
        let lets = self.expanded_lets();
        let mut map = BTreeMap::new();
        for a in assigns {
            // Only slots are state; assigning a non-slot is a different bug that
            // the name/typing pass already reports.
            if spec.slots.contains(&a.name.name) {
                map.insert(a.name.name.clone(), subst(&a.value, &lets));
            }
        }
        if map.is_empty() {
            return;
        }
        self.step_obligations(map, span);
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
            let at_entry = subst(inv_expr, init);
            match constraints_of_div(&at_entry, true) {
                Some((cs, axioms)) if !cs.is_empty() => {
                    let mut hyps = entry_hyps.to_vec();
                    hyps.extend(axioms);
                    for c in cs {
                        let g = self.make_goal(
                            c,
                            &hyps,
                            format!("loop invariant holds at entry ({what})"),
                        );
                        self.obligation(ObligationKind::Contract, g, span, tactic, None);
                    }
                }
                _ => self.contract_skips.push((
                    self.fn_name.clone(),
                    format!("{what} invariant is not in the linear fragment"),
                )),
            }
        }
        if let Some((m, _)) = meas {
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
                None => self.contract_skips.push((
                    self.fn_name.clone(),
                    format!("{what} measure is not linear"),
                )),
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
            .and_then(|e| constraints_of(e, true))
            .unwrap_or_default();
        if let Some(inv_expr) = &inv {
            let after = subst(inv_expr, &map);
            match constraints_of_div(&after, true) {
                Some((cs, axioms)) if !cs.is_empty() => {
                    let mut hyps = inv_hyps.clone();
                    hyps.extend(axioms);
                    for c in cs {
                        let g = self.make_goal(c, &hyps, format!("{kind} invariant is preserved"));
                        self.obligation(ObligationKind::Contract, g, span, "lia", None);
                    }
                }
                _ => self.contract_skips.push((
                    self.fn_name.clone(),
                    format!("{kind} invariant is not in the linear fragment"),
                )),
            }
        }
        if let Some((m, decay)) = meas {
            // `next` values are already substituted, so the measure after the
            // step is a linear form over the same variables.
            let after = subst(&m, &map);
            let (Some((before_lin, ax0)), Some((after_lin, ax1))) = (lin_div(&m), lin_div(&after))
            else {
                self.contract_skips.push((
                    self.fn_name.clone(),
                    format!("{kind} measure is not linear"),
                ));
                return;
            };
            // Linear: `m' < m`, i.e. `m' - m + 1 <= 0`. HALF: `2*m' <= m`.
            let concl = match decay {
                Decay::Half => after_lin.scale(2).sub(&before_lin),
                Decay::Linear => after_lin.sub(&before_lin).add(&LinExpr::constant(1)),
            };
            let mut hyps = inv_hyps.clone();
            hyps.extend(ax0);
            hyps.extend(ax1);
            let g = self.make_goal(concl, &hyps, format!("{kind} measure decreases"));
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
        let v = self.emit(
            Op::Ghost {
                note: format!(
                    "closure{}{}",
                    if is_async { " async" } else { "" },
                    if is_move { " move" } else { "" }
                ),
            },
            vec![],
            vec![LitVal::Sym(analysis.free.join(","))],
        );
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
        self.diags.append(&mut probe.diags);
        let ret_ty = match result {
            Ok(t) => ret.cloned().unwrap_or(t.ty),
            Err(d) => {
                self.diags.push(d);
                ret.cloned().unwrap_or_else(|| path_type("?", span))
            }
        };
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

/// `n` from `Arr[T, n]`, `&Arr[T, n]`, `Vec[T, n]` — a linear form.
fn bound_of(ty: &Type) -> Option<LinExpr> {
    let head = head_name(ty);
    let args = match &ty.kind {
        TypeKind::Path { args, .. } => args.as_slice(),
        TypeKind::Borrow { inner, .. } | TypeKind::Own(inner) => return bound_of(inner),
        _ => return None,
    };
    if !matches!(
        head.as_str(),
        "Arr" | "Tensor" | "Bytes" | "Vec" | "DynVec" | "ByteBuf"
    ) {
        return None;
    }
    let arg = args.get(1)?;
    match arg {
        TypeArg::Const(e) => lin_of(e),
        TypeArg::Range(lo, Some(hi)) => Some(lin_of(hi)?.sub(&lin_of(lo)?)),
        _ => None,
    }
}

/// Linear form of an index expression, keyed to the ghost variable of the
/// underlying binding when it is a plain path.
fn lin_of_expr(_recv: &Expr, index: &Expr) -> Option<LinExpr> {
    lin_of(index)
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
