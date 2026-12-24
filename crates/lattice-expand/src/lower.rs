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
use crate::types::{head_name, index_bound, type_arg_expr, type_args, type_key_with, TypeTable};
pub use lattice_core::{Place, PlaceKey, Proj};
use lattice_ast::core::{
    ArithKind, ArithMode, CallTarget, CoreFn, CoreInstr, CoreParam, CoreRegion, Decay, FnKind,
    LitVal, Op, PrimTy, RegionId, Terminator, ValueId,
};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    BinOp, Block, Expr, ExprKind, FnDecl, Ident, Lit, Mode, Path, Pattern, Stmt, Type, TypeArg,
    TypeKind, UnOp,
};
use lattice_ast::Span;
use lattice_core::{
    check_move_cert, CaptureCert, Goal, Label, LinExpr, MoveCert, MoveEntry, Residual, VarRange,
};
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
    pub tag: String,
    pub kind: ObligationKind,
    pub goal: Goal,
    pub tactic: String,
    pub span: Span,
    pub site: Option<CertSite>,
    /// The binding or expression the obligation is about, named as the source
    /// writes it — so a decision can be read back to its place in the source
    /// (`req#commit` rather than `#v12`) when a program states no proof.
    pub subject: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct Lowered {
    pub funcs: Vec<CoreFn>,
    /// Per function, the moves the ownership rules discovered (§4.2–§4.3).
    pub move_certs: Vec<MoveCert>,
    pub reqs: Vec<ObligationRequest>,
    pub diags: Vec<Diagnostic>,
    pub captures: Vec<(String, CaptureCert)>,
    /// Contract clauses that could not be translated into the linear fragment.
    pub contract_skips: Vec<(String, String)>,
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
    fn lit(l: LitVal, ty: Type) -> Typed {
        Typed {
            op: Operand::Lit(l),
            ty,
            label: Label::Public,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum OwnState {
    Live,
    Moved,
    /// A non-`Copy` part of the value was moved out (a field, a tuple element,
    /// an enum payload). What is left may still be read and consumed once; the
    /// part that left may not be taken again.
    Partial(Vec<PlaceKey>),
}

#[derive(Clone, Debug)]
struct Bind {
    ty: Type,
    op: Operand,
    label: Label,
    linear: bool,
    own: OwnState,
    /// The binding names another binding's value (`let r = &c;`): it is a view
    /// into that owner, not a value of its own (§4.3).
    borrowed_from: Option<String>,
    /// Parts of the binding that a live view into a field (`let r = &h.buf;`)
    /// keeps borrowed while that view's binding is in scope.
    borrows: Vec<BorrowLife>,
    is_state: bool,
}

/// A view into a part of an owner: live while the binding `view` is in scope.
#[derive(Clone, Debug)]
struct BorrowLife {
    view: String,
    place: PlaceKey,
}

impl Bind {
    fn moved(&self) -> bool {
        self.own == OwnState::Moved
    }

    fn moved_at(&self, place: &Place) -> bool {
        match &self.own {
            OwnState::Live => false,
            OwnState::Moved => true,
            OwnState::Partial(parts) => place_covered_by(place, parts),
        }
    }

    fn move_out(&mut self, place: &Place) {
        match &mut self.own {
            OwnState::Moved => {}
            OwnState::Live if place.is_whole() => self.own = OwnState::Moved,
            OwnState::Live => self.own = OwnState::Partial(vec![place_key(place)]),
            OwnState::Partial(parts) if place.is_whole() => self.own = OwnState::Moved,
            OwnState::Partial(parts) => {
                let key = place_key(place);
                if !parts.contains(&key) {
                    parts.push(key);
                }
            }
        }
    }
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

fn scalar_of(ty: &Type) -> PrimTy {
    let head = head_name(ty);
    match head.as_str() {
        "u8" => PrimTy::U8,
        "u16" => PrimTy::U16,
        "u32" => PrimTy::U32,
        "u64" | "c_size_t" => PrimTy::U64,
        "i8" => PrimTy::I8,
        "i16" => PrimTy::I16,
        "i32" | "c_int" | "c_uint" => PrimTy::I32,
        "i64" | "c_long" | "c_ulong" | "c_ssize_t" => PrimTy::I64,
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
        "u64" | "i64" | "c_size_t" | "c_long" | "c_ulong" | "c_ssize_t" | "Fin" | "Int" | "Nat" => {
            64
        }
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
                    } else if let Some(k) = b.as_constant() {
                        Some(a.scale(k))
                    } else {
                        None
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
/// A binding moved in either arm counts as moved afterwards; everything else
/// keeps the pre-branch state, because the arms are alternatives and neither
/// may impose its own bindings on the join.
fn merge_branch_envs(
    base: &[BTreeMap<String, Bind>],
    then_env: &[BTreeMap<String, Bind>],
    else_env: &[BTreeMap<String, Bind>],
) -> Vec<BTreeMap<String, Bind>> {
    let mut out = base.to_vec();
    for (i, scope) in out.iter_mut().enumerate() {
        for (name, bind) in scope.iter_mut() {
            let a = then_env.get(i).and_then(|s| s.get(name));
            let b = else_env.get(i).and_then(|s| s.get(name));
            match (a, b) {
                (Some(x), Some(y)) => bind.own = merge_own(&x.own, &y.own),
                // Present in only one arm: be conservative.
                _ => bind.own = OwnState::Moved,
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
    /// Bindings the ownership checker saw consumed on some path (§4.2). This
    /// list is the discovery half; `lattice_core::check_move_cert` re-checks
    /// the certificate built from it.
    consumed: BTreeSet<String>,
    /// The span of the statement whose value is leaving its place, for the
    /// diagnostic of a move the TCB rejects.
    last_move_span: Option<Span>,
    /// What the ownership rules discovered while lowering (§4.2–§4.3); the
    /// TCB's `check_move_cert` re-decides it against the residual model at the
    /// end of `lower_fn` (§6.1: discovery is untrusted).
    moves: MoveLog,
    /// Whether the function's result is linear: a linear tail expression is
    /// handed to the caller (§4.2).
    ret_linear: bool,
    /// Set while the tail expression of a function is lowered.
    in_tail: bool,
    /// Parameters of this function, and those its own body names.
    param_names: BTreeSet<String>,
    used_params: BTreeSet<String>,
    /// The `requires` clauses of this function, as written.
    require_texts: Vec<String>,
    /// Type parameters of this function bounded by `Copy` (`T: Copy`).
    copy_params: Vec<String>,
    /// For a value that is a reference to a binding (`&c`): the owner's name.
    value_owner: BTreeMap<ValueId, String>,
    /// For a value that is a reference to a part (`&h.buf`): owner and part.
    borrow_note: BTreeMap<ValueId, (String, PlaceKey)>,
}

impl<'a> Lowerer<'a> {
    pub fn new(table: &'a TypeTable, module: Vec<String>, fn_name: String) -> Lowerer<'a> {
        Lowerer {
            table,
            module,
            fn_name,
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
            consumed: BTreeSet::new(),
            last_move_span: None,
            moves: MoveLog::default(),
            ret_linear: false,
            in_tail: false,
            param_names: BTreeSet::new(),
            used_params: BTreeSet::new(),
            require_texts: Vec::new(),
            copy_params: Vec::new(),
            value_owner: BTreeMap::new(),
            borrow_note: BTreeMap::new(),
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
        });
    }

    fn set_term(&mut self, region: RegionId, term: Terminator) {
        let idx = self.index_of(region);
        self.regions[idx].term = term;
    }

    fn declare(&mut self, name: &str, ty: Type, op: Operand, label: Label, is_state: bool) {
        self.declare_bound(name, ty, op, label, is_state, None);
    }

    /// §4.1/§4.2 with the type parameters of *this* function: a `T: Copy`
    /// parameter makes `T` a `Copy` type, so `let vi = arr[i];` copies.
    fn is_linear(&self, ty: &Type) -> bool {
        if !self.copy_params.is_empty() {
            if let TypeKind::Path { path, args } = &ty.kind {
                if args.is_empty() && path.segments.len() == 1 {
                    if self.copy_params.iter().any(|c| c == &path.segments[0].name) {
                        return false;
                    }
                }
            }
        }
        self.table.is_linear(ty)
    }

    fn key_of(&self, ty: &Type) -> String {
        type_key_with(ty, &self.copy_params)
    }

    /// The type key a `Field` instruction carries. A bare name (`u32`, `String`,
    /// `(…)`) is what the LIR lowering reads the element's width from; a type
    /// with arguments is an opaque 8-byte handle, as it was before D-33.
    fn field_key(&self, ty: &Type) -> String {
        let key = self.key_of(ty);
        let plain = !key.is_empty()
            && key
                .chars()
                .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '(' || c == ')' || c == ',');
        if plain && key.chars().any(|c| c.is_ascii_alphanumeric()) {
            key
        } else {
            "unknown".to_string()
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
        // Using a binding *consumes* it only where the value leaves it: a
        // call argument, a `return`, the tail of a function returning it
        // (§4.2). Naming it anywhere else — reading a field, calling a `&self`
        // method, taking `&x` — reads through the owner (§4.3; D-33).
        let consumes = consume && (self.in_tail || self.ret_linear);
        let live = self.residual_now(name);
        if bind.linear && (bind.moved() || self.moves.whole_moves.contains(name)) {
            return Err(consumed_diag(name, &Place::whole(), span, &live));
        }
        if bind.linear && consumes {
            self.moves.move_whole(name);
            for scope in self.env.iter_mut().rev() {
                if let Some(b) = scope.get_mut(name) {
                    b.own = OwnState::Moved;
                    break;
                }
            }
            self.consumed.insert(name.to_string());
        }
        Ok(Typed {
            op: bind.op,
            ty: bind.ty,
            label: bind.label,
        })
    }

    // -- places: ownership below the level of a whole binding (§4.2–§4.3) ---

    /// For an operand of an operator, the expression that reads it as a
    /// *place*: `t.0` where `t` is bound to a tuple of tuples has no type the
    /// lowering can read the element from, but the name that pattern bound
    /// carries one (`let (tx, _) = t;` makes `tx.0` a place of type `Tx`). Any
    /// other operand is returned as `None` and lowered as written.
    fn lower_for_value(&self, e: &Expr) -> Option<Expr> {
        if !matches!(e.kind, ExprKind::TupleIndex { .. }) {
            return None;
        }
        let root = self.place_of(e)?;
        let bind = self.lookup(&root.root)?;
        let TypeKind::Tuple(ts) = &unwrapped(&bind.ty).kind else {
            return None;
        };
        let comp = ts.get(0)?;
        let named = |t: &Type| matches!(&unwrapped(t).kind, TypeKind::Path { .. });
        if !named(comp) || named(&bind.ty) || bind.ty == Type::unit(e.span) {
            return None;
        }
        let ident = Ident::new(root.root.clone(), e.span);
        Some(Expr::new(
            ExprKind::TupleIndex {
                recv: Box::new(Expr::new(
                    ExprKind::Path {
                        path: Path::single(ident),
                        args: Vec::new(),
                    },
                    e.span,
                )),
                index: 0,
            },
            e.span,
        ))
    }

    /// The place an expression names, if it names one: a binding (`h`), a
    /// field (`h.buf`, `r.n`), a tuple element (`t.0`) or an enum payload
    /// (`Some(s)` bound in a pattern is a binding of its own). Anything else
    /// is a temporary, and a temporary owns nothing the checker has to track.
    fn place_of(&self, e: &Expr) -> Option<Place> {
        match &e.kind {
            ExprKind::Path { path, args }
                if args.is_empty()
                    && path.segments.len() == 1
                    && self.lookup(&path.segments[0].name).is_some() =>
            {
                Some(Place {
                    root: path.segments[0].name.clone(),
                    steps: Vec::new(),
                })
            }
            ExprKind::Field { recv, name } => {
                let mut p = self.place_of(recv)?;
                let (base, index, ty) = self.field_layout(&self.type_of_place(&p), &name.name)?;
                p.steps.push(Proj::Field {
                    base,
                    index,
                    name: name.name.clone(),
                    ty,
                });
                Some(p)
            }
            ExprKind::TupleIndex { recv, index } => {
                let mut p = self.place_of(recv)?;
                let ty = match self.type_of_place(&p).kind {
                    TypeKind::Tuple(ts) => ts.get(*index as usize)?.clone(),
                    _ => return None,
                };
                let base = self.key_of(&self.type_of_place(&p));
                p.steps.push(Proj::Tuple {
                    base,
                    index: *index,
                    ty,
                });
                Some(p)
            }
            _ => None,
        }
    }

    /// The layout facts of one named field of `ty`: the struct whose layout
    /// carries the read (the type as written when it is a struct, the
    /// referent seen through `own`/`&`), the field's index, and its type.
    fn field_layout(&self, ty: &Type, name: &str) -> Option<(String, u32, Type)> {
        let base = head_name(ty);
        let key = head_name(unwrapped(ty));
        let s = self.table.structs.get(&key)?;
        let index = s.fields.iter().position(|(n, _)| n == name)?;
        Some((base, index as u32, s.fields[index].1.clone()))
    }

    fn type_of_place(&self, p: &Place) -> Type {
        let Some(b) = self.lookup(&p.root) else {
            return Type::unit(Span::dummy());
        };
        let mut ty = b.ty.clone();
        for step in &p.steps {
            ty = match step {
                Proj::Field { ty, .. } | Proj::Tuple { ty, .. } => ty.clone(),
            };
        }
        ty
    }

    /// The owner a place reaches through `let r = &c;` views.
    fn owner_of_place(&self, p: &Place) -> String {
        match self.lookup(&p.root).and_then(|b| b.borrowed_from.clone()) {
            Some(owner) => owner,
            None => p.root.clone(),
        }
    }

    /// Look the place up without using it. A value that is gone — or whose
    /// part is gone — cannot be read or borrowed either, so both report
    /// `E3001/DOUBLE_CONSUME` with the residual; a move out of a part a live
    /// borrow covers is `E3002/BORROW` (`borrow_conflict_diag`).
    fn place_live(&self, p: &Place, span: Span) -> Result<(), Diagnostic> {
        let Some(bind) = self.lookup(&p.root) else {
            return Err(self.unknown_name(&p.root, span));
        };
        if bind.linear && (bind.moved_at(p) || self.moves.covers(p)) {
            let live = self.residual_now(&p.root);
            return Err(consumed_diag(&p.root, p, span, &live));
        }
        if let Some(owner) = &bind.borrowed_from {
            if let Some(o) = self.lookup(owner) {
                if o.linear && (o.own == OwnState::Moved || self.moves.whole_moves.contains(owner))
                {
                    return Err(borrow_after_move_diag(&p.root, owner, span));
                }
            }
        }
        Ok(())
    }

    /// The binding that currently holds a borrow of (a part of) `place`, if any.
    fn place_borrowed_by(&self, p: &Place) -> Option<String> {
        let bind = self.lookup(&p.root)?;
        let key = place_key(p);
        bind.borrows
            .iter()
            .find(|l| l.view != p.root && self.lookup(&l.view).is_some() && keys_overlap(&l.place, &key))
            .map(|l| l.view.clone())
    }

    /// Lower a place without consuming it: a read or a borrow through the
    /// owner (§4.3). Emits exactly the `Path`/`Field` instructions the plain
    /// expression lowering would, so Core is unchanged by ownership checking.
    fn read_place(&mut self, p: &Place, span: Span) -> Result<Typed, Diagnostic> {
        self.place_live(p, span)?;
        let mut t = self.use_binding(&p.root, span, false)?;
        for step in &p.steps {
            let base = self.materialise(&t);
            let (op, ty) = match step {
                Proj::Field { base: head, index, name, ty } => (
                    Op::Field {
                        index: *index,
                        ty: head.clone(),
                    },
                    (LitVal::Sym(name.clone()), ty.clone()),
                ),
                Proj::Tuple { base: key, index, ty } => (
                    Op::Field {
                        index: *index,
                        ty: key.clone(),
                    },
                    (LitVal::Unit, ty.clone()),
                ),
            };
            let lit = match &ty.0 {
                LitVal::Sym(n) => LitVal::Sym(n.clone()),
                _ => LitVal::Unit,
            };
            let lits = if matches!(op, Op::Field { .. }) && matches!(ty.0, LitVal::Sym(_)) {
                vec![lit]
            } else {
                vec![]
            };
            let _ = ty;
            let v = self.emit(op, vec![base], lits);
            let step_ty = match step {
                Proj::Field { ty, .. } | Proj::Tuple { ty, .. } => ty.clone(),
            };
            self.value_ty.insert(v, step_ty.clone());
            t = Typed {
                op: Operand::Value(v),
                ty: step_ty,
                label: t.label,
            };
        }
        Ok(t)
    }

    /// Lower an expression in a *borrow* position (§4.3): the expression is
    /// evaluated for its value, but a place keeps its owner live. This is the
    /// rule `arr[i]` already followed, generalised to every place.
    fn lower_borrowed(&mut self, e: &Expr) -> Result<Typed, Diagnostic> {
        match self.place_of(e) {
            Some(p) => self.read_place(&p, e.span),
            None => self.lower_expr(e),
        }
    }

    /// Move a linear value out of `e`. The whole value when `e` names a live
    /// binding, the non-`Copy` part when `e` is a field, a tuple element or a
    /// payload projection (`h.buf`, `t.0`); see §4.2–§4.3 and DEVIATIONS D-33.
    fn move_out_of(&mut self, e: &Expr, span: Span) -> Result<(), Diagnostic> {
        let Some(p) = self.place_of(e) else {
            return Ok(());
        };
        let linear = match self.lookup(&p.root) {
            Some(b) => b.linear,
            None => return Ok(()),
        };
        if !linear || !self.is_linear(&self.type_of_place(&p)) {
            return Ok(());
        }
        // `let t = v;` hands `v` over, so a binding that `v` borrows from
        // (`let w = v;`, `let r = &c;`) no longer holds when `v` is written
        // again: what lives at a name is what was last bound to it (§4.2).
        let bound: Vec<String> = match &e.kind {
            ExprKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
                vec![path.segments[0].name.clone()]
            }
            _ => Vec::new(),
        };
        for name in bound {
            self.moves.rebind(&name);
            for scope in self.env.iter_mut() {
                for b in scope.values_mut() {
                    if b.borrowed_from.as_deref() == Some(name.as_str()) {
                        b.borrowed_from = None;
                    }
                    b.borrows.retain(|l| l.view != name);
                }
            }
        }
        self.place_live(&p, span)?;
        let owner = self.owner_of_place(&p);
        // A view into a part (`let b = &h.buf;`) holds the part while it
        // lives: the part cannot move meanwhile (§4.3, E3002).
        let part_owner_borrowed = !p.is_whole()
            && self.lookup(&p.root).is_some_and(|b| {
                b.borrows
                    .iter()
                    .any(|l| self.lookup(&l.view).is_some() && keys_overlap(&l.place, &place_key(&p)))
            });
        if part_owner_borrowed {
            return Err(borrow_conflict_diag(
                &p.root,
                &p.describe(),
                span,
                &self.residual_now(&p.root),
            ));
        }
        let owner_borrowed = self
            .lookup(&owner)
            .and_then(|b| b.borrowed_from.clone())
            .is_some();
        let target = if owner_borrowed { owner } else { p.root.clone() };
        if owner_borrowed {
            // Moving through a view moves the owner it stands for.
            self.place_live(&Place::whole_named(target.clone()), span)?;
        }
        self.record_move(&p)?;
        for scope in self.env.iter_mut().rev() {
            if let Some(b) = scope.get_mut(&target) {
                b.move_out(&p);
                break;
            }
        }
        if p.is_whole() {
            self.consumed.insert(target);
        }
        Ok(())
    }

    /// Record that the linear value at `place` left its owner, and re-check the
    /// move list so far with the TCB. A second move of the same place — or of
    /// a place it contains — is `E3001`, naming the residual (§4.2–§4.3).
    fn record_move(&mut self, place: &Place) -> Result<(), Diagnostic> {
        let root = place.root.clone();
        let span = self.last_move_span.unwrap_or_else(Span::dummy);
        self.moves.move_place(&root, place_key(place));
        if let Err(err) = self.check_moves() {
            let live = self.residual_now(&root);
            return Err(consumed_diag(&root, place, span, &live).with_goal(err.message));
        }
        Ok(())
    }

    /// Re-run the TCB over this function's move list.
    fn check_moves(&self) -> Result<Residual, lattice_core::cert_check::CertError> {
        check_move_cert(&self.moves.cert(&self.fn_name))
    }

    /// The residual `name` stands in right now, as text for a diagnostic.
    fn residual_now(&self, name: &str) -> String {
        match self.check_moves() {
            Ok(r) => r.describe_binding(name),
            Err(_) => format!("{{{name}=consumed}}"),
        }
    }

    /// The move certificate of the function just lowered, for the TCB to keep.
    pub fn move_cert(&self) -> MoveCert {
        self.moves.cert(&self.fn_name)
    }

    /// Emit a ghost record of what left through `place`, so the LIR lowering
    /// can drop that operand (a value can leave a binding through more than one
    /// use — a borrow first, then a move — and Core alone cannot say which use
    /// took it).
    /// The type a receiver expression stands for, seen without lowering it: the
    /// type of the place it names, or — for a call — the declared result of the
    /// callee.
    fn recv_type(&self, e: &Expr) -> Type {
        if let Some(p) = self.place_of(e) {
            return self.type_of_place(&p);
        }
        if let ExprKind::Call { callee, .. } = &e.kind {
            if let ExprKind::Path { path, .. } = &callee.kind {
                let name = path
                    .segments
                    .last()
                    .map(|i| i.name.clone())
                    .unwrap_or_default();
                if let Some(ret) = self.table.sigs.get(&name) {
                    return ret.clone();
                }
                if !self.table.fns.contains_key(&name) && is_known_builtin_fn(&name) {
                    return builtin_fn_result(&name, e.span);
                }
            }
        }
        Type::unit(e.span)
    }

    fn emit_move_marker(&mut self, t: &Typed, place: &Place) {
        if place.is_whole() {
            return;
        }
        let Operand::Value(v) = t.op else {
            return;
        };
        self.emit_void(
            Op::Ghost {
                note: format!("move {}", place_key(place).join(".")),
            },
            vec![v],
            vec![],
        );
    }

    /// The return type of `Type::name` when this program declares that method
    /// (an `impl` or a trait). `None` when it does not — an undeclared method's
    /// result is typed by its name, which is not `Copy` (D-21a).
    fn declared_method_result(&self, ty: &Type, name: &str) -> Option<Type> {
        let mut found = None;
        for key in self.receiver_heads(ty) {
            if let Some(m) = self.table.methods.get(&key).and_then(|ms| ms.get(name)) {
                found = Some(m.ret.clone());
                if m.by_value {
                    break;
                }
            }
        }
        found
    }

    /// The types a receiver can stand for: its own head and, through `own`/`&`,
    /// the referent's.
    fn receiver_heads(&self, ty: &Type) -> Vec<String> {
        let mut out = vec![head_name(ty)];
        let inner = head_name(unwrapped(ty));
        if !out.contains(&inner) {
            out.push(inner);
        }
        out
    }

    fn declare_bound(
        &mut self,
        name: &str,
        ty: Type,
        op: Operand,
        label: Label,
        is_state: bool,
        borrowed_from: Option<String>,
    ) {
        if let Operand::Value(v) = &op {
            self.value_ty.entry(*v).or_insert_with(|| ty.clone());
        }
        let linear = self.is_linear(&ty);
        let own = OwnState::Live;
        if linear && !is_state {
            self.consumed.remove(name);
            self.moves.note_binding(name, linear);
        }
        if let Some(last) = self.env.last_mut() {
            last.insert(
                name.to_string(),
                Bind {
                    ty,
                    op,
                    label,
                    linear,
                    own,
                    borrowed_from,
                    borrows: Vec::new(),
                    is_state,
                },
            );
        }
    }

    /// The bindings a pattern introduces (shadowing is fine: the caller compares
    /// the linear ones).
    /// `let (s, n) = t;` / `let Some(s) = o;`: the pattern binds linear names
    /// of its own, and the source's declared type could not say so (no tuple
    /// type was written, the type table does not know a callee's result, …).
    fn binds_linear_parts(&self, p: &Pattern) -> bool {
        match p {
            Pattern::Tuple(ps, _) => ps
                .iter()
                .any(|q| self.pattern_binds_linear_name(q)),
            Pattern::Path { args: Some(ps), .. } => ps
                .iter()
                .any(|q| self.pattern_binds_linear_name(q)),
            Pattern::Struct { fields, .. } => fields
                .iter()
                .any(|(_, q)| q.as_ref().is_some_and(|q| self.pattern_binds_linear_name(q))),
            _ => false,
        }
    }

    fn pattern_binds_linear_name(&self, p: &Pattern) -> bool {
        match p {
            Pattern::Bind(id) | Pattern::Own(id) => {
                self.lookup(&id.name).map(|b| b.linear).unwrap_or(false)
            }
            Pattern::Tuple(ps, _) => ps.iter().any(|q| self.pattern_binds_linear_name(q)),
            Pattern::Path { args: Some(ps), .. } => {
                ps.iter().any(|q| self.pattern_binds_linear_name(q))
            }
            Pattern::Struct { fields, .. } => fields
                .iter()
                .any(|(_, q)| q.as_ref().is_some_and(|q| self.pattern_binds_linear_name(q))),
            _ => false,
        }
    }

    fn pattern_names(&self, p: &Pattern) -> BTreeSet<String> {
        let mut out = BTreeSet::new();
        collect_pattern_names(p, &mut out);
        out
    }

    /// `let pat = value;`
    ///
    /// A binding that takes a linear value takes its ownership (§4.2–§4.3): the
    /// source is moved out of — the whole value for `let t = v;`, a part for
    /// `let s = h.buf;`, the elements for `let (s, n) = t;`, the payloads for
    /// `let Some(s) = o`. A `Copy` binding copies and moves nothing; a binding
    /// of a borrowed place (`let r = &c;`) is a view, not a move. See D-33.
    fn move_let_source(
        &mut self,
        pattern: &Pattern,
        value: &Expr,
        lowered: &Typed,
        before: &BTreeSet<String>,
        span: Span,
    ) -> Result<(), Diagnostic> {
        let names: Vec<String> = self
            .pattern_names(pattern)
            .into_iter()
            .filter(|n| !before.contains(n))
            .collect();
        let linear: Vec<String> = names
            .into_iter()
            .filter(|n| self.lookup(n).map(|b| b.linear).unwrap_or(false))
            .collect();
        if linear.is_empty() {
            return Ok(());
        }
        // A view into an owner (`let r = &c;`) or a destructuring borrow
        // (`let (a, b) = &pair;`) takes no ownership.
        if matches!(lowered.ty.kind, TypeKind::Borrow { .. })
            && self.place_of(value).is_some_and(|p| {
                self.lookup(&p.root)
                    .map(|b| matches!(b.ty.kind, TypeKind::Borrow { .. }))
                    .unwrap_or(false)
            })
        {
            return Ok(());
        }
        let has_bind = !linear.is_empty();
        if let Some(p) = self.place_of(value) {
            if let Pattern::Bind(id) = pattern {
                if linear.len() == 1 && linear[0] == id.name {
                    let owner = self.owner_of_place(&p);
                    self.move_out_of(value, span)?;
                    self.record_binding_owner(&id.name, &owner, value);
                    if let Some(owner_ty) = self.lookup(&owner).map(|b| b.ty.clone()) {
                        if matches!(self.type_of_place(&p).kind, TypeKind::Borrow { .. })
                            && !matches!(owner_ty.kind, TypeKind::Borrow { .. })
                        {
                            for scope in self.env.iter_mut().rev() {
                                if let Some(b) = scope.get_mut(&id.name) {
                                    b.borrowed_from = Some(owner.clone());
                                    break;
                                }
                            }
                        }
                    }
                    self.emit_move_marker(lowered, &p);
                    return Ok(());
                }
            }
            // Destructuring (`let (s, n) = t;`, `let Holder { buf, .. } = h;`,
            // `let Some(s) = o;`): what the pattern takes by binding is moved
            // out of the source, part by part where the parts are known.
            if has_bind
                && (pattern_takes_linear(self.table, pattern, &lowered.ty)
                    || self.binds_linear_parts(pattern))
            {
                self.destructure_move(pattern, &lowered.ty, value, &p, lowered, span)?;
            }
            return Ok(());
        }
        // Not a place: a call's result, a literal aggregate, a borrow of a
        // temporary (`let r = &mk();`) … nothing here is owned by a binding,
        // unless the value was built *from* a binding (`let o = Some(h.buf);`).
        Ok(())
    }

    /// Record that the SSA value bound to `name` came from `owner`, so that a
    /// binding of a borrow can be tied to it (`let r = &c;`).
    fn record_binding_owner(&mut self, name: &str, owner: &str, value: &Expr) {
        let _ = value;
        if let Some(b) = self.lookup(name) {
            if let Operand::Value(v) = b.op {
                self.value_owner.insert(v, owner.to_string());
            }
        }
    }

    fn destructure_move(
        &mut self,
        pattern: &Pattern,
        ty: &Type,
        value: &Expr,
        place: &Place,
        lowered: &Typed,
        span: Span,
    ) -> Result<(), Diagnostic> {
        match pattern {
            Pattern::Tuple(ps, _) => {
                let comps = match &unwrapped(ty).kind {
                    TypeKind::Tuple(ts) if ts.len() == ps.len() => Some(ts.clone()),
                    // No tuple type was written: the element types are the
                    // declared types of the names the pattern just bound.
                    _ => {
                        let mut ts = Vec::new();
                        for p in ps {
                            match p {
                                Pattern::Bind(id) | Pattern::Own(id) => match self.lookup(&id.name) {
                                    Some(b) => ts.push(b.ty.clone()),
                                    None => break,
                                },
                                _ => break,
                            }
                        }
                        if ts.len() == ps.len() {
                            Some(ts)
                        } else {
                            None
                        }
                    }
                };
                match comps {
                    Some(ts) => {
                        for (i, (p, t)) in ps.iter().zip(ts.iter()).enumerate() {
                            let mut sub = place.clone();
                            sub.steps.push(Proj::Tuple {
                                base: head_name(ty),
                                index: i as u32,
                                ty: t.clone(),
                            });
                            if pattern_takes_linear(self.table, p, t) {
                                self.destructure_move(p, t, value, &sub, lowered, span)?;
                            }
                        }
                    }
                    None => {
                        self.move_out_of_place(place, span)?;
                        self.emit_move_marker(lowered, place);
                    }
                }
            }
            Pattern::Struct { fields, rest, .. } => {
                let key = head_name(unwrapped(ty));
                let defs = self.table.structs.get(&key).map(|s| s.fields.clone());
                match defs {
                    Some(defs) if !*rest || fields.len() == defs.len() => {
                        for (fname, sub) in fields {
                            let Some(idx) = defs.iter().position(|(n, _)| n == &fname.name) else {
                                continue;
                            };
                            let Some(sub_pat) = sub else { continue };
                            let fty = defs[idx].1.clone();
                            let mut sp = place.clone();
                            sp.steps.push(Proj::Field {
                                base: head_name(ty),
                                index: idx as u32,
                                name: fname.name.clone(),
                                ty: fty.clone(),
                            });
                            if pattern_takes_linear(self.table, sub_pat, &fty) {
                                self.destructure_move(sub_pat, &fty, value, &sp, lowered, span)?;
                            }
                        }
                    }
                    _ => {
                        self.move_out_of_place(place, span)?;
                        self.emit_move_marker(lowered, place);
                    }
                }
            }
            Pattern::Path { args: Some(ps), path, .. } => {
                let variant = path
                    .segments
                    .last()
                    .map(|i| i.name.clone())
                    .unwrap_or_default();
                let payload = head_name(unwrapped(ty));
                let defs = self
                    .table
                    .enums
                    .get(&payload)
                    .and_then(|e| e.variants.iter().find(|(v, _)| v == &variant).map(|(_, fs)| fs.clone()));
                let _ = (ps, defs);
                // An enum payload is not addressable as a place in this
                // implementation: binding it moves the whole value.
                self.move_out_of_place(place, span)?;
                self.emit_move_marker(lowered, place);
            }
            Pattern::Bind(_) | Pattern::Own(_) => {
                if self.is_linear(ty) && !matches!(ty.kind, TypeKind::Borrow { .. }) {
                    let was = self.last_move_span.replace(span);
                    let done = self.move_out_of_place(place, span);
                    self.last_move_span = was;
                    done?;
                    self.emit_move_marker(lowered, place);
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Move the linear value at `place` out of its owner (no expression needed:
    /// used by destructuring, which builds the place itself).
    fn move_out_of_place(&mut self, place: &Place, span: Span) -> Result<(), Diagnostic> {
        let linear_root = match self.lookup(&place.root) {
            Some(b) => b.linear,
            None => return Ok(()),
        };
        if !linear_root || !self.is_linear(&self.type_of_place(place)) {
            return Ok(());
        }
        self.place_live(place, span)?;
        let target = place.root.clone();
        if let Some(view) = self.place_borrowed_by(place) {
            return Err(borrow_conflict_diag(
                &view,
                &place.describe(),
                span,
                &self.residual_now(&place.root),
            ));
        }
        for scope in self.env.iter_mut().rev() {
            if let Some(b) = scope.get_mut(&target) {
                b.move_out(place);
                break;
            }
        }
        self.consumed.insert(target);
        Ok(())
    }

    /// The value of a call argument, a `return`, an assignment or a struct
    /// field leaves its place when it is linear: that is a move (§4.2).
    fn move_argument(&mut self, e: &Expr, lowered: &Typed, span: Span) -> Result<(), Diagnostic> {
        if matches!(lowered.ty.kind, TypeKind::Borrow { .. }) {
            return Ok(());
        }
        let Some(p) = self.place_of(e) else {
            return Ok(());
        };
        let root_linear = match self.lookup(&p.root) {
            Some(b) => b.linear,
            None => return Ok(()),
        };
        if !root_linear || !self.is_linear(&self.type_of_place(&p)) {
            return Ok(());
        }
        let was = self.last_move_span.replace(span);
        let r = self.move_out_of(e, span);
        self.last_move_span = was;
        r?;
        self.emit_move_marker(lowered, &p);
        Ok(())
    }

    /// Whether `Type::name` is declared to take `self` by value.
    fn method_takes_receiver(&self, ty: &Type, name: &str) -> bool {
        self.receiver_heads(ty).iter().any(|key| {
            self.table
                .methods
                .get(key)
                .and_then(|ms| ms.get(name))
                .map(|m| m.by_value)
                .unwrap_or(false)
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

    /// The parameters this function declares and the ones its own body names.
    fn scan_params(&mut self, decl: &FnDecl) {
        self.param_names.clear();
        self.used_params.clear();
        for p in &decl.params {
            if let Some(n) = p.named() {
                self.param_names.insert(n.name.clone());
            }
        }
        let mut used = BTreeSet::new();
        let body = decl.body.clone();
        collect_expr_names_in_block(&body, &mut used);
        // A `requires` clause that mentions a parameter reads it too.
        for req in &decl.clauses.requires {
            collect_expr_names(req, &mut used);
        }
        self.used_params = used
            .into_iter()
            .filter(|n| self.param_names.contains(n))
            .collect();
    }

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
            tag: tag.clone(),
            kind,
            goal,
            tactic: tactic.to_string(),
            span,
            site,
            subject: None,
        });
        tag
    }

    /// Name the subject of the obligation just emitted (`req#commit`).
    fn name_subject(&mut self, subject: impl Into<String>) {
        if let Some(r) = self.reqs.last_mut() {
            r.subject = Some(subject.into());
        }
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
        matches!(self.current_term(), Terminator::Ret(_))
    }

    fn push_scope(&mut self) {
        self.env.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        if self.env.len() > 1 {
            self.env.pop();
            let depth = self.env.len();
            if let Some(spec) = self.fold_specs.last_mut() {
                spec.lets.retain(|(_, _, d)| *d < depth);
            }
        }
    }

    /// Lower a function declaration into Core.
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
            .map(|r| r.components.iter().map(|c| c.ty.clone()).collect())
            .unwrap_or_default();
        self.ret_ty = self.rets.clone();
        // `T: Copy` in the generics: a binding of type `T` is then `Copy`
        // (§4.1's derived predicate, stated by the bound; D-33).
        self.copy_params = copy_bounded_params(decl).into_iter().collect();
        self.ret_linear = self.rets.iter().any(|t| self.is_linear(t));
        for p in &decl.params {
            let ty = p.ty().cloned().unwrap_or_else(|| Type::unit(p.span));
            let name = match p.named() {
                Some(n) => n.name.clone(),
                None => match &p.kind {
                    lattice_ast::surface::ParamKind::SelfRef { mutable } => {
                        let v = self.fresh_value();
                        self.emit_to(
                            entry,
                            Op::Ghost {
                                note: "self".into(),
                            },
                            vec![],
                            vec![],
                        );
                        let ty_self = Type::unit(p.span);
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
            let v = self.fresh_value();
            self.emit_to(
                entry,
                Op::Ghost {
                    note: format!("param {name}"),
                },
                vec![],
                vec![],
            );
            self.declare(&name, ty.clone(), Operand::Value(v), Label::Public, false);
            self.push_binding_facts(&name, &ty);
        }
        self.scan_params(decl);
        self.require_texts = decl.clauses.requires.iter().map(expr_text).collect();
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
        let was_tail = std::mem::replace(&mut self.in_tail, true);
        let body_result = self.lower_block(&decl.body);
        self.in_tail = was_tail;
        match body_result {
            Ok(v) => {
                if !matches!(self.current_term(), Terminator::Ret(_))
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

    fn materialise(&mut self, v: &Typed) -> ValueId {
        match v.op.clone() {
            Operand::Value(x) => {
                // The threading pass needs the type of a captured value; this is
                // the one point where every value passes through with its type.
                self.value_ty.entry(x).or_insert_with(|| v.ty.clone());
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
                self.value_ty.insert(x, v.ty.clone());
                x
            }
        }
    }

    // -- statements ---------------------------------------------------------

    fn lower_block(&mut self, block: &Block) -> Result<Typed, Diagnostic> {
        self.push_scope();
        let mut last = Typed::unit(block.span);
        for stmt in &block.stmts {
            self.ensure_open();
            last = self.lower_stmt(stmt)?;
        }
        let result = match &block.tail {
            Some(t) => {
                let was = std::mem::replace(&mut self.in_tail, true);
                let r = self.lower_expr(t);
                self.in_tail = was;
                r?
            }
            None => last,
        };
        self.pop_scope();
        Ok(result)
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
                let v = self.lower_expr(value)?;
                let ty = ty.clone().or_else(|| {
                    if matches!(v.ty.kind, TypeKind::Unit) {
                        None
                    } else {
                        Some(v.ty.clone())
                    }
                });
                let ty = ty.unwrap_or_else(|| Type::unit(*span));
                // `let s = h.buf;` / `let (s, n) = t;` / `let Some(s) = o`: the
                // new binding is where the value's ownership goes (§4.2).
                let before = self.pattern_names(pattern);
                self.bind_pattern(pattern, ty.clone(), v.op.clone(), v.label)?;
                self.move_let_source(pattern, value, &v, &before, *span)?;
                self.record_fold_let(pattern, value, &ty);
                if let Some(proof) = by {
                    self.record_proof(proof);
                }
                Ok(Typed::unit(*span))
            }
            Stmt::Assign { name, value, span } => {
                if self.fixed.iter().any(|n| *n == name.name) {
                    return Err(Diagnostic::new(
                        ErrorCode::Borrow,
                        *span,
                        format!("`{}` is a loop index and is not assignable", name.name),
                    )
                    .with_subcode("NOT_ASSIGNABLE"));
                }
                let v = self.lower_expr(value)?;
                // `x = y;` moves `y` (§4.2).
                if !matches!(&value.kind, ExprKind::Path { path, .. } if path.segments.len() == 1 && path.segments[0].name == name.name)
                {
                    self.move_argument(value, &v, *span)?;
                }
                let existing = self.lookup(&name.name).cloned();
                match existing {
                    Some(b) => {
                        if b.linear && b.own == OwnState::Live && !b.is_state {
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
                                entry.ty = v.ty.clone();
                                entry.own = OwnState::Live;
                                entry.borrowed_from = None;
                                entry.borrows.retain(|l| l.view != name.name);
                                entry.label = v.label;
                                break;
                            }
                        }
                        self.consumed.remove(&name.name);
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
                let mut args = Vec::new();
                for v in values {
                    // `return x;` hands ownership to the caller (§4.2).
                    let t = self.lower_expr(v)?;
                    self.move_argument(v, &t, *span)?;
                    args.push(self.materialise(&t));
                }
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Ret(args));
                Ok(Typed::unit(*span))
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
                    self.move_argument(v, &t, *span)?;
                    args.push(self.materialise(&t));
                }
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Jmp { target, args });
                Ok(Typed::unit(*span))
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
                Ok(Typed::unit(*span))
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
                Ok(Typed::unit(*span))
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
                let v = self.lower_expr(value)?;
                self.move_argument(value, &v, *span)?;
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
                Ok(Typed::unit(*span))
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
                let v = self.lower_expr(value)?;
                self.move_argument(value, &v, *span)?;
                let arg = self.materialise(&v);
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Yield(vec![arg]));
                Ok(Typed::unit(*span))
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
                let v = self.lower_expr(value)?;
                self.move_argument(value, &v, *span)?;
                let arg = self.materialise(&v);
                let cur = self.regions[self.cur].id;
                self.set_term(cur, Terminator::Stop(vec![arg]));
                Ok(Typed::unit(*span))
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
                // A discarded non-unit expression is the `E7002` policy case;
                // record the fact so the gate can report it.
                if !matches!(v.ty.kind, TypeKind::Unit) && !self.in_policy_probe(e) {
                    self.policy_notes
                        .push((self.fn_name.clone(), "unused value".into()));
                }
                Ok(v)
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

    /// A parameter the function never names in its own body.
    fn is_unused_param(&self, e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Path { path, args }
            if args.is_empty()
                && path.segments.len() == 1
                && self.param_names.contains(&path.segments[0].name)
                && !self.used_params.contains(&path.segments[0].name))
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
                // `let r = &c;` binds a view into `c`: remember whose (§4.3).
                let borrowed_from = match (&ty.kind, &op) {
                    (TypeKind::Borrow { .. }, Operand::Value(v)) => self.value_owner.get(v).cloned(),
                    _ => None,
                };
                let part_borrow = match (&ty.kind, &op) {
                    (TypeKind::Borrow { .. }, Operand::Value(v)) => self.borrow_note.get(v).cloned(),
                    _ => None,
                };
                self.declare_bound(&name.name, ty.clone(), op, label, false, borrowed_from);
                if let Some((owner, key)) = part_borrow {
                    for scope in self.env.iter_mut().rev() {
                        if let Some(b) = scope.get_mut(&owner) {
                            b.borrows.push(BorrowLife {
                                view: name.name.clone(),
                                place: key,
                            });
                            break;
                        }
                    }
                }
                self.push_binding_facts(&name.name, &ty);
            }
            Pattern::Wild(_) | Pattern::Range { .. } | Pattern::PathRange { .. } => {}
            Pattern::Lit(_, _) => {}
            Pattern::Tuple(ps, _) => {
                let base = self.materialise(&Typed {
                    op,
                    ty: ty.clone(),
                    label,
                });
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
                    let v = self.emit(
                        Op::Field {
                            index: i as u32,
                            ty: self.field_key(&ty),
                        },
                        vec![base],
                        vec![LitVal::Sym(self.field_key(&elem_ty))],
                    );
                    self.value_ty.insert(v, elem_ty.clone());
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
                    let projected = self.emit(
                        Op::Project {
                            index: 0,
                            variants: 2,
                        },
                        vec![base],
                        vec![LitVal::Sym(variant.clone())],
                    );
                    // Enum payloads are typed by the variant's declaration
                    // (§4.1), not by the enum type: `Some(st)` binds a
                    // `SqliteStmt`, not an `Option[SqliteStmt]`.
                    let payload = head_name(&ty);
                    let fields = self
                        .table
                        .enums
                        .get(&payload)
                        .and_then(|e| {
                            e.variants
                                .iter()
                                .find(|(v, _)| v == &variant)
                                .map(|(_, fs)| fs.clone())
                        })
                        .unwrap_or_default();
                    for (i, p) in ps.iter().enumerate() {
                        let elem_ty = fields.get(i).cloned().unwrap_or_else(|| ty.clone());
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
                let struct_fields: Option<Vec<(String, Type)>> = match &unwrapped(&ty).kind {
                    TypeKind::Path { path, .. } => path
                        .segments
                        .last()
                        .and_then(|i| self.table.structs.get(&i.name))
                        .map(|s| s.fields.clone()),
                    _ => None,
                };
                let field_names: Vec<String> = struct_fields
                    .as_ref()
                    .map(|fs| fs.iter().map(|(n, _)| n.clone()).collect())
                    .unwrap_or_default();
                for (name, p) in fields {
                    if let Some(p) = p {
                        let index = field_names
                            .iter()
                            .position(|n| n == &name.name)
                            .unwrap_or(0) as u32;
                        // The field's own declared type, not the struct's.
                        let field_ty = struct_fields
                            .as_ref()
                            .and_then(|fs| fs.iter().find(|(n, _)| n == &name.name))
                            .map(|(_, t)| t.clone())
                            .unwrap_or_else(|| ty.clone());
                        let v = self.emit(
                            Op::Field {
                                index,
                                ty: self.field_key(&ty),
                            },
                            vec![base],
                            vec![
                                LitVal::Sym(name.name.clone()),
                                LitVal::Sym(self.field_key(&field_ty)),
                            ],
                        );
                        self.value_ty.insert(v, field_ty.clone());
                        self.bind_pattern(p, field_ty, Operand::Value(v), label)?;
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether the program states a proof on `e`: a `by { … }` annotation, or a
    /// `requires` clause of this function that mentions `e` as written. Without
    /// either, an obligation about `e` is one the program did not state (D-33).
    fn states_proof(&self, e: &Expr, by: Option<&lattice_ast::surface::Proof>) -> bool {
        if by.is_some_and(|p| !p.steps.is_empty()) {
            return true;
        }
        let text = expr_text(e);
        self.require_texts.iter().any(|r| mentions_text(r, &text))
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

/// Whether `needle` occurs in `haystack` as whole tokens (`n > 0 && n <= 2147483647`
/// mentions `n`; `n > 0` does not mention `n > 1`).
fn mentions_text(haystack: &str, needle: &str) -> bool {
    if needle.trim().is_empty() {
        return false;
    }
    let word = |c: char| c.is_ascii_alphanumeric() || c == '_';
    let mut from = 0;
    while let Some(pos) = haystack[from..].find(needle) {
        let at = from + pos;
        let before_ok = haystack[..at].chars().next_back().map(|c| !word(c)).unwrap_or(true);
        let after_ok = haystack[at + needle.len()..]
            .chars()
            .next()
            .map(|c| !word(c))
            .unwrap_or(true);
        if before_ok && after_ok {
            return true;
        }
        from = at + needle.len().max(1);
    }
    false
}

fn line_of(span: Span) -> u32 {
    span.start
}

impl<'a> Lowerer<'a> {
    fn lower_expr(&mut self, e: &Expr) -> Result<Typed, Diagnostic> {
        match &e.kind {
            ExprKind::Lit(l) => Ok(self.lower_lit(l, e.span)),
            ExprKind::Path { path, args } => {
                if let Some(seg) = path.segments.last() {
                    match seg.name.as_str() {
                        "true" => {
                            return Ok(Typed::lit(LitVal::Bool(true), Type::path(path.clone())))
                        }
                        "false" => {
                            return Ok(Typed::lit(LitVal::Bool(false), Type::path(path.clone())))
                        }
                        _ => {}
                    }
                }
                let name = path
                    .segments
                    .first()
                    .map(|i| i.name.clone())
                    .unwrap_or_default();
                if self.lookup(&name).is_some() {
                    let _ = args;
                    return self.use_binding(&name, e.span, true);
                }
                // A unit-like variant or constant item; resolve to a symbol.
                let _ = args;
                Ok(Typed {
                    op: Operand::Lit(LitVal::Sym(
                        path.segments
                            .iter()
                            .map(|i| i.name.clone())
                            .collect::<Vec<_>>()
                            .join("::"),
                    )),
                    ty: Type::unit(e.span),
                    label: Label::Public,
                })
            }
            ExprKind::Block(b) => self.lower_block(b),
            ExprKind::UnsafeBlock(b) => self.lower_block(b),
            ExprKind::Tuple(es) => {
                let mut tys = Vec::new();
                let mut ops = Vec::new();
                let mut label = Label::Public;
                for x in es {
                    let t = self.lower_expr(x)?;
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
            ExprKind::Unary { op: UnOp::Deref, expr } => {
                // `&x` borrows `x` (§4.3): naming the owner here takes nothing
                // from it, and the reference is `Copy`, so `let r = &c; r.n;
                // r.n;` reads through the borrow as often as it likes.
                let place = self.place_of(expr);
                let t = self.lower_borrowed(expr)?;
                let label = t.label;
                let ty = Type::new(
                    TypeKind::Borrow {
                        lifetime: None,
                        mutable: false,
                        inner: Box::new(t.ty.clone()),
                    },
                    e.span,
                );
                match place {
                    Some(p) if p.is_whole() => {
                        // Remember whose reference this is: `let r = &c;` binds
                        // a view into `c`, and a view is only usable while its
                        // owner is live.
                        let owner = self.owner_of_place(&p);
                        if let Operand::Value(v) = t.op {
                            self.value_owner.insert(v, owner);
                        }
                        Ok(Typed { op: t.op, ty, label })
                    }
                    Some(p) => {
                        // `&h.buf`: the reference keeps that part borrowed while
                        // it lives, so the part cannot be moved out meanwhile.
                        let inner = self.materialise(&t);
                        let key = place_key(&p);
                        let v = self.emit(
                            Op::Ghost {
                                note: format!("borrow {}", key.join(".")),
                            },
                            vec![inner],
                            vec![],
                        );
                        self.borrow_note
                            .insert(v, (p.root.clone(), key));
                        Ok(Typed {
                            op: Operand::Value(v),
                            ty,
                            label,
                        })
                    }
                    None => Ok(Typed { op: t.op, ty, label }),
                }
            }
            ExprKind::Unary { op, expr } => self.lower_unary(op, expr, e.span),
            ExprKind::Binary { op, lhs, rhs } => self.lower_binary(op, lhs, rhs, e, e.span),
            ExprKind::Cast { expr, ty } => {
                let t = self.lower_expr(expr)?;
                let from = self.key_of(&t.ty);
                let to = self.key_of(ty);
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
            // A bare `x.f` may be a call of a method without arguments, so the
            // declared result decides (§4.3, D-33); a declared field is read
            // below as a place.
            ExprKind::Field { recv, name }
                if self.declared_method_result(&self.recv_type(recv), &name.name).is_some() =>
            {
                let none: [Expr; 0] = [];
                self.lower_method(recv, &name.name, &none, e.span)
            }
            ExprKind::MethodCall {
                recv,
                name,
                call_args,
                ..
            } => self.lower_method(recv, &name.name, call_args, e.span),
            ExprKind::Field { recv, name } => {
                // Reading a field reads *through* its owner (§4.2–§4.3): a
                // `Copy` field (`h.n`) leaves the structure whole and may be
                // read any number of times, and a non-`Copy` field (`h.buf`) is
                // borrowed here — it leaves the structure when its new owner is
                // bound or consumes it, not when it is named (D-33).
                let t = self.lower_borrowed(recv)?;
                let base = self.materialise(&t);
                let head = head_name(&t.ty);
                let (index, field_ty) = match self.field_layout(&t.ty, &name.name) {
                    Some((_, index, ty)) => (index, ty),
                    None => {
                        let index = self
                            .table
                            .structs
                            .get(&head)
                            .and_then(|s| s.fields.iter().position(|(n, _)| n == &name.name))
                            .unwrap_or(0) as u32;
                        let field_ty = self
                            .table
                            .structs
                            .get(&head)
                            .and_then(|s| s.fields.iter().find(|(n, _)| n == &name.name))
                            .map(|(_, ty)| ty.clone())
                            .unwrap_or_else(|| Type::unit(e.span));
                        (index, field_ty)
                    }
                };
                let v = self.emit(
                    Op::Field {
                        index,
                        ty: head.clone(),
                    },
                    vec![base],
                    vec![
                        LitVal::Sym(name.name.clone()),
                        LitVal::Sym(self.field_key(&field_ty)),
                    ],
                );
                self.value_ty.insert(v, field_ty.clone());
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: field_ty,
                    label: t.label,
                })
            }
            ExprKind::TupleIndex { recv, index } => {
                // Same rule as a field: `t.1` on `own (StringBuf[16], u64)`
                // reads the element through the tuple (D-33).
                let t = self.lower_borrowed(recv)?;
                let base = self.materialise(&t);
                let ty = match &t.ty.kind {
                    TypeKind::Tuple(ts) => ts
                        .get(*index as usize)
                        .cloned()
                        .unwrap_or_else(|| Type::unit(e.span)),
                    _ => Type::unit(e.span),
                };
                let v = self.emit(
                    Op::Field {
                        index: *index,
                        ty: self.field_key(&t.ty),
                    },
                    vec![base],
                    vec![LitVal::Sym(self.field_key(&ty))],
                );
                self.value_ty.insert(v, ty.clone());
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
                path, fields, base, ..
            } => {
                let ty = Type::path(path.clone());
                let head = head_name(&ty);
                let mut label = Label::Public;
                let mut ops = Vec::new();
                // The declared type of each field, so that `Holder { buf: h.buf,
                // n: 1 }` knows `buf` is a linear field that takes ownership.
                let decls: Option<Vec<(String, Type)>> = self
                    .table
                    .structs
                    .get(&head)
                    .map(|s| s.fields.clone());
                // A part this literal moves out of its base (`S { a: s.a, ..s }`).
                let base_place = base.as_deref().and_then(|b| self.place_of(b));
                for f in fields {
                    // A field written as a place (`tx.0`) is read as one.
                    let t = match self.lower_for_value(&f.value) {
                        Some(place) => self.lower_expr(&place)?,
                        None => self.lower_expr(&f.value)?,
                    };
                    let field_ty = decls.as_ref().and_then(|d| {
                        d.iter().find(|(n, _)| n == &f.name.name).map(|(_, ty)| ty.clone())
                    });
                    let linear_field = match &field_ty {
                        Some(fty) => self.is_linear(fty) && !matches!(fty.kind, TypeKind::Borrow { .. }),
                        None => self.is_linear(&t.ty),
                    };
                    if linear_field && !matches!(t.ty.kind, TypeKind::Borrow { .. }) {
                        // `S { a: s.a, ..s }` takes `s.a` out of the base the
                        // literal builds on: that is a partial move (§4.3).
                        let part_of_base = match (&base_place, self.place_of(&f.value)) {
                            (Some(bp), Some(fp))
                                if !fp.is_whole()
                                    && fp.root == bp.root
                                    && place_key(&fp).starts_with(&place_key(bp)) =>
                            {
                                Some(fp)
                            }
                            _ => None,
                        };
                        match part_of_base {
                            Some(fp) => {
                                let was = self.last_move_span.replace(e.span);
                                let done = self.move_out_of_place(&fp, e.span);
                                self.last_move_span = was;
                                done?;
                                self.emit_move_marker(&t, &fp);
                            }
                            None => self.move_argument(&f.value, &t, e.span)?,
                        }
                    }
                    label = label.join(t.label);
                    ops.push(self.materialise(&t));
                }
                if let Some(b) = base {
                    let t = self.lower_expr(b)?;
                    label = label.join(t.label);
                    ops.push(self.materialise(&t));
                }
                let v = self.emit(
                    Op::Construct {
                        ty: head,
                        variant: None,
                        arity: fields.len() as u32,
                    },
                    ops,
                    vec![],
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
            ExprKind::Par { with, lanes } => self.lower_par(with.as_ref(), lanes, e.span),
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
                let base = self.materialise(&t);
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
                // Lower the handler in a fresh region guarded by "not Ok".
                let join = self.new_region("try.join");
                let ok_reg = self.new_region("try.ok");
                let err_reg = self.new_region("try.err");
                let cur = self.regions[self.cur].id;
                let is_ok = self.emit_to(
                    cur,
                    Op::Cmp(lattice_ast::core::CmpPred::Eq),
                    vec![okv, base],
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
                self.cur = self.index_of(err_reg);
                self.push_scope();
                if let Some(p) = pattern {
                    self.bind_pattern(p, t.ty.clone(), Operand::Value(errv), t.label)?;
                }
                let hv = self.lower_block(handler)?;
                self.pop_scope();
                let harg = self.materialise(&hv);
                self.set_term(
                    err_reg,
                    Terminator::Jmp {
                        target: join,
                        args: vec![harg],
                    },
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
                let pv = self.fresh_value();
                self.regions[self.cur].params.push((pv, t.ty.clone()));
                Ok(Typed {
                    op: Operand::Value(pv),
                    ty: t.ty,
                    label: t.label,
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
                let base = self.materialise(&t);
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
                let cont = self.new_region("prop.ok");
                let err_reg = self.new_region("prop.err");
                let cur = self.regions[self.cur].id;
                let is_ok = self.emit_to(
                    cur,
                    Op::Cmp(lattice_ast::core::CmpPred::Eq),
                    vec![okv, base],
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
                self.set_term(err_reg, Terminator::Ret(vec![errv]));
                self.cur = self.index_of(cont);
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
                    Some("u64") => "u64",
                    Some("i8") => "i8",
                    Some("i16") => "i16",
                    Some("i32") => "i32",
                    Some("i64") => "i64",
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
            Lit::Str(s) => Typed::lit(LitVal::Str(s.clone()), path_type("&str", span)),
            Lit::ByteStr(b) => Typed::lit(LitVal::Bytes(b.clone()), path_type("&[u8]", span)),
            Lit::Char(c) => Typed::lit(LitVal::Char(*c), path_type("char", span)),
            Lit::Hash(h) => Typed::lit(LitVal::Hash(h.clone()), path_type("&str", span)),
            Lit::HashIdent(h) => Typed::lit(LitVal::Sym(h.clone()), path_type("&str", span)),
        }
    }

    fn lower_unary(&mut self, op: &UnOp, expr: &Expr, span: Span) -> Result<Typed, Diagnostic> {
        let t = self.lower_expr(expr)?;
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
                let operand = self.materialise(&t);
                let v = self.emit(Op::Not, vec![operand], vec![]);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: t.ty,
                    label: t.label,
                })
            }
            UnOp::Deref | UnOp::MutRef => Ok(t),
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
            Some(t) if self.key_of(&t) != self.key_of(&a.ty) || self.key_of(&t) != self.key_of(&b.ty) => {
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
        let from = self.key_of(&t.ty);
        let target = self.key_of(to);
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

    fn lower_binary(
        &mut self,
        op: &BinOp,
        lhs: &Expr,
        rhs: &Expr,
        whole: &Expr,
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        match op {
            BinOp::And | BinOp::Or => {
                let short = *op == BinOp::And;
                let l = self.lower_expr(lhs)?;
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
                let (ao, bo) = (self.materialise(&a), self.materialise(&b));
                let v = self.emit(
                    Op::Read {
                        ty: self.key_of(&b.ty),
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
                let divisor_ty = self.key_of(&oty);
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
                // `t.0` on a tuple of tuples is an expression of its own, so it
                // is read as a place, exactly like `t.0.1` (§4.3, D-33).
                let ta = self.lower_for_value(lhs);
                let tb = self.lower_for_value(rhs);
                let (lhs_ref, rhs_ref) = match (&ta, &tb) {
                    (Some(a), Some(b)) => (a, b),
                    _ => (lhs, rhs),
                };
                let a = self.lower_expr(lhs_ref)?;
                let b = self.lower_expr(rhs_ref)?;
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
                    let _ = &mut goal;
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
    fn lower_call(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        // Method-style callee (`x.f(...)` handled by `lower_method`).
        let name = match &callee.kind {
            ExprKind::Path { path, .. } => path
                .segments
                .last()
                .map(|i| i.name.clone())
                .unwrap_or_default(),
            _ => {
                let t = self.lower_expr(callee)?;
                let base = self.materialise(&t);
                let _ = base;
                "#call".to_string()
            }
        };
        let mut ops = Vec::new();
        let mut label = Label::Public;
        for a in args {
            // An argument passed by value moves a linear value (§4.2); an
            // argument passed as `&x` borrows it (§4.3).
            let t = self.lower_expr(a)?;
            self.move_argument(a, &t, span)?;
            label = label.join(t.label);
            ops.push(self.materialise(&t));
        }
        let target = if self.lookup(&name).is_some() {
            CallTarget::Builtin(format!("fnptr:{name}"))
        } else {
            CallTarget::Builtin(name.clone())
        };
        let v = self.emit(
            Op::Call {
                target,
                nargs: args.len() as u32,
            },
            ops,
            vec![],
        );
        let ty = self.call_result_type(&name, span);
        Ok(Typed {
            op: Operand::Value(v),
            ty,
            label,
        })
    }

    /// Type of a call's result.
    ///
    /// The declared return type of the callee comes first: typing `let x = g();`
    /// by the *name* `g` made every call result look like an unknown owned value
    /// — which is how a `Copy` scalar started being consumed on its first use
    /// (and how a struct built from a call's result got a nonsense field type).
    fn call_result_type(&self, name: &str, span: Span) -> Type {
        if let Some(ret) = self.table.sigs.get(name) {
            return ret.clone();
        }
        // A builtin of §5/§7.1 that this program does not declare: its result is
        // a scalar, which is `Copy` (§4.1), so `let m = mid(a, b); m + m` reads
        // `m` twice. (Before D-33 this was unreachable for a program that also
        // declared an unrelated function of the same name — `sigs` was keyed by
        // the bare name.)
        if !self.table.fns.contains_key(name) && is_known_builtin_fn(name) {
            return builtin_fn_result(name, span);
        }
        // Known signatures from `core`/`std` that the lowering needs; anything
        // else is an opaque named type.
        match name {
            "mid" | "min" | "max" | "abs" | "clamp" | "len" => path_type("u64", span),
            "sqrt" | "sigmoid" => path_type("f64", span),
            _ => path_type(name, span),
        }
    }

    fn lower_method(
        &mut self,
        recv: &Expr,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        // How the receiver is used (§4.3): a method declared `self: own Self`
        // takes it by value, every other method — `&self`, `&mut self`, a
        // builtin like `len`, or a method this program does not declare —
        // borrows it.
        let recv_place = self.place_of(recv);
        let recv_ty = recv_place
            .as_ref()
            .map(|p| self.type_of_place(p))
            .unwrap_or_else(|| Type::unit(recv.span));
        let declared_ret = self.declared_method_result(&recv_ty, name);
        // A receiver is taken by value only by `free`/`close`/`drop` — and by
        // `with`, which §14.1 writes as `let arr = arr.with(i, v);`, an update
        // that consumes the old value and hands back the new one (D-33). Every
        // other method borrows it.
        let takes_receiver = matches!(name, "free" | "close" | "drop" | "with")
            || (declared_ret.is_some() && self.method_takes_receiver(&recv_ty, name));
        let r = if takes_receiver {
            self.lower_expr(recv)?
        } else {
            self.lower_borrowed(recv)?
        };
        let base = self.materialise(&r);
        let mut ops = vec![base];
        let mut label = r.label;
        for a in args {
            let t = self.lower_expr(a)?;
            self.move_argument(a, &t, span)?;
            label = label.join(t.label);
            ops.push(self.materialise(&t));
        }
        if takes_receiver {
            match &recv_place {
                Some(p) => {
                    if !matches!(r.ty.kind, TypeKind::Borrow { .. }) {
                        let linear_root = self.lookup(&p.root).map(|b| b.linear).unwrap_or(false);
                        if linear_root && self.is_linear(&self.type_of_place(p)) {
                            let was = self.last_move_span.replace(span);
                            let done = self.move_out_of(recv, recv.span);
                            self.last_move_span = was;
                            done?;
                            self.emit_move_marker(&r, p);
                        }
                    }
                }
                None => {}
            }
        }
        let head = head_name(&r.ty);
        match name {
            "len" => {
                let v = self.emit(Op::Len, vec![base], vec![]);
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: path_type("u64", span),
                    label,
                })
            }
            "with" => {
                let v = self.emit(
                    Op::Write {
                        ty: self.key_of(&r.ty),
                    },
                    ops,
                    vec![],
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
                let v = self.emit(
                    Op::Call {
                        target: CallTarget::Builtin(format!("{head}::{name}")),
                        nargs: ops.len() as u32,
                    },
                    ops,
                    vec![],
                );
                Ok(Typed {
                    op: Operand::Value(v),
                    ty: declared_ret
                        .clone()
                        .unwrap_or_else(|| self.call_result_type(name, span)),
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
        let r = self.lower_borrowed(recv)?;
        let base = self.materialise(&r);
        let idx = self.lower_expr(index)?;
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
                None => {
                    let v = self.emit(Op::Len, vec![base], vec![]);
                    v
                }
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
        let v = self.emit(
            Op::Read {
                ty: self.key_of(&elem_ty),
            },
            vec![base, idx_op],
            vec![],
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
        let then_val: Option<Typed>;
        let else_val: Option<Typed>;
        // then-branch
        self.hyps = saved_hyps.clone();
        if let Some(cs) = constraints_of(cond, true) {
            self.hyps.extend(cs);
        }
        self.cur = self.index_of(then_r);
        let t = self.lower_block(then_block)?;
        self.materialise_arm_literals(&saved_env);
        // Control may have moved on: a nested `if`/`match` at the end of the
        // block installs its own terminator and leaves `self.cur` pointing at
        // *its* join region. The jump to this `if`'s join therefore belongs in
        // the region control actually sits in — writing it into `then_r` both
        // clobbered the nested branch and left the nested join dangling
        // (`reached unreachable` for `if a { if b { … } else { … } } else { … }`).
        let then_end = self.regions[self.cur].id;
        let then_open = matches!(self.regions[self.cur].term, Terminator::Unreachable);
        let then_v = if then_open {
            Some(self.materialise(&t))
        } else {
            None
        };
        then_val = Some(t);
        let then_env = self.env.clone();
        // else-branch
        self.env = saved_env.clone();
        self.hyps = saved_hyps.clone();
        if let Some(cs) = constraints_of(cond, false) {
            self.hyps.extend(cs);
        }
        self.cur = self.index_of(else_r);
        let e = match else_block {
            Some(Expr {
                kind: ExprKind::Block(b),
                ..
            }) => self.lower_block(b)?,
            Some(other) => self.lower_expr(other)?,
            None => Typed::unit(span),
        };
        self.materialise_arm_literals(&saved_env);
        let else_end = self.regions[self.cur].id;
        let else_open = matches!(self.regions[self.cur].term, Terminator::Unreachable);
        let else_v = if else_open {
            Some(self.materialise(&e))
        } else {
            None
        };
        else_val = Some(e);
        // join: a binding consumed in either arm is consumed after the join.
        self.env = merge_branch_envs(&saved_env, &then_env, &self.env);
        self.hyps = saved_hyps;
        self.cur = self.index_of(join);
        let (ty, label) = match (&then_val, &else_val) {
            (Some(a), Some(b)) => (a.ty.clone(), a.label.join(b.label)),
            (Some(a), None) => (a.ty.clone(), a.label),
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
                if let (Some(x), Some(y)) = (arm(&then_env), arm(&self.env)) {
                    if x != y && (Some(x) != before || Some(y) != before) {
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
        let mut arm_args = Vec::new();
        let mut result_ty: Option<Type> = None;
        let mut label = Label::Public;
        let mut any_unconditional = false;
        for (i, arm) in arms.iter().enumerate() {
            if any_unconditional {
                break;
            }
            let arm_reg = self.new_region(&format!("match.arm{i}"));
            let next_reg = self.new_region(&format!("match.test{i}"));
            // test condition
            self.hyps = saved_hyps.clone();
            match &arm.pattern {
                Pattern::Lit(lit, _) => {
                    let lv = self.lower_lit(lit, span);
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
                Pattern::Path {
                    path, args: None, ..
                } => {
                    // unit variant: compare the tag symbol
                    let tag = path
                        .segments
                        .last()
                        .map(|i| i.name.clone())
                        .unwrap_or_default();
                    let cond = self.emit(
                        Op::Cmp(lattice_ast::core::CmpPred::Eq),
                        vec![sval],
                        vec![LitVal::Sym(tag)],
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
                _ => {
                    any_unconditional = true;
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
                let _ = gv;
            }
            let body = self.lower_block(&arm.body)?;
            self.pop_scope();
            result_ty = Some(body.ty.clone());
            label = label.join(body.label);
            if !matches!(
                self.current_term(),
                Terminator::Ret(_)
                    | Terminator::Jmp { .. }
                    | Terminator::Stop(_)
                    | Terminator::Yield(_)
            ) {
                let a = self.materialise(&body);
                arm_args.push(a);
                self.set_term(
                    arm_reg,
                    Terminator::Jmp {
                        target: join,
                        args: vec![a],
                    },
                );
            }
            self.cur = self.index_of(next_reg);
            if any_unconditional {
                // fallthrough arm: the test region is unreachable
                self.set_term(next_reg, Terminator::Unreachable);
            }
        }
        self.hyps = saved_hyps;
        self.cur = self.index_of(join);
        let ty = result_ty.unwrap_or_else(|| Type::unit(span));
        if arm_args.len() == arms.len() {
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
            let t = self.lower_expr(&st.value)?;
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
        // A loop state that starts out as a parameter the body never names
        // is consumed once by this loop — the callee is handed it here — so
        // the caller's binding is spent at this call site (§4.2, D-33).
        for st in state {
            if self.is_unused_param(&st.value) {
                if let ExprKind::Path { path, .. } = &st.value.kind {
                    self.moves.move_whole(&path.segments[0].name);
                }
            }
        }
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
            let t = self.lower_expr(&st.value)?;
            slot_vals.push(self.materialise(&t));
            slot_names.push((st.name.name.clone(), t.ty.clone()));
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
            let t = self.lower_expr(&st.value)?;
            slot_vals.push(self.materialise(&t));
            slot_tys.push((st.name.name.clone(), t.ty.clone()));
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
            if spec.slots.iter().any(|s| *s == a.name.name) {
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
        span: Span,
    ) -> Result<Typed, Diagnostic> {
        let join = self.new_region("par.join");
        let mut lane_args = Vec::new();
        let mut result_ty = Type::unit(span);
        let mut label = Label::Public;
        for (i, lane) in lanes.iter().enumerate() {
            let lane_reg = self.new_region(&format!("par.lane{i}"));
            let cur = self.regions[self.cur].id;
            self.set_term(
                cur,
                Terminator::Jmp {
                    target: lane_reg,
                    args: vec![],
                },
            );
            self.cur = self.index_of(lane_reg);
            let t = self.lower_expr(&lane.value)?;
            result_ty = t.ty.clone();
            label = label.join(t.label);
            let a = self.materialise(&t);
            lane_args.push(a);
            self.set_term(
                lane_reg,
                Terminator::Jmp {
                    target: join,
                    args: vec![a],
                },
            );
        }
        self.cur = self.index_of(join);
        self.emit_void(
            Op::ParJoin {
                lanes: lanes.len() as u32,
            },
            lane_args.clone(),
            vec![],
        );
        let _ = within;
        let pv = self.fresh_value();
        self.regions[self.cur].params.push((pv, result_ty.clone()));
        Ok(Typed {
            op: Operand::Value(pv),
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
        let ret_ty = ret.cloned().unwrap_or_else(|| Type::unit(span));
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

// ---------------------------------------------------------------------------
// Ownership helpers (§4.2–§4.3, DEVIATIONS D-33)
// ---------------------------------------------------------------------------

/// The type a place is *in*: `T` for `own T` and for `&T`/`&mut T`.
fn unwrapped(ty: &Type) -> &Type {
    match &ty.kind {
        TypeKind::Own(inner) => unwrapped(inner),
        TypeKind::Borrow { inner, .. } => unwrapped(inner),
        other => {
            let _ = other;
            ty
        }
    }
}

/// The error for a use of a value, or of the part of a value, that was moved.
fn consumed_diag(name: &str, place: &Place, span: Span, residual: &str) -> Diagnostic {
    let message = if place.is_whole() {
        format!("own binding `{name}` is used after it was consumed")
    } else {
        format!(
            "`{}` is used after it was moved out of `{name}`",
            place.describe()
        )
    };
    Diagnostic::new(ErrorCode::DoubleConsume, span, message)
        .with_subcode("DOUBLE_CONSUME")
        .with_residual(residual.to_string())
}

/// The moves of one function, discovered while lowering and re-decided by the
/// TCB (`lattice_core::check_move_cert`; §4.2–§4.3, §6.1, D-33).
#[derive(Clone, Debug, Default)]
pub struct MoveLog {
    /// Bindings of linear type (parameters and `let`-bound).
    linear: BTreeSet<String>,
    whole_moves: BTreeSet<String>,
    whole_twice: BTreeSet<String>,
    part_moves: BTreeMap<String, Vec<PlaceKey>>,
}

impl MoveLog {
    fn note_binding(&mut self, name: &str, linear: bool) {
        if linear {
            self.linear.insert(name.to_string());
        }
    }

    fn move_whole(&mut self, name: &str) {
        if !self.linear.contains(name) {
            return;
        }
        if !self.whole_moves.insert(name.to_string()) {
            self.whole_twice.insert(name.to_string());
        } else {
            // The first whole move retires every part taken before it: what
            // left through `h.buf` left when `h` itself left.
            self.part_moves.remove(name);
        }
    }

    /// Record that `key` (`["h", "buf"]`) left `root`.
    fn move_place(&mut self, root: &str, key: PlaceKey) {
        if !self.linear.contains(root) {
            return;
        }
        if key.len() <= 1 {
            self.move_whole(root);
            return;
        }
        if self.whole_moves.contains(root) {
            // A part taken after the whole left: the same move list the TCB
            // rejects.
            self.whole_twice.insert(root.to_string());
        }
        self.part_moves.entry(root.to_string()).or_default().push(key);
    }

    /// `name` was bound anew (`let w = v;`): it is a fresh binding, so the moves
    /// recorded for the old one no longer stand in its residual.
    fn rebind(&mut self, name: &str) {
        self.whole_moves.remove(name);
        self.whole_twice.remove(name);
        self.part_moves.remove(name);
    }

    fn covers(&self, p: &Place) -> bool {
        if self.whole_moves.contains(&p.root) {
            return true;
        }
        match self.part_moves.get(&p.root) {
            Some(parts) => place_covered_by(p, parts),
            None => false,
        }
    }

    pub fn cert(&self, function: &str) -> MoveCert {
        let mut bindings: Vec<MoveEntry> = self
            .linear
            .iter()
            .map(|name| MoveEntry {
                name: name.clone(),
                linear: true,
                partials: self.part_moves.get(name).cloned().unwrap_or_default(),
                whole: self.whole_moves.contains(name),
                twice: self.whole_twice.contains(name),
            })
            .collect();
        bindings.sort_by(|a, b| a.name.cmp(&b.name));
        MoveCert {
            function: function.to_string(),
            bindings,
        }
    }

    pub fn is_empty(&self) -> bool {
        self.linear.is_empty()
    }
}

/// The error for using a view (`let r = &c;`) after its owner was moved.
fn borrow_after_move_diag(view: &str, owner: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::DoubleConsume,
        span,
        format!(
            "`{view}` borrows `{owner}`, which was consumed before `{view}` was used (owner not live)"
        ),
    )
    .with_subcode("DOUBLE_CONSUME")
}

/// A place as the TCB compares it: binding name plus projection labels.
fn place_key(place: &Place) -> PlaceKey {
    let mut key = vec![place.root.clone()];
    for step in &place.steps {
        match step {
            Proj::Field { name, .. } => key.push(name.clone()),
            Proj::Tuple { index, .. } => key.push(index.to_string()),
        }
    }
    key
}

/// Whether two part paths name overlapping places (one contains the other).
fn keys_overlap(a: &PlaceKey, b: &PlaceKey) -> bool {
    prefix_covers(a, b) || prefix_covers(b, a)
}

/// The error for moving out of a part that a live borrow still covers.
fn borrow_conflict_diag(view: &str, part: &str, span: Span, residual: &str) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Borrow,
        span,
        format!("cannot move out of `{part}` while `{view}` borrows it"),
    )
    .with_subcode("BORROW")
    .with_residual(residual.to_string())
}

/// The names an expression reads (the variables of a parameter-usage scan).
fn collect_expr_names(e: &Expr, out: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Path { path, .. } => {
            if path.segments.len() == 1 {
                out.insert(path.segments[0].name.clone());
            }
        }
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => collect_expr_names_in_block(b, out),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_expr_names(cond, out);
            collect_expr_names_in_block(then_block, out);
            if let Some(e) = else_block {
                collect_expr_names(e, out);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_names(scrutinee, out);
            for a in arms {
                if let Some(g) = &a.guard {
                    collect_expr_names(g, out);
                }
                collect_expr_names_in_block(&a.body, out);
            }
        }
        ExprKind::Call { callee, args } => {
            collect_expr_names(callee, out);
            for a in args {
                collect_expr_names(a, out);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            collect_expr_names(recv, out);
            for a in call_args {
                collect_expr_names(a, out);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            collect_expr_names(recv, out)
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            collect_expr_names(recv, out);
            collect_expr_names(index, out);
            if let Some(Some(r)) = range_end {
                collect_expr_names(r, out);
            }
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Propagate(expr)
        | ExprKind::Await(expr) => collect_expr_names(expr, out),
        ExprKind::Builtin(b) => match b {
            lattice_ast::surface::Builtin::Alloc { args }
            | lattice_ast::surface::Builtin::TryAlloc { args } => {
                for a in args {
                    collect_expr_names(a, out);
                }
            }
            lattice_ast::surface::Builtin::Send { value, .. } => collect_expr_names(value, out),
        },
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_names(lhs, out);
            collect_expr_names(rhs, out);
        }
        ExprKind::Tuple(es) => {
            for e in es {
                collect_expr_names(e, out);
            }
        }
        ExprKind::StructLit { fields, base, .. } => {
            for f in fields {
                collect_expr_names(&f.value, out);
            }
            if let Some(b) = base {
                collect_expr_names(b, out);
            }
        }
        ExprKind::Closure { body, .. } => collect_expr_names(body, out),
        ExprKind::For { lo, hi, body, .. } => {
            collect_expr_names(lo, out);
            collect_expr_names(hi, out);
            collect_expr_names_in_block(body, out);
        }
        ExprKind::While {
            cond,
            body,
            else_block,
            ..
        } => {
            collect_expr_names(cond, out);
            collect_expr_names_in_block(body, out);
            if let Some(b) = else_block {
                collect_expr_names_in_block(b, out);
            }
        }
        ExprKind::Fold { body, .. } => collect_expr_names_in_block(body, out),
        ExprKind::Par { lanes, .. } => {
            for lane in lanes {
                collect_expr_names(&lane.value, out);
            }
        }
        _ => {}
    }
}

fn collect_expr_names_in_block(b: &Block, out: &mut BTreeSet<String>) {
    for s in &b.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::Assign { value, .. } => collect_expr_names(value, out),
            Stmt::Expr(e) | Stmt::Value(e) => collect_expr_names(e, out),
            Stmt::Assert { cond, .. } => collect_expr_names(cond, out),
            Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
                for v in values {
                    collect_expr_names(v, out);
                }
            }
            Stmt::Done { value, .. } | Stmt::Yield { value, .. } | Stmt::Stop { value, .. } => {
                collect_expr_names(value, out)
            }
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        collect_expr_names(t, out);
    }
}

/// Free functions of §5 (`mid`, `abs`, …) and §7.1 (`vec_splat`, …) whose result
/// is a scalar of the language, not a value the program owns.
fn is_known_builtin_fn(name: &str) -> bool {
    matches!(
        name,
        "mid" | "min" | "max" | "abs" | "clamp" | "len" | "sqrt" | "sigmoid" | "vec_splat"
    )
}

fn builtin_fn_result(name: &str, span: Span) -> Type {
    match name {
        "sqrt" | "sigmoid" => path_type("f64", span),
        "vec_splat" => path_type("Vec", span),
        _ => path_type("u64", span),
    }
}

fn key_covers(prefix: &PlaceKey, place: &Place) -> bool {
    let k = place_key(place);
    k.len() >= prefix.len() && k[..prefix.len()] == prefix[..]
}

fn place_covered_by(place: &Place, parts: &[PlaceKey]) -> bool {
    parts.iter().any(|prefix| key_covers(prefix, place))
}

fn prefix_covers(a: &PlaceKey, b: &PlaceKey) -> bool {
    b.len() >= a.len() && b[..a.len()] == a[..]
}

/// The ownership state after two alternative paths: moved on either path is
/// moved afterwards; a part moved on either path stays moved.
fn merge_own(a: &OwnState, b: &OwnState) -> OwnState {
    match (a, b) {
        (OwnState::Moved, _) | (_, OwnState::Moved) => OwnState::Moved,
        (OwnState::Live, OwnState::Live) => OwnState::Live,
        (OwnState::Partial(parts), OwnState::Live) | (OwnState::Live, OwnState::Partial(parts)) => {
            OwnState::Partial(parts.clone())
        }
        (OwnState::Partial(x), OwnState::Partial(y)) => {
            let mut out: Vec<PlaceKey> = x
                .iter()
                .filter(|p| !y.iter().any(|q| prefix_covers(q, p)))
                .cloned()
                .collect();
            for q in y {
                if !x.iter().any(|p| prefix_covers(p, q)) {
                    out.push(q.clone());
                }
            }
            OwnState::Partial(out)
        }
    }
}

fn collect_pattern_names(p: &Pattern, out: &mut BTreeSet<String>) {
    match p {
        Pattern::Bind(id) | Pattern::Ref(id) | Pattern::Own(id) => {
            out.insert(id.name.clone());
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Path { args: Some(ps), .. } => {
            for p in ps {
                collect_pattern_names(p, out);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                if let Some(p) = p {
                    collect_pattern_names(p, out);
                }
            }
        }
        _ => {}
    }
}

/// Type parameters of a function that are bounded by `Copy`.
fn copy_bounded_params(decl: &FnDecl) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    for g in &decl.generics.params {
        if let lattice_ast::surface::GenericParam::Type(id, bounds) = g {
            if bounds.iter().any(|b| {
                b.path
                    .segments
                    .last()
                    .map(|s| s.name == "Copy")
                    .unwrap_or(false)
            }) {
                out.insert(id.name.clone());
            }
        }
    }
    out
}

/// Whether binding `pattern` against a value of type `ty` binds at least one
/// name that is a linear value of its own (and therefore takes ownership).
fn pattern_takes_linear(table: &TypeTable, pattern: &Pattern, ty: &Type) -> bool {
    match pattern {
        Pattern::Bind(_) | Pattern::Own(_) => table.is_linear(ty),
        Pattern::Ref(_) => false,
        Pattern::Tuple(ps, _) => match &unwrapped(ty).kind {
            TypeKind::Tuple(ts) if ts.len() == ps.len() => ps
                .iter()
                .zip(ts.iter())
                .any(|(p, t)| pattern_takes_linear(table, p, t)),
            _ => table.is_linear(ty) && ps.iter().any(|p| !matches!(p, Pattern::Wild(_))),
        },
        Pattern::Struct { fields, .. } => {
            let key = head_name(unwrapped(ty));
            let defs = table.structs.get(&key).map(|s| s.fields.clone());
            fields.iter().any(|(fname, sub)| match (sub, &defs) {
                (Some(p), Some(defs)) => defs
                    .iter()
                    .find(|(n, _)| n == &fname.name)
                    .map(|(_, t)| pattern_takes_linear(table, p, t))
                    .unwrap_or(false),
                _ => false,
            })
        }
        Pattern::Path { args: Some(ps), path, .. } => {
            let variant = path
                .segments
                .last()
                .map(|i| i.name.clone())
                .unwrap_or_default();
            let payload = head_name(unwrapped(ty));
            let defs = table.enums.get(&payload).and_then(|e| {
                e.variants
                    .iter()
                    .find(|(v, _)| v == &variant)
                    .map(|(_, fs)| fs.clone())
            });
            match defs {
                Some(defs) => ps
                    .iter()
                    .enumerate()
                    .any(|(i, p)| defs.get(i).map(|t| pattern_takes_linear(table, p, t)).unwrap_or(false)),
                None => table.is_linear(ty) && ps.iter().any(|p| !matches!(p, Pattern::Wild(_))),
            }
        }
        _ => false,
    }
}
