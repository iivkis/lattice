//! One walk over a Surface function body, shared by the passes that need it.
//!
//! Both the cost rule (`cost.rs`) and the library linker (`stdlib_link.rs`) ask
//! the same question of a body — "what does this call, what does this mention" —
//! and a second hand-written traversal is a second place for a new `ExprKind` to
//! be forgotten. `exprs` is exhaustive over `ExprKind` *by construction*: the
//! `match` has no wildcard arm for the constructs that carry sub-expressions, so
//! adding one to the surface stops this file from compiling rather than silently
//! dropping a subtree.

use lattice_ast::surface::{Block, Expr, ExprKind, Stmt};

/// Pre-order walk over the expressions of a block, including the bodies of
/// block-like forms. A construct the walk does not model is skipped, so a caller
/// sees fewer sites rather than a wrong one.
pub(crate) fn visit_block(block: &Block, f: &mut impl FnMut(&Expr)) {
    walk_block(block, &mut |_| {}, f)
}

/// Pre-order walk over the *blocks* of a body, the same traversal one level up:
/// a pass that asks "which `let` annotations does this body write" needs the
/// blocks, and a second hand-written traversal would be the second place to
/// forget a new construct (see the module note).
pub(crate) fn visit_blocks(block: &Block, f: &mut impl FnMut(&Block)) {
    walk_block(block, f, &mut |_| {})
}

fn walk_block(block: &Block, on_block: &mut impl FnMut(&Block), f: &mut impl FnMut(&Expr)) {
    on_block(block);
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => walk_expr(value, on_block, f),
            Stmt::Assign { value, .. } => walk_expr(value, on_block, f),
            Stmt::AssignPlace { value, .. } => walk_expr(value, on_block, f),
            Stmt::Assert { cond, .. } => walk_expr(cond, on_block, f),
            Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
                for v in values {
                    walk_expr(v, on_block, f);
                }
            }
            Stmt::Done { value, .. } | Stmt::Yield { value, .. } | Stmt::Stop { value, .. } => {
                walk_expr(value, on_block, f)
            }
            Stmt::Expr(e) | Stmt::Value(e) => walk_expr(e, on_block, f),
            // A `next` clause is the fold's body: its right-hand sides are the
            // expressions that run once per step, so a call written there is a
            // call. Skipping the clause made `wrapping_mul`, whose only calls to
            // `wrapping_add` are the two `next` values, look like a function that
            // calls nothing — the link closure then spliced it alone and the
            // program failed inside the library with `E1004/UNKNOWN_NAME` (D-110).
            Stmt::Next { assigns, .. } => {
                for assign in assigns {
                    walk_expr(&assign.value, on_block, f);
                }
            }
            Stmt::Continue { .. } | Stmt::SendTag { .. } => {}
        }
    }
    if let Some(tail) = &block.tail {
        walk_expr(tail, on_block, f);
    }
}

pub(crate) fn visit_expr(e: &Expr, f: &mut impl FnMut(&Expr)) {
    walk_expr(e, &mut |_| {}, f)
}

fn walk_expr(e: &Expr, on_block: &mut impl FnMut(&Block), f: &mut impl FnMut(&Expr)) {
    f(e);
    match &e.kind {
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => walk_block(b, on_block, f),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            walk_expr(cond, on_block, f);
            walk_block(then_block, on_block, f);
            if let Some(els) = else_block {
                walk_expr(els, on_block, f);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr(scrutinee, on_block, f);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    walk_expr(g, on_block, f);
                }
                walk_block(&arm.body, on_block, f);
            }
        }
        // A loop is both a site to record and a body to walk: a loop inside a
        // loop is two loops, and both trip counts matter.
        ExprKind::For { lo, hi, body, .. } => {
            walk_expr(lo, on_block, f);
            walk_expr(hi, on_block, f);
            walk_block(body, on_block, f);
        }
        ExprKind::While {
            cond,
            meas,
            body,
            else_block,
            ..
        } => {
            walk_expr(cond, on_block, f);
            if let Some((m, _)) = meas {
                walk_expr(m, on_block, f);
            }
            walk_block(body, on_block, f);
            if let Some(b) = else_block {
                walk_block(b, on_block, f);
            }
        }
        ExprKind::Step { body, .. } => {
            walk_block(body, on_block, f);
        }
        ExprKind::Fold { meas, body, .. } => {
            if let Some((m, _)) = meas {
                walk_expr(m, on_block, f);
            }
            walk_block(body, on_block, f);
        }
        ExprKind::Par { lanes, .. } => {
            for lane in lanes {
                walk_expr(&lane.value, on_block, f);
            }
        }
        ExprKind::Closure { body, .. } => walk_expr(body, on_block, f),
        ExprKind::TryElse { expr, handler, .. } => {
            walk_expr(expr, on_block, f);
            walk_block(handler, on_block, f);
        }
        ExprKind::Propagate(inner) | ExprKind::Await(inner) => walk_expr(inner, on_block, f),
        ExprKind::Call { callee, args } => {
            walk_expr(callee, on_block, f);
            for a in args {
                walk_expr(a, on_block, f);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            walk_expr(recv, on_block, f);
            for a in call_args {
                walk_expr(a, on_block, f);
            }
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            walk_expr(lhs, on_block, f);
            walk_expr(rhs, on_block, f);
        }
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => walk_expr(expr, on_block, f),
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            walk_expr(recv, on_block, f);
            walk_expr(index, on_block, f);
            if let Some(Some(end)) = range_end {
                walk_expr(end, on_block, f);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            walk_expr(recv, on_block, f)
        }
        ExprKind::StructLit { fields, base, .. } => {
            for field in fields {
                walk_expr(&field.value, on_block, f);
            }
            if let Some(b) = base {
                walk_expr(b, on_block, f);
            }
        }
        ExprKind::Tuple(es) | ExprKind::Array { elems: es } => {
            for e in es {
                walk_expr(e, on_block, f);
            }
        }
        _ => {}
    }
}
