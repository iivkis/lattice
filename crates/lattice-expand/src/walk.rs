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
    for stmt in &block.stmts {
        match stmt {
            Stmt::Let { value, .. } => visit_expr(value, f),
            Stmt::Assign { value, .. } => visit_expr(value, f),
            Stmt::AssignPlace { value, .. } => visit_expr(value, f),
            Stmt::Assert { cond, .. } => visit_expr(cond, f),
            Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
                for v in values {
                    visit_expr(v, f);
                }
            }
            Stmt::Done { value, .. } | Stmt::Yield { value, .. } | Stmt::Stop { value, .. } => {
                visit_expr(value, f)
            }
            Stmt::Expr(e) | Stmt::Value(e) => visit_expr(e, f),
            // A `next` clause is the fold's body: its right-hand sides are the
            // expressions that run once per step, so a call written there is a
            // call. Skipping the clause made `wrapping_mul`, whose only calls to
            // `wrapping_add` are the two `next` values, look like a function that
            // calls nothing — the link closure then spliced it alone and the
            // program failed inside the library with `E1004/UNKNOWN_NAME` (D-110).
            Stmt::Next { assigns, .. } => {
                for assign in assigns {
                    visit_expr(&assign.value, f);
                }
            }
            Stmt::Continue { .. } | Stmt::SendTag { .. } => {}
        }
    }
    if let Some(tail) = &block.tail {
        visit_expr(tail, f);
    }
}

pub(crate) fn visit_expr(e: &Expr, f: &mut impl FnMut(&Expr)) {
    f(e);
    match &e.kind {
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => visit_block(b, f),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            visit_expr(cond, f);
            visit_block(then_block, f);
            if let Some(els) = else_block {
                visit_expr(els, f);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            visit_expr(scrutinee, f);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    visit_expr(g, f);
                }
                visit_block(&arm.body, f);
            }
        }
        // A loop is both a site to record and a body to walk: a loop inside a
        // loop is two loops, and both trip counts matter.
        ExprKind::For { lo, hi, body, .. } => {
            visit_expr(lo, f);
            visit_expr(hi, f);
            visit_block(body, f);
        }
        ExprKind::While {
            cond,
            meas,
            body,
            else_block,
            ..
        } => {
            visit_expr(cond, f);
            if let Some((m, _)) = meas {
                visit_expr(m, f);
            }
            visit_block(body, f);
            if let Some(b) = else_block {
                visit_block(b, f);
            }
        }
        ExprKind::Fold { meas, body, .. } => {
            if let Some((m, _)) = meas {
                visit_expr(m, f);
            }
            visit_block(body, f);
        }
        ExprKind::Par { lanes, .. } => {
            for lane in lanes {
                visit_expr(&lane.value, f);
            }
        }
        ExprKind::Closure { body, .. } => visit_expr(body, f),
        ExprKind::TryElse { expr, handler, .. } => {
            visit_expr(expr, f);
            visit_block(handler, f);
        }
        ExprKind::Propagate(inner) | ExprKind::Await(inner) => visit_expr(inner, f),
        ExprKind::Call { callee, args } => {
            visit_expr(callee, f);
            for a in args {
                visit_expr(a, f);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            visit_expr(recv, f);
            for a in call_args {
                visit_expr(a, f);
            }
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            visit_expr(lhs, f);
            visit_expr(rhs, f);
        }
        ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => visit_expr(expr, f),
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            visit_expr(recv, f);
            visit_expr(index, f);
            if let Some(Some(end)) = range_end {
                visit_expr(end, f);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => visit_expr(recv, f),
        ExprKind::StructLit { fields, base, .. } => {
            for field in fields {
                visit_expr(&field.value, f);
            }
            if let Some(b) = base {
                visit_expr(b, f);
            }
        }
        ExprKind::Tuple(es) | ExprKind::Array { elems: es } => {
            for e in es {
                visit_expr(e, f);
            }
        }
        _ => {}
    }
}
