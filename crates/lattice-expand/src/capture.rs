//! Closure capture analysis (SPEC §4.5) and `CaptureCert` construction.
//!
//! Discovery is untrusted; the TCB re-checks the certificate
//! (`lattice_core::check_capture`), including `Send` for spawned closures and
//! the "mutation/move requires `move`" rule.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{Block, Expr, ExprKind, Pattern, Stmt};
use lattice_core::{Capture, CaptureCert, CaptureMode};
use std::collections::{BTreeMap, BTreeSet};

/// Result of analysing one closure body.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CaptureAnalysis {
    /// Free variables in deterministic (sorted) order.
    pub free: Vec<String>,
    /// Free variables the body moves out of (call argument, return, receiver).
    pub moved: BTreeSet<String>,
    /// Free variables the body mutates (through a method call or assignment).
    pub mutated: BTreeSet<String>,
    /// Free variables used only through a shared borrow.
    pub borrowed: BTreeSet<String>,
}

/// Analyse a closure body. `outer` are the bindings visible where the closure
/// is written; result bindings do not include the closure's own params/locals.
pub fn analyse(
    params: &[Pattern],
    body: &Expr,
    outer: &BTreeSet<String>,
    in_contract: bool,
) -> CaptureAnalysis {
    let mut scope: BTreeSet<String> = BTreeSet::new();
    for p in params {
        bind_pattern(p, &mut scope);
    }
    let mut uses = BTreeMap::<String, UseKind>::new();
    collect_expr(body, &mut scope, &mut uses, in_contract);
    let mut a = CaptureAnalysis::default();
    for (name, kind) in uses {
        if !outer.contains(&name) {
            continue;
        }
        a.free.push(name.clone());
        match kind {
            UseKind::Move => {
                a.moved.insert(name.clone());
            }
            UseKind::Mutate => {
                a.mutated.insert(name.clone());
                a.borrowed.insert(name);
            }
            UseKind::Borrow => {
                a.borrowed.insert(name);
            }
            UseKind::Read => {}
        }
    }
    a.free.sort();
    a.free.dedup();
    a
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
enum UseKind {
    Read,
    Borrow,
    Mutate,
    Move,
}

fn note(uses: &mut BTreeMap<String, UseKind>, name: &str, k: UseKind) {
    let e = uses.entry(name.to_string()).or_insert(UseKind::Read);
    if k > *e {
        *e = k;
    }
}

fn collect_block(
    b: &Block,
    scope: &mut BTreeSet<String>,
    uses: &mut BTreeMap<String, UseKind>,
    in_contract: bool,
) {
    let mut inner = scope.clone();
    for stmt in &b.stmts {
        collect_stmt(stmt, &mut inner, uses, in_contract);
    }
    if let Some(tail) = &b.tail {
        collect_expr(tail, &mut inner, uses, in_contract);
    }
}

fn collect_stmt(
    stmt: &Stmt,
    scope: &mut BTreeSet<String>,
    uses: &mut BTreeMap<String, UseKind>,
    in_contract: bool,
) {
    match stmt {
        Stmt::Let { pattern, value, .. } => {
            collect_expr(value, scope, uses, in_contract);
            bind_pattern(pattern, scope);
        }
        Stmt::Assign { name, value, .. } => {
            collect_expr(value, scope, uses, in_contract);
            // Assignment to a mutable local mutates it; if the callee rebinds a
            // captured value this is the `move`-required case.
            let rebinding_tuple = matches!(
                value.kind,
                ExprKind::Call { .. } | ExprKind::MethodCall { .. }
            );
            if !scope.contains(&name.name) {
                note(
                    uses,
                    &name.name,
                    if rebinding_tuple {
                        UseKind::Move
                    } else {
                        UseKind::Mutate
                    },
                );
            }
        }
        Stmt::Assert { cond, .. } => collect_expr(cond, scope, uses, true),
        Stmt::Return { values, .. } => {
            for v in values {
                collect_expr(v, scope, uses, in_contract);
            }
        }
        Stmt::Break { values, .. } => {
            for v in values {
                collect_expr(v, scope, uses, in_contract);
            }
        }
        Stmt::Yield { value, .. } | Stmt::Stop { value, .. } | Stmt::Done { value, .. } => {
            collect_expr(value, scope, uses, in_contract);
        }
        Stmt::Next { assigns, .. } => {
            for a in assigns {
                collect_expr(&a.value, scope, uses, in_contract);
                if !scope.contains(&a.name.name) {
                    note(uses, &a.name.name, UseKind::Move);
                }
            }
        }
        Stmt::Expr(e) => collect_expr(e, scope, uses, in_contract),
        _ => {}
    }
}

fn bind_pattern(p: &Pattern, scope: &mut BTreeSet<String>) {
    match p {
        Pattern::Bind(id) | Pattern::Ref(id) | Pattern::Own(id) => {
            scope.insert(id.name.clone());
        }
        Pattern::Tuple(ps, _) => {
            for p in ps {
                bind_pattern(p, scope);
            }
        }
        Pattern::Path { args: Some(ps), .. } => {
            for p in ps {
                bind_pattern(p, scope);
            }
        }
        Pattern::Struct { fields, .. } => {
            for (_, p) in fields {
                if let Some(p) = p {
                    bind_pattern(p, scope);
                }
            }
        }
        _ => {}
    }
}

fn path_root(e: &Expr) -> Option<String> {
    if let ExprKind::Path { path, args } = &e.kind {
        if !args.is_empty() {
            return None;
        }
        if path.segments.len() == 1 {
            return Some(path.segments[0].name.clone());
        }
    }
    None
}

/// Root of a borrow expression. Field, index and dereference operations borrow
/// their receiver's root; keeping that root is important for `&mut x.field`
/// and `&mut *x`, which must not be mistaken for an unrelated temporary.
fn borrow_root(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Unary {
            op: lattice_ast::surface::UnOp::Deref | lattice_ast::surface::UnOp::MutRef,
            expr,
        } => borrow_root(expr),
        ExprKind::Field { recv, .. }
        | ExprKind::TupleIndex { recv, .. }
        | ExprKind::Index { recv, .. } => borrow_root(recv),
        _ => path_root(e),
    }
}

fn collect_expr(
    e: &Expr,
    scope: &mut BTreeSet<String>,
    uses: &mut BTreeMap<String, UseKind>,
    in_contract: bool,
) {
    match &e.kind {
        ExprKind::Array { elems } => {
            for elem in elems {
                collect_expr(elem, scope, uses, in_contract);
            }
        }
        ExprKind::Lit(_) => {}
        ExprKind::Path { path, .. } => {
            if let Some(first) = path.segments.first() {
                // A name bound in the current scope is a local, never a capture.
                if path.segments.len() == 1 && !scope.contains(&first.name) {
                    note(uses, &first.name, UseKind::Read);
                }
            }
        }
        ExprKind::Block(b) => collect_block(b, scope, uses, in_contract),
        ExprKind::UnsafeBlock(b) => collect_block(b, scope, uses, in_contract),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_expr(cond, scope, uses, in_contract);
            collect_block(then_block, scope, uses, in_contract);
            if let Some(e) = else_block {
                collect_expr(e, scope, uses, in_contract);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr(scrutinee, scope, uses, in_contract);
            for arm in arms {
                let mut inner = scope.clone();
                bind_pattern(&arm.pattern, &mut inner);
                if let Some(g) = &arm.guard {
                    collect_expr(g, &mut inner, uses, in_contract);
                }
                collect_block(&arm.body, &mut inner, uses, in_contract);
            }
        }
        ExprKind::Step { src, dst, body } => {
            // One synchronous field step: both buffers are used, `i` is
            // bound by the form itself (docs/SIMULATION.md §4.3).
            note(uses, &src.name, UseKind::Read);
            note(uses, &dst.name, UseKind::Read);
            let mut inner = scope.clone();
            inner.insert("i".to_string());
            collect_block(body, &mut inner, uses, in_contract);
        }
        ExprKind::For { .. } | ExprKind::While { .. } | ExprKind::Fold { .. } => {
            // loops: conservatively walk the body with the loop variables bound
            collect_loop(e, scope, uses, in_contract);
        }
        ExprKind::Par { lanes, .. } => {
            for lane in lanes {
                collect_expr(&lane.value, scope, uses, in_contract);
            }
        }
        ExprKind::Closure {
            is_move,
            params,
            body,
            ..
        } => {
            let mut inner = scope.clone();
            for p in params {
                bind_pattern(&p.pattern, &mut inner);
            }
            let _ = is_move;
            // Nested closure: its free variables are free here too, and a
            // `move` inner closure moves them out of the outer body.
            let mut nested = BTreeMap::new();
            collect_expr(body, &mut inner, &mut nested, in_contract);
            for (name, kind) in nested {
                let k = if *is_move { UseKind::Move } else { kind };
                note(uses, &name, k);
            }
        }
        ExprKind::StructLit { fields, base, .. } => {
            for f in fields {
                collect_expr(&f.value, scope, uses, in_contract);
            }
            if let Some(b) = base {
                collect_expr(b, scope, uses, in_contract);
            }
        }
        ExprKind::Tuple(es) => {
            for e in es {
                collect_expr(e, scope, uses, in_contract);
            }
        }
        ExprKind::Unary { op, expr } => {
            collect_expr(expr, scope, uses, in_contract);
            if let Some(name) = borrow_root(expr) {
                match op {
                    lattice_ast::surface::UnOp::MutRef => {
                        note(uses, &name, UseKind::Mutate);
                    }
                    lattice_ast::surface::UnOp::Deref => {
                        note(uses, &name, UseKind::Borrow);
                    }
                    _ => {}
                }
            }
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr(lhs, scope, uses, in_contract);
            collect_expr(rhs, scope, uses, in_contract);
        }
        ExprKind::Cast { expr, .. } => collect_expr(expr, scope, uses, in_contract),
        ExprKind::TryElse {
            expr,
            handler,
            pattern,
        } => {
            collect_expr(expr, scope, uses, in_contract);
            let mut inner = scope.clone();
            if let Some(p) = pattern {
                bind_pattern(p, &mut inner);
            }
            collect_block(handler, &mut inner, uses, in_contract);
        }
        ExprKind::Propagate(e) => collect_expr(e, scope, uses, in_contract),
        ExprKind::Await(e) => collect_expr(e, scope, uses, in_contract),
        ExprKind::Call { callee, args } => {
            collect_expr(callee, scope, uses, in_contract);
            for a in args {
                collect_expr(a, scope, uses, in_contract);
                // Passing a bare name to a call moves it unless it is Copy;
                // the certificate is re-checked, so we record the strong case
                // and let the type table downgrade `Copy` captures later.
                if let Some(name) = path_root(a) {
                    note(uses, &name, UseKind::Move);
                }
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            collect_expr(recv, scope, uses, in_contract);
            if let Some(name) = path_root(recv) {
                note(uses, &name, UseKind::Mutate);
            }
            for a in call_args {
                collect_expr(a, scope, uses, in_contract);
            }
        }
        ExprKind::Field { recv, .. } => {
            // A field read is not automatically a shared borrow of an owned
            // aggregate: the field may be moved. The footprint pass uses the
            // binding type to distinguish that case from a Copy/shared read.
            collect_expr(recv, scope, uses, in_contract);
        }
        ExprKind::TupleIndex { recv, .. } => {
            collect_expr(recv, scope, uses, in_contract);
        }
        ExprKind::Index { recv, index, .. } => {
            collect_expr(recv, scope, uses, in_contract);
            collect_expr(index, scope, uses, in_contract);
        }
        ExprKind::MacroCall { .. } => {}
        ExprKind::Builtin(b) => {
            collect_builtin(b, scope, uses, in_contract);
        }
        ExprKind::Quantified { params, body, .. } => {
            let mut inner = scope.clone();
            for p in params {
                if let Some(name) = p.named() {
                    inner.insert(name.name.clone());
                }
            }
            collect_expr(body, &mut inner, uses, in_contract);
        }
        ExprKind::Implies { lhs, rhs, .. } => {
            collect_expr(lhs, scope, uses, in_contract);
            collect_expr(rhs, scope, uses, in_contract);
        }
    }
}

fn collect_builtin(
    b: &lattice_ast::surface::Builtin,
    scope: &mut BTreeSet<String>,
    uses: &mut BTreeMap<String, UseKind>,
    in_contract: bool,
) {
    use lattice_ast::surface::Builtin;
    match b {
        Builtin::Alloc { args } | Builtin::TryAlloc { args } => {
            for a in args {
                collect_expr(a, scope, uses, in_contract);
            }
        }
        Builtin::Send { value, within, .. } => {
            collect_expr(value, scope, uses, in_contract);
            if let Some(w) = within {
                collect_expr(w, scope, uses, in_contract);
            }
            if let Some(name) = path_root(value) {
                note(uses, &name, UseKind::Move);
            }
        }
    }
}

fn collect_loop(
    e: &Expr,
    scope: &mut BTreeSet<String>,
    uses: &mut BTreeMap<String, UseKind>,
    in_contract: bool,
) {
    let mut inner = scope.clone();
    match &e.kind {
        ExprKind::For {
            var,
            lo,
            hi,
            state,
            inv,
            body,
            ..
        } => {
            collect_expr(lo, scope, uses, in_contract);
            collect_expr(hi, scope, uses, in_contract);
            for s in state {
                collect_expr(&s.value, scope, uses, in_contract);
                inner.insert(s.name.name.clone());
            }
            inner.insert(var.name.clone());
            if let Some(i) = inv {
                collect_expr(i, &mut inner, uses, in_contract);
            }
            collect_block(body, &mut inner, uses, in_contract);
        }
        ExprKind::While {
            cond,
            state,
            meas,
            inv,
            body,
            else_block,
            ..
        } => {
            for s in state {
                collect_expr(&s.value, scope, uses, in_contract);
                inner.insert(s.name.name.clone());
            }
            if let Some((m, _)) = meas {
                collect_expr(m, &mut inner, uses, in_contract);
            }
            if let Some(i) = inv {
                collect_expr(i, &mut inner, uses, in_contract);
            }
            collect_expr(cond, &mut inner, uses, in_contract);
            collect_block(body, &mut inner, uses, in_contract);
            if let Some(eb) = else_block {
                collect_block(eb, &mut inner, uses, in_contract);
            }
        }
        ExprKind::Fold {
            state,
            meas,
            inv,
            body,
            ..
        } => {
            for s in state {
                collect_expr(&s.value, scope, uses, in_contract);
                inner.insert(s.name.name.clone());
            }
            if let Some((m, _)) = meas {
                collect_expr(m, &mut inner, uses, in_contract);
            }
            if let Some(i) = inv {
                collect_expr(i, &mut inner, uses, in_contract);
            }
            collect_block(body, &mut inner, uses, in_contract);
        }
        _ => {}
    }
}

/// Build the certificate for one closure. `copy_names` are the free variables
/// whose types are `Copy` (they are captured by copy, not by move).
pub fn build_cert(
    analysis: &CaptureAnalysis,
    is_move: bool,
    copy_names: &BTreeSet<String>,
    send_names: &BTreeMap<String, bool>,
    sync_names: &BTreeMap<String, bool>,
    spawn: bool,
) -> Result<CaptureCert, Diagnostic> {
    let mut captures = Vec::new();
    for name in &analysis.free {
        let is_copy = copy_names.contains(name);
        let mode = if is_move {
            CaptureMode::Move
        } else if analysis.moved.contains(name) {
            CaptureMode::IllegalMoveWithoutMove
        } else if analysis.mutated.contains(name) {
            CaptureMode::IllegalMutWithoutMove
        } else if is_copy {
            CaptureMode::Copy
        } else {
            CaptureMode::Borrow
        };
        let send = *send_names.get(name).unwrap_or(&false);
        let sync = *sync_names.get(name).unwrap_or(&false);
        if spawn && !send {
            return Err(Diagnostic::new(
                ErrorCode::NotSend,
                lattice_ast::Span::dummy(),
                format!("spawned closure captures non-Send value `{name}`"),
            )
            .with_subcode("NOT_SEND"));
        }
        captures.push(Capture {
            name: name.clone(),
            mode,
            send,
            sync,
        });
    }
    Ok(CaptureCert { captures })
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_file;

    /// Parse a function and return the first closure it contains: its parameters
    /// and its body expression.
    fn closure_of(src: &str) -> (Vec<Pattern>, Expr) {
        let file = parse_file(src);
        assert!(
            file.diagnostics.is_empty(),
            "{:?}",
            file.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        let decl = match &file.items[0].kind {
            lattice_ast::surface::ItemKind::Fn(f) => f,
            _ => panic!("not a function"),
        };
        fn find(e: &Expr) -> Option<(Vec<Pattern>, Expr)> {
            if let ExprKind::Closure { params, body, .. } = &e.kind {
                let ps = params.iter().map(|p| p.pattern.clone()).collect();
                return Some((ps, (**body).clone()));
            }
            match &e.kind {
                ExprKind::Block(b) => b
                    .stmts
                    .iter()
                    .find_map(|s| match s {
                        Stmt::Expr(e) => find(e),
                        Stmt::Let { value, .. } => find(value),
                        _ => None,
                    })
                    .or_else(|| b.tail.as_deref().and_then(find)),
                ExprKind::UnsafeBlock(b) => b.tail.as_deref().and_then(find),
                _ => None,
            }
        }
        find(&Expr::new(
            ExprKind::Block(decl.body.clone()),
            decl.body.span,
        ))
        .expect("a closure")
    }

    fn outer(names: &[&str]) -> BTreeSet<String> {
        names.iter().map(|s| s.to_string()).collect()
    }

    #[test]
    fn free_variables_are_found() {
        let (params, body) = closure_of("fn f() { |a: u64| a + b + c }");
        let a = analyse(&params, &body, &outer(&["b", "c", "d"]), false);
        assert_eq!(a.free, vec!["b".to_string(), "c".to_string()]);
    }

    #[test]
    fn local_bindings_are_not_captured() {
        let (params, body) = closure_of("fn f() { |x: u64| { let y = x + 1; y } }");
        let a = analyse(&params, &body, &outer(&["x", "y"]), false);
        assert!(a.free.is_empty(), "got {:?}", a.free);
    }

    #[test]
    fn move_detected_through_call_argument() {
        let (params, body) = closure_of("fn f() { |x: u64| consume(y) }");
        let a = analyse(&params, &body, &outer(&["y"]), false);
        assert!(a.moved.contains("y"), "got {:?}", a.moved);
    }

    #[test]
    fn certificates_flag_illegal_capture_modes() {
        let (params, body) = closure_of("fn f() { |x: u64| { z = z + 1; } }");
        let analysis = analyse(&params, &body, &outer(&["z"]), false);
        assert!(analysis.mutated.contains("z"), "got {:?}", analysis.mutated);
        let cert = build_cert(
            &analysis,
            false,
            &BTreeSet::new(),
            &BTreeMap::new(),
            &BTreeMap::new(),
            false,
        )
        .expect("cert");
        // The TCB must reject a mutation capture that is not `move`.
        let err = lattice_core::check_capture(&cert, false, &["z".to_string()], &[], &[], false);
        assert!(err.is_err(), "mutation without `move` must be rejected");
    }

    #[test]
    fn spawn_requires_send_captures() {
        let (params, body) = closure_of("fn f() { |x: u64| sink(v) }");
        let analysis = analyse(&params, &body, &outer(&["v"]), false);
        assert_eq!(analysis.free, vec!["v".to_string()]);
        let mut send = BTreeMap::new();
        send.insert("v".to_string(), false);
        let err = build_cert(
            &analysis,
            true,
            &BTreeSet::new(),
            &send,
            &BTreeMap::new(),
            true,
        )
        .expect_err("non-Send capture in a spawn");
        assert_eq!(err.subcode, Some("NOT_SEND"));
        send.insert("v".to_string(), true);
        assert!(build_cert(
            &analysis,
            true,
            &BTreeSet::new(),
            &send,
            &BTreeMap::new(),
            true
        )
        .is_ok());
    }
}
