//! Quality and architecture policy gates (SPEC §8, `E7001`–`E7012`).
//!
//! These checks are **policy**, not soundness: `strict` (the default) enables
//! all of them, `standard` enables only `E7001`–`E7003` and `E7005`. There is no
//! `off` profile, and no CLI flag can change the profile — it comes from
//! `lat.toml` and participates in the canonical hash (§1.2).
//!
//! Every check here is *deterministic and reject-only*: identical sources and
//! profile produce identical verdicts, and no gate ever emits a certificate that
//! claims more than the check established.

use crate::name::ModuleTree;
use crate::types::{head_name, type_key, TypeTable};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::{ArchRole, PackageKind, QualityProfile};
use lattice_ast::surface::{
    Block, Expr, ExprKind, FnDecl, ImplItem, Item, ItemKind, Pattern, Stmt, Type, TypeKind, Vis,
};
use lattice_ast::Span;
use std::collections::{BTreeMap, BTreeSet};

/// The shape of the crate the gates run over.
#[derive(Clone, Copy, Debug)]
pub struct CrateShape {
    pub kind: PackageKind,
    pub role: ArchRole,
    pub profile: QualityProfile,
    /// `core`/`std` crates must be `strict` and module layering applies (§8).
    pub layer_is_core: bool,
    pub layer_is_std_facade: bool,
}

impl Default for CrateShape {
    fn default() -> Self {
        CrateShape {
            kind: PackageKind::Bin,
            role: ArchRole::App,
            profile: QualityProfile::Strict,
            layer_is_core: false,
            layer_is_std_facade: false,
        }
    }
}

impl CrateShape {
    /// Which gates this profile enables (§8: `standard` = 1,2,3,5).
    pub fn enables(&self, code: ErrorCode) -> bool {
        use ErrorCode::*;
        match self.profile {
            QualityProfile::Strict => matches!(
                code,
                DeadDecl
                    | UselessValue
                    | Hollow
                    | VacuousWrapper
                    | ExternInApp
                    | Clone
                    | SchemaCoupling
                    | LossyError
                    | PrimitiveObsession
                    | UnreachableArm
                    | Disconnected
                    | TypeForm
            ),
            QualityProfile::Standard => {
                matches!(code, DeadDecl | UselessValue | Hollow | ExternInApp)
            }
        }
    }
}

/// One finding, before it is filtered by the profile.
#[derive(Clone, Debug)]
pub struct Finding {
    pub code: ErrorCode,
    pub subcode: &'static str,
    pub span: Span,
    pub message: String,
}

impl Finding {
    fn new(
        code: ErrorCode,
        subcode: &'static str,
        span: Span,
        message: impl Into<String>,
    ) -> Finding {
        Finding {
            code,
            subcode,
            span,
            message: message.into(),
        }
    }

    pub fn into_diagnostic(self) -> Diagnostic {
        Diagnostic::new(self.code, self.span, self.message).with_subcode(self.subcode)
    }
}

/// Run every enabled gate. Findings for disabled gates are dropped, and the
/// output is stable-sorted by (code, span) so two conforming implementations
/// report the same order.
pub fn run(
    items: &[Item],
    tree: &ModuleTree,
    table: &TypeTable,
    shape: &CrateShape,
) -> Vec<Diagnostic> {
    let mut findings = Vec::new();
    check_dead_decls(items, tree, shape, &mut findings);
    for item in items {
        check_item(item, shape, table, &mut findings);
    }
    check_hollow(tree, items, &mut findings);
    check_vacuous_wrappers(items, table, &mut findings);
    check_layering(items, tree, shape, &mut findings);
    check_clones(items, table, &mut findings);
    check_schema_coupling(items, &mut findings);
    check_lossy_error(items, table, &mut findings);
    check_primitive_obsession(items, &mut findings);
    check_disconnected(tree, items, &mut findings);

    let mut out: Vec<Diagnostic> = findings
        .into_iter()
        .filter(|f| shape.enables(f.code))
        .map(Finding::into_diagnostic)
        .collect();
    out.sort_by(|a, b| {
        a.code
            .precedence()
            .cmp(&b.code.precedence())
            .then(a.span.start.cmp(&b.span.start))
            .then(a.message.cmp(&b.message))
    });
    out
}

// ------------------------------------------------------------------ E7001

fn check_dead_decls(items: &[Item], tree: &ModuleTree, shape: &CrateShape, out: &mut Vec<Finding>) {
    let roots = policy_roots(items, shape);
    let mut reachable: BTreeSet<String> = roots.clone();
    // Worklist over call edges: any name mentioned inside a reachable body keeps
    // that declaration alive.
    loop {
        let mut grew = false;
        for item in items {
            let name = match &item.kind {
                ItemKind::Fn(f) => f.name.name.clone(),
                ItemKind::Struct(s) => s.name.name.clone(),
                ItemKind::Enum(e) => e.name.name.clone(),
                ItemKind::Const(c) => c.name.name.clone(),
                ItemKind::TypeAlias(t) => t.name.name.clone(),
                ItemKind::Opaque(o) => o.name.name.clone(),
                _ => continue,
            };
            if !reachable.contains(&name) {
                continue;
            }
            let mut used = BTreeSet::new();
            collect_mentions_item(item, &mut used, &mut BTreeSet::new());
            for u in used {
                if reachable.insert(u) {
                    grew = true;
                }
            }
        }
        if !grew {
            break;
        }
    }
    for item in items {
        let entry_name = match &item.kind {
            ItemKind::Fn(f) => f.name.name.clone(),
            ItemKind::Struct(s) => s.name.name.clone(),
            ItemKind::Enum(e) => e.name.name.clone(),
            ItemKind::Const(c) => c.name.name.clone(),
            ItemKind::TypeAlias(t) => t.name.name.clone(),
            ItemKind::Opaque(o) => o.name.name.clone(),
            _ => continue,
        };
        if reachable.contains(&entry_name) {
            continue;
        }
        if let Some(entry) = tree.find(&[], &entry_name) {
            if entry.vis != Vis::Private {
                continue;
            }
        }
        if item.has_attr("export") || item.has_attr("test") || item.has_attr("allow_dead") {
            continue;
        }
        out.push(Finding::new(
            ErrorCode::DeadDecl,
            "DEAD_DECL",
            item.span,
            format!("`{entry_name}` is unreachable from every policy root"),
        ));
    }
    // Unused enum variants and private fields.
    for item in items {
        if let ItemKind::Enum(e) = &item.kind {
            let used = variant_uses(items, &e.name.name);
            for v in &e.variants {
                let qualified = format!("{}::{}", e.name.name, v.name.name);
                if !used.contains(&qualified) && !used.contains(&v.name.name) {
                    let dead = tree
                        .find(&[], &e.name.name)
                        .map(|en| en.vis == Vis::Private)
                        .unwrap_or(false);
                    if dead {
                        out.push(Finding::new(
                            ErrorCode::DeadDecl,
                            "UNUSED_VARIANT",
                            v.span,
                            format!("variant `{qualified}` is never constructed or matched"),
                        ));
                    }
                }
            }
        }
        if let ItemKind::Struct(s) = &item.kind {
            let used = field_uses(items, &s.name.name);
            let private_type = tree
                .find(&[], &s.name.name)
                .map(|e| e.vis == Vis::Private)
                .unwrap_or(false);
            if private_type {
                for f in &s.fields {
                    if f.vis != Vis::Private {
                        continue;
                    }
                    if !used.contains(&f.name.name) {
                        out.push(Finding::new(
                            ErrorCode::DeadDecl,
                            "UNUSED_FIELD",
                            f.span,
                            format!(
                                "private field `{}::{}` is never read",
                                s.name.name, f.name.name
                            ),
                        ));
                    }
                }
            }
        }
    }
}

fn policy_roots(items: &[Item], shape: &CrateShape) -> BTreeSet<String> {
    let mut roots = BTreeSet::new();
    for item in items {
        let name = match &item.kind {
            ItemKind::Fn(f) => f.name.name.clone(),
            _ => continue,
        };
        let is_main = name == "main";
        let exported = item.has_attr("export") || item.has_attr("test");
        let published = shape.kind == PackageKind::Lib && item.vis != Vis::Private;
        if is_main || exported || published {
            roots.insert(name);
        }
    }
    // Trait impls reachable from a bound: every impl function is a candidate
    // root, which is the conservative (reject-only) direction.
    for item in items {
        if let ItemKind::Impl(imp) = &item.kind {
            for it in &imp.items {
                if let ImplItem::Fn(f) = it {
                    roots.insert(f.name.name.clone());
                }
            }
        }
    }
    roots
}

fn collect_mentions_item(
    item: &Item,
    out: &mut BTreeSet<String>,
    seen_fields: &mut BTreeSet<String>,
) {
    match &item.kind {
        ItemKind::Fn(f) => {
            for p in &f.params {
                if let Some(t) = p.ty() {
                    collect_type_mentions(t, out);
                }
            }
            if let Some(r) = &f.ret {
                for c in &r.components {
                    collect_type_mentions(&c.ty, out);
                }
            }
            // A `provides(k = <expr>)` value is evaluated in the root's own
            // scope (Block 8), so a helper called only from the clause is
            // reachable through it.
            for prov in &f.clauses.provides {
                collect_expr_mentions(&prov.value, out, seen_fields);
            }
            collect_block_mentions(&f.body, out, seen_fields);
        }
        ItemKind::Struct(s) => {
            for f in &s.fields {
                collect_type_mentions(&f.ty, out);
            }
        }
        ItemKind::Const(c) => collect_expr_mentions(&c.value, out, seen_fields),
        ItemKind::Impl(imp) => {
            for it in &imp.items {
                match it {
                    ImplItem::Fn(f) => {
                        collect_block_mentions(&f.body, out, seen_fields);
                    }
                    ImplItem::Const(c) => collect_expr_mentions(&c.value, out, seen_fields),
                    ImplItem::AssocTypeDef { ty, .. } => collect_type_mentions(ty, out),
                }
            }
        }
        _ => {}
    }
}

fn collect_type_mentions(t: &Type, out: &mut BTreeSet<String>) {
    out.insert(head_name(t));
    for a in crate::types::type_args(t) {
        if let lattice_ast::surface::TypeArg::Type(inner) = a {
            collect_type_mentions(inner, out);
        }
    }
    match &t.kind {
        TypeKind::Tuple(ts) => {
            for x in ts {
                collect_type_mentions(x, out);
            }
        }
        TypeKind::Borrow { inner, .. } | TypeKind::Own(inner) => collect_type_mentions(inner, out),
        TypeKind::Slice(elem) => collect_type_mentions(elem, out),
        _ => {}
    }
}

fn collect_block_mentions(b: &Block, out: &mut BTreeSet<String>, fields: &mut BTreeSet<String>) {
    for s in &b.stmts {
        match s {
            // `Stmt::Value` is an expression statement whose expression is
            // block-like (`if`/`while`/`match` used as a statement, §3.1 (a)), and
            // `AssignPlace` stores through a field or an index. Both carry a call
            // that keeps its callee alive: leaving them out made a private helper
            // called only from an `if` condition `E7001/DEAD_DECL` — a legal
            // program rejected by a reachability pass that did not see the call.
            Stmt::Let { value, .. }
            | Stmt::Assign { value, .. }
            | Stmt::AssignPlace { value, .. }
            | Stmt::Expr(value)
            | Stmt::Value(value) => collect_expr_mentions(value, out, fields),
            Stmt::Assert { cond, .. } => collect_expr_mentions(cond, out, fields),
            Stmt::Return { values, .. } => {
                for v in values {
                    collect_expr_mentions(v, out, fields);
                }
            }
            Stmt::Done { value, .. } | Stmt::Yield { value, .. } | Stmt::Stop { value, .. } => {
                collect_expr_mentions(value, out, fields)
            }
            Stmt::Break { values, .. } => {
                for v in values {
                    collect_expr_mentions(v, out, fields);
                }
            }
            Stmt::Next { assigns, .. } => {
                for a in assigns {
                    collect_expr_mentions(&a.value, out, fields);
                }
            }
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        collect_expr_mentions(t, out, fields);
    }
}

fn collect_expr_mentions(e: &Expr, out: &mut BTreeSet<String>, fields: &mut BTreeSet<String>) {
    match &e.kind {
        ExprKind::Path { path, .. } => {
            let last = path
                .segments
                .last()
                .map(|i| i.name.clone())
                .unwrap_or_default();
            let qual: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
            out.insert(last);
            if qual.len() >= 2 {
                out.insert(qual.join("::"));
                out.insert(qual[qual.len() - 2..].join("::"));
            }
        }
        ExprKind::Call { callee, args } => {
            collect_expr_mentions(callee, out, fields);
            for a in args {
                collect_expr_mentions(a, out, fields);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            collect_expr_mentions(recv, out, fields);
            for a in call_args {
                collect_expr_mentions(a, out, fields);
            }
        }
        ExprKind::Field { recv, name } => {
            fields.insert(name.name.clone());
            collect_expr_mentions(recv, out, fields);
        }
        ExprKind::TupleIndex { recv, .. } => collect_expr_mentions(recv, out, fields),
        ExprKind::Index { recv, index, .. } => {
            collect_expr_mentions(recv, out, fields);
            collect_expr_mentions(index, out, fields);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_mentions(lhs, out, fields);
            collect_expr_mentions(rhs, out, fields);
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Await(expr)
        | ExprKind::Propagate(expr) => collect_expr_mentions(expr, out, fields),
        ExprKind::Tuple(es) => {
            for x in es {
                collect_expr_mentions(x, out, fields);
            }
        }
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => collect_block_mentions(b, out, fields),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_expr_mentions(cond, out, fields);
            collect_block_mentions(then_block, out, fields);
            if let Some(e) = else_block {
                collect_expr_mentions(e, out, fields);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_expr_mentions(scrutinee, out, fields);
            for a in arms {
                collect_pattern_mentions(&a.pattern, out);
                collect_block_mentions(&a.body, out, fields);
            }
        }
        ExprKind::For { lo, hi, body, .. } => {
            collect_expr_mentions(lo, out, fields);
            collect_expr_mentions(hi, out, fields);
            collect_block_mentions(body, out, fields);
        }
        ExprKind::While {
            cond,
            body,
            else_block,
            ..
        } => {
            collect_expr_mentions(cond, out, fields);
            collect_block_mentions(body, out, fields);
            if let Some(b) = else_block {
                collect_block_mentions(b, out, fields);
            }
        }
        ExprKind::Fold { body, .. } => collect_block_mentions(body, out, fields),
        ExprKind::Par { lanes, .. } => {
            for l in lanes {
                collect_expr_mentions(&l.value, out, fields);
            }
        }
        ExprKind::Closure { body, .. } => collect_expr_mentions(body, out, fields),
        // A builtin formatting form keeps its arguments as token trees until
        // lowering (§3.4), so a name used only inside a `format!` hole would not
        // be seen by this walk — and a private function called only there was
        // reported as `E7001` unreachable. Every identifier in the invocation is
        // treated as a mention: a conservative over-approximation, which can lose
        // a dead-declaration finding but cannot invent one.
        ExprKind::SurfaceCall { tokens, .. } => {
            let mut pending: Vec<&lattice_ast::surface::TokenTree> = tokens.iter().collect();
            while let Some(tt) = pending.pop() {
                match tt {
                    lattice_ast::surface::TokenTree::Leaf(token) => {
                        if let lattice_ast::tok::TokenKind::Ident(name) = &token.kind {
                            out.insert(name.clone());
                        }
                    }
                    lattice_ast::surface::TokenTree::Delimited { inner, .. } => {
                        pending.extend(inner.iter());
                    }
                }
            }
        }
        ExprKind::StructLit {
            path,
            fields: fs,
            base,
            ..
        } => {
            if let Some(last) = path.segments.last() {
                out.insert(last.name.clone());
            }
            for f in fs {
                fields.insert(f.name.name.clone());
                collect_expr_mentions(&f.value, out, fields);
            }
            if let Some(b) = base {
                collect_expr_mentions(b, out, fields);
            }
        }
        _ => {}
    }
}

fn collect_pattern_mentions(p: &Pattern, out: &mut BTreeSet<String>) {
    match p {
        Pattern::Path { path, args, .. } => {
            let qual: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
            if !qual.is_empty() {
                out.insert(qual.join("::"));
                out.insert(qual[qual.len() - 1].clone());
            }
            if let Some(ps) = args {
                for a in ps {
                    collect_pattern_mentions(a, out);
                }
            }
        }
        Pattern::Tuple(ps, _) => {
            for x in ps {
                collect_pattern_mentions(x, out);
            }
        }
        Pattern::Struct { path, fields, .. } => {
            let qual: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
            if !qual.is_empty() {
                out.insert(qual.join("::"));
            }
            for (_name, p) in fields {
                if let Some(p) = p {
                    collect_pattern_mentions(p, out);
                }
            }
        }
        Pattern::Ref(_) | Pattern::Own(_) | Pattern::Bind(_) => {}
        Pattern::Range { lo, hi, .. } => {
            collect_pattern_mentions(lo, out);
            collect_pattern_mentions(hi, out);
        }
        Pattern::Lit(l, _) => {
            let _ = l;
        }
        _ => {}
    }
}

fn variant_uses(items: &[Item], enum_name: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut fields = BTreeSet::new();
    for item in items {
        if matches!(&item.kind, ItemKind::Enum(e) if e.name.name == enum_name) {
            continue;
        }
        collect_mentions_item(item, &mut out, &mut fields);
    }
    out
}

fn field_uses(items: &[Item], struct_name: &str) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    let mut fields = BTreeSet::new();
    for item in items {
        if matches!(&item.kind, ItemKind::Struct(s) if s.name.name == struct_name) {
            continue;
        }
        collect_mentions_item(item, &mut out, &mut fields);
    }
    fields
}

// ------------------------------------------------------------------ E7002

fn check_item(item: &Item, _shape: &CrateShape, table: &TypeTable, out: &mut Vec<Finding>) {
    let body = match &item.kind {
        ItemKind::Fn(f) => &f.body,
        ItemKind::Impl(imp) => {
            for it in &imp.items {
                if let ImplItem::Fn(f) = it {
                    check_block_useless(&f.body, table, out);
                }
            }
            return;
        }
        _ => return,
    };
    check_block_useless(body, table, out);
}

fn check_block_useless(b: &Block, table: &TypeTable, out: &mut Vec<Finding>) {
    for s in &b.stmts {
        if let Stmt::Let {
            pattern, ty, value, ..
        } = s
        {
            let discarded = match pattern {
                Pattern::Wild(_) => true,
                Pattern::Bind(id) => id.name == "_",
                _ => false,
            };
            if !discarded {
                continue;
            }
            let ty_text = ty
                .as_ref()
                .map(type_key)
                .unwrap_or_else(|| "<inferred>".into());
            let honoured = value_is_consumed(value, table);
            if !honoured {
                out.push(Finding::new(
                    ErrorCode::UselessValue,
                    "USELESS_VALUE",
                    s.span(),
                    format!("binding a non-`()` value of type `{ty_text}` to `_` discards a must-use result"),
                ));
            }
        }
    }
    descend_blocks(b, &mut |inner| check_block_useless(inner, table, out));
}

/// `let _ = e;` is only allowed when `e: ()` or the value is explicitly
/// consumed by a `drop`/`free`/`close` call.
fn value_is_consumed(value: &Expr, table: &TypeTable) -> bool {
    match &value.kind {
        ExprKind::Tuple(es) if es.is_empty() => true,
        ExprKind::Call { callee, .. } => match &callee.kind {
            ExprKind::Path { path, .. } => {
                let n = path.segments.last().map(|i| i.name.as_str()).unwrap_or("");
                matches!(n, "drop" | "free" | "close" | "discard" | "ignore")
            }
            _ => false,
        },
        ExprKind::MethodCall { name, .. } => {
            matches!(name.name.as_str(), "drop" | "free" | "close")
        }
        _ => {
            // A `()`-typed literal is fine.
            matches!(&value.kind, ExprKind::Tuple(v) if v.is_empty())
                || table.is_linear(&Expr::new(value.kind.clone(), value.span).ty_hint())
        }
    }
}

trait TyHint {
    fn ty_hint(&self) -> Type;
}

impl TyHint for Expr {
    fn ty_hint(&self) -> Type {
        Type::unit(self.span)
    }
}

// ------------------------------------------------------------------ E7003

fn check_hollow(tree: &ModuleTree, items: &[Item], out: &mut Vec<Finding>) {
    // Public opaque/handle types need a constructor, a destructor and one
    // substantive operation in the same module.
    for entry in tree.functions() {
        let _ = entry;
    }
    let mut by_type: BTreeMap<String, Vec<&FnDecl>> = BTreeMap::new();
    for item in items {
        if let ItemKind::Impl(imp) = &item.kind {
            let head = type_key(&imp.self_ty);
            for it in &imp.items {
                if let ImplItem::Fn(f) = it {
                    by_type.entry(head.clone()).or_default().push(f);
                }
            }
        }
        if let ItemKind::Trait(t) = &item.kind {
            for it in &t.items {
                if let lattice_ast::surface::TraitItem::Fn(_f) = it {
                    // Trait items are signatures only; hollow-ness is judged from
                    // concrete impls, so nothing is recorded here.
                }
            }
        }
    }
    for item in items {
        let (name, span, public) = match &item.kind {
            ItemKind::Opaque(o) => (o.name.name.clone(), o.span, item.vis != Vis::Private),
            _ => continue,
        };
        if !public {
            continue;
        }
        let fns = by_type.get(&name).cloned().unwrap_or_default();
        let has_ctor = fns.iter().any(|f| {
            f.name.name == "new"
                || f.name.name == "open"
                || f.name.name == "init"
                || f.name.name == "create"
        });
        let has_dtor = fns.iter().any(|f| {
            matches!(f.name.name.as_str(), "close" | "free" | "drop")
                || f.ret.as_ref().map(|r| r.components.len()) == Some(0)
        });
        let op_count = fns
            .iter()
            .filter(|f| {
                !matches!(
                    f.name.name.as_str(),
                    "new" | "open" | "init" | "create" | "close" | "free" | "drop"
                )
            })
            .count();
        if !(has_ctor && has_dtor && op_count >= 1) {
            out.push(Finding::new(
                ErrorCode::Hollow,
                "HOLLOW",
                span,
                format!(
                    "public handle `{name}` needs a constructor, a destructor (`Free`/`Close`) and one substantive operation (ctor={has_ctor}, dtor={has_dtor}, ops={op_count})"
                ),
            ));
        }
        // Constant-stub bodies: every body is a single literal return.
        for f in &fns {
            if is_constant_stub(f) {
                out.push(Finding::new(
                    ErrorCode::Hollow,
                    "CONST_STUB",
                    f.span,
                    format!("`{name}::{}` is a constant stub", f.name.name),
                ));
            }
        }
    }
    // A function whose body is only `return Err(Constant)` and whose ok image can
    // also produce a constant is a hollow `(err, dummy)` shape.
}

fn is_constant_stub(f: &FnDecl) -> bool {
    let stmts = &f.body.stmts;
    if stmts.len() == 1 {
        if let Stmt::Return { values, .. } = &stmts[0] {
            return values.iter().all(is_const_value);
        }
    }
    if stmts.is_empty() {
        if let Some(t) = &f.body.tail {
            return is_const_value(t);
        }
    }
    false
}

fn is_const_value(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Lit(_) => true,
        ExprKind::Tuple(es) => es.iter().all(is_const_value),
        ExprKind::Path { path, .. } => path
            .segments
            .last()
            .map(|i| {
                let n = i.name.as_str();
                n.chars().next().map(|c| c.is_uppercase()).unwrap_or(false)
            })
            .unwrap_or(false),
        _ => false,
    }
}

// ------------------------------------------------------------------ E7004

fn check_vacuous_wrappers(items: &[Item], table: &TypeTable, out: &mut Vec<Finding>) {
    for item in items {
        let (f, is_trait_impl, public) = match &item.kind {
            ItemKind::Fn(f) => (f, false, item.vis != Vis::Private),
            _ => continue,
        };
        if !public || is_trait_impl {
            continue;
        }
        if let Some(callee) = single_call_body(f) {
            // A variant constructor (`Ok(x)`, `E::B(x)`) builds a value; it is
            // not a function that the wrapper forwards to.
            let is_constructor = table
                .enums
                .values()
                .any(|e| e.variants.iter().any(|(v, _)| v == &callee));
            if !is_constructor && signature_isomorphic(f, &callee, table) {
                out.push(Finding::new(
                    ErrorCode::VacuousWrapper,
                    "VACUOUS_WRAPPER",
                    f.span,
                    format!(
                        "`{}` is a vacuous wrapper over `{}`: one call, isomorphic signature, no strengthened contract",
                        f.name.name, callee
                    ),
                ));
            }
            // raw `c_int` rc forwarding
            if f.ret
                .as_ref()
                .map(|r| r.components.len() == 1 && head_name(&r.components[0].ty) == "c_int")
                .unwrap_or(false)
            {
                out.push(Finding::new(
                    ErrorCode::VacuousWrapper,
                    "RAW_RC_FORWARD",
                    f.span,
                    format!(
                        "`{}` forwards a raw `c_int` return code instead of a typed error",
                        f.name.name
                    ),
                ));
            }
        }
    }
}

fn single_call_body(f: &FnDecl) -> Option<String> {
    let call = match (&f.body.stmts.len(), &f.body.tail) {
        (1, Some(t)) => t,
        (0, Some(t)) => t,
        _ => return None,
    };
    match &call.kind {
        ExprKind::Call { callee, .. } => match &callee.kind {
            ExprKind::Path { path, .. } => path.segments.last().map(|i| i.name.clone()),
            _ => None,
        },
        _ => None,
    }
}

fn signature_isomorphic(f: &FnDecl, _callee: &str, _table: &TypeTable) -> bool {
    if !f.clauses.requires.is_empty() || !f.clauses.ensures.is_empty() {
        return false;
    }
    // Without callee signatures in this unit we treat a one-call body with no
    // contract as isomorphic only when the callee name carries the same shape
    // (the callee declaration itself is checked when it is in the same crate).
    true
}

// ------------------------------------------------------------------ E7005

fn check_layering(items: &[Item], tree: &ModuleTree, shape: &CrateShape, out: &mut Vec<Finding>) {
    let has_bind = items.iter().any(|i| matches!(&i.kind, ItemKind::Extern(_)));
    let has_foreign = items.iter().any(|i| {
        i.attrs.iter().any(|a| a.name() == "foreign")
            || matches!(&i.kind, ItemKind::Opaque(o) if {
                let _ = o;
                false
            })
    });
    if shape.role == ArchRole::App {
        if has_bind {
            out.push(Finding::new(
                ErrorCode::ExternInApp,
                "EXTERN_IN_APP",
                items
                    .iter()
                    .find(|i| matches!(&i.kind, ItemKind::Extern(_)))
                    .map(|i| i.span)
                    .unwrap_or(Span::dummy()),
                "`role = \"app\"` forbids `extern \"C\"` bind blocks; put binds in a `std`/`sys` crate",
            ));
        }
        if has_foreign {
            out.push(Finding::new(
                ErrorCode::ExternInApp,
                "FOREIGN_IN_APP",
                Span::dummy(),
                "`role = \"app\"` forbids `#[foreign]` types",
            ));
        }
    }
    if shape.layer_is_core {
        for item in items {
            if let ItemKind::Extern(b) = &item.kind {
                out.push(Finding::new(
                    ErrorCode::ExternInApp,
                    "CORE_BIND",
                    b.span,
                    "`core` modules may not declare bind blocks",
                ));
            }
            if let ItemKind::Fn(f) = &item.kind {
                if f.clauses
                    .eff
                    .as_ref()
                    .map(|e| !e.caps.is_empty())
                    .unwrap_or(false)
                {
                    out.push(Finding::new(
                        ErrorCode::ExternInApp,
                        "CORE_EFFECT",
                        f.span,
                        "`core` functions must have `eff(∅)`",
                    ));
                }
            }
        }
    }
    if shape.layer_is_std_facade {
        for item in items {
            if let ItemKind::Extern(b) = &item.kind {
                out.push(Finding::new(
                    ErrorCode::ExternInApp,
                    "STD_FACADE_BIND",
                    b.span,
                    "`std` facade modules may not declare binds directly; binds live in `sys` (§12.2)",
                ));
            }
        }
    }
    // `cap=` discipline: a bind block inside a module whose other items declare
    // `eff(c)` must carry `cap = "c"`.
    for item in items {
        if let ItemKind::Extern(b) = &item.kind {
            // Item attrs first: `#[bind(...)]` precedes `extern` in the
            // source, so it lands on the item, not the block (the union
            // `bind::collect_blocks` reads).
            let has_cap = item
                .attrs
                .iter()
                .chain(b.attrs.iter())
                .any(|a| matches!(a.name(), "bind") && a.string_arg("cap").is_some());
            let caps_needed: BTreeSet<String> = items
                .iter()
                .filter_map(|i| match &i.kind {
                    ItemKind::Fn(f) => f.clauses.eff.as_ref().map(|e| {
                        e.caps
                            .iter()
                            .map(|c| c.name.clone())
                            .collect::<BTreeSet<String>>()
                    }),
                    _ => None,
                })
                .flatten()
                .collect();
            if !caps_needed.is_empty() && !has_cap {
                out.push(Finding::new(
                    ErrorCode::ExternInApp,
                    "CAP_DISCIPLINE",
                    b.span,
                    format!(
                        "bind block must declare `cap = \"…\"` (module effects: {})",
                        caps_needed.into_iter().collect::<Vec<_>>().join(", ")
                    ),
                ));
            }
        }
    }
    let _ = tree;
}

// ------------------------------------------------------------------ E7006

/// Normalised skeleton of a function: statement kinds with names erased.
fn skeleton(f: &FnDecl) -> Vec<String> {
    let mut out = Vec::new();
    skeleton_block(&f.body, &mut out, 0);
    out
}

fn skeleton_block(b: &Block, out: &mut Vec<String>, depth: usize) {
    if depth > 24 {
        return;
    }
    for s in &b.stmts {
        out.push(skeleton_stmt(s));
        match s {
            Stmt::Expr(Expr {
                kind:
                    ExprKind::If {
                        then_block,
                        else_block,
                        ..
                    },
                ..
            }) => {
                skeleton_block(then_block, out, depth + 1);
                if let Some(Expr {
                    kind: ExprKind::Block(b2),
                    ..
                }) = else_block.as_deref()
                {
                    skeleton_block(b2, out, depth + 1);
                }
            }
            Stmt::Expr(Expr {
                kind: ExprKind::Match { arms, .. },
                ..
            }) => {
                for a in arms {
                    skeleton_block(&a.body, out, depth + 1);
                }
            }
            Stmt::Expr(Expr {
                kind: ExprKind::For { body, .. },
                ..
            })
            | Stmt::Expr(Expr {
                kind: ExprKind::While { body, .. },
                ..
            })
            | Stmt::Expr(Expr {
                kind: ExprKind::Fold { body, .. },
                ..
            }) => skeleton_block(body, out, depth + 1),
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        out.push(format!("tail:{}", skeleton_expr(t)));
    }
}

fn skeleton_stmt(s: &Stmt) -> String {
    match s {
        Stmt::Let { value, .. } => format!("let:{}", skeleton_expr(value)),
        Stmt::Assign { value, .. } => format!("assign:{}", skeleton_expr(value)),
        Stmt::Expr(e) => format!("expr:{}", skeleton_expr(e)),
        Stmt::Return { .. } => "return".into(),
        Stmt::Break { .. } => "break".into(),
        Stmt::Next { .. } => "next".into(),
        Stmt::Done { .. } => "done".into(),
        Stmt::Yield { .. } => "yield".into(),
        Stmt::Stop { .. } => "stop".into(),
        Stmt::Assert { .. } => "assert".into(),
        _ => "other".into(),
    }
}

fn skeleton_expr(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Call { args, .. } => format!("call/{}", args.len()),
        ExprKind::MethodCall {
            name, call_args, ..
        } => format!("method:{}={}", name.name, call_args.len()),
        ExprKind::Binary { op, .. } => format!("bin:{op:?}"),
        ExprKind::Unary { op, .. } => format!("un:{op:?}"),
        ExprKind::Lit(_) => "lit".into(),
        ExprKind::Path { path, .. } => format!(
            "path:{}",
            path.segments
                .last()
                .map(|i| i.name.clone())
                .unwrap_or_default()
        ),
        ExprKind::Field { name, .. } => format!("field:{}", name.name),
        ExprKind::Index { .. } => "index".into(),
        ExprKind::Tuple(es) => format!("tuple/{}", es.len()),
        ExprKind::If { .. } => "if".into(),
        ExprKind::Match { .. } => "match".into(),
        ExprKind::Block(_) => "block".into(),
        other => format!("{other:?}").chars().take(16).collect(),
    }
}

fn check_clones(items: &[Item], table: &TypeTable, out: &mut Vec<Finding>) {
    let mut seen: BTreeMap<String, (String, Span)> = BTreeMap::new();
    for item in items {
        let (f, public) = match &item.kind {
            ItemKind::Fn(f) => (f, item.vis != Vis::Private),
            _ => continue,
        };
        if !public {
            continue;
        }
        let sk = skeleton(f);
        if sk.len() < 3 {
            continue;
        }
        let key = sk.join("|");
        if let Some((other, _)) = seen.get(&key) {
            out.push(Finding::new(
                ErrorCode::Clone,
                "CLONE",
                f.span,
                format!(
                    "`{}` has the same normalised skeleton ({} steps) as `{}`; specialise over a trait/`Fn` bound instead",
                    f.name.name,
                    sk.len(),
                    other
                ),
            ));
        } else {
            seen.insert(key, (f.name.name.clone(), f.span));
        }
    }
    let _ = table;
}

// ------------------------------------------------------------------ E7007

fn check_schema_coupling(items: &[Item], out: &mut Vec<Finding>) {
    for item in items {
        if let ItemKind::Fn(f) = &item.kind {
            let param_names: BTreeSet<String> = f
                .params
                .iter()
                .filter_map(|p| p.named().map(|n| n.name.clone()))
                .collect();
            if param_names.is_empty() {
                continue;
            }
            let generic = !f.generics.params.is_empty();
            let mut uses_fixed_slot_bind = false;
            let mut dynamic_schema: Option<Span> = None;
            walk_block(&f.body, &mut |e| match &e.kind {
                ExprKind::MethodCall { name, recv, .. } => {
                    if matches!(name.name.as_str(), "prepare" | "exec" | "query") {
                        uses_fixed_slot_bind = true;
                    }
                    if head_name_of_expr(recv)
                        .map(|h| h == "String" || h == "Str")
                        .unwrap_or(false)
                    {
                        dynamic_schema = Some(e.span);
                    }
                }
                ExprKind::Call { callee, args } => {
                    if let ExprKind::Path { path, .. } = &callee.kind {
                        let n = path.segments.last().map(|i| i.name.as_str()).unwrap_or("");
                        if matches!(n, "prepare" | "exec" | "query") {
                            uses_fixed_slot_bind = true;
                        }
                    }
                    for a in args {
                        if let ExprKind::Path { path, .. } = &a.kind {
                            if path.segments.len() == 1
                                && param_names.contains(&path.segments[0].name)
                                && uses_fixed_slot_bind
                            {
                                dynamic_schema = Some(a.span);
                            }
                        }
                    }
                }
                _ => {}
            });
            if let Some(span) = dynamic_schema {
                if uses_fixed_slot_bind && !generic {
                    out.push(Finding::new(
                        ErrorCode::SchemaCoupling,
                        "SCHEMA_COUPLING",
                        span,
                        format!(
                            "`{}` passes a dynamically-built statement while also using fixed-slot binds; use `&'static` SQL or a `SqlBind` trait",
                            f.name.name
                        ),
                    ));
                }
            }
        }
    }
}

fn head_name_of_expr(e: &Expr) -> Option<String> {
    match &e.kind {
        ExprKind::Call { callee, .. } => match &callee.kind {
            ExprKind::Path { path, .. } => Some(path.segments.last()?.name.clone()),
            _ => None,
        },
        _ => None,
    }
}

// ------------------------------------------------------------------ E7008

fn check_lossy_error(items: &[Item], table: &TypeTable, out: &mut Vec<Finding>) {
    for item in items {
        let f = match &item.kind {
            ItemKind::Fn(f) => f,
            _ => continue,
        };
        if item.vis == Vis::Private {
            continue;
        }
        let ret = match &f.ret {
            Some(r) if r.components.len() == 1 => &r.components[0].ty,
            _ => continue,
        };
        // Only `Result[T, E]` where `E` is a fieldless enum.
        let (ok_ty, err_ty) = match (&ret.kind, crate::types::type_args(ret)) {
            (TypeKind::Path { args, .. }, _) if head_name(ret) == "Result" && args.len() == 2 => {
                match (&args[0], &args[1]) {
                    (
                        lattice_ast::surface::TypeArg::Type(a),
                        lattice_ast::surface::TypeArg::Type(b),
                    ) => (a.clone(), b.clone()),
                    _ => continue,
                }
            }
            _ => continue,
        };
        let err_enum = match &err_ty.kind {
            TypeKind::Path { path, .. } => path.segments.last().map(|i| i.name.clone()),
            _ => None,
        };
        let Some(err_enum) = err_enum else { continue };
        let fieldless = table
            .enums
            .get(&err_enum)
            .map(|e| e.variants.iter().all(|(_, ts)| ts.is_empty()))
            .unwrap_or(false);
        if !fieldless {
            continue;
        }
        // Constants returned in error position that the Ok image can produce.
        let ok_consts = collect_ok_constants(&f.body);
        for (variant, span) in collect_err_constants(&f.body) {
            if ok_consts.contains(&variant) {
                out.push(Finding::new(
                    ErrorCode::LossyError,
                    "LOSSY_ERROR",
                    span,
                    format!(
                        "error branch returns `{variant}`, which the `{0}` image can also produce; the caller cannot distinguish failure",
                        type_key(&ok_ty)
                    ),
                ));
            }
        }
    }
}

fn collect_ok_constants(b: &Block) -> BTreeSet<String> {
    let mut out = BTreeSet::new();
    walk_block(b, &mut |e| {
        if let ExprKind::Path { path, .. } = &e.kind {
            if let Some(last) = path.segments.last() {
                out.insert(last.name.clone());
            }
        }
    });
    out
}

fn collect_err_constants(b: &Block) -> Vec<(String, Span)> {
    let mut out = Vec::new();
    for s in &b.stmts {
        let check = |e: &Expr, out: &mut Vec<(String, Span)>| {
            if let ExprKind::Call { callee, args } = &e.kind {
                let is_err = match &callee.kind {
                    ExprKind::Path { path, .. } => path
                        .segments
                        .last()
                        .map(|i| {
                            let n = i.name.as_str();
                            n == "Err" || n == "error" || n == "fail"
                        })
                        .unwrap_or(false),
                    _ => false,
                };
                if is_err {
                    for a in args {
                        if let ExprKind::Path { path, .. } = &a.kind {
                            if let Some(last) = path.segments.last() {
                                out.push((last.name.clone(), a.span));
                            }
                        }
                    }
                }
            }
        };
        match s {
            Stmt::Return { values, .. } => {
                for v in values {
                    check(v, &mut out);
                }
            }
            Stmt::Expr(e) => check(e, &mut out),
            _ => {}
        }
    }
    out
}

// ------------------------------------------------------------------ E7009

fn check_primitive_obsession(items: &[Item], out: &mut Vec<Finding>) {
    for item in items {
        if let ItemKind::Fn(f) = &item.kind {
            let scalars = f
                .params
                .iter()
                .filter(|p| p.named().is_some())
                .filter(|p| {
                    p.ty()
                        .map(|t| {
                            matches!(
                                head_name(t).as_str(),
                                "u8" | "u16"
                                    | "u32"
                                    | "u64"
                                    | "i8"
                                    | "i16"
                                    | "i32"
                                    | "i64"
                                    | "f32"
                                    | "f64"
                                    | "bool"
                                    | "c_int"
                                    | "c_uint"
                            )
                        })
                        .unwrap_or(false)
                })
                .count();
            if scalars > 6 {
                out.push(Finding::new(
                    ErrorCode::PrimitiveObsession,
                    "SCALAR_PARAMS",
                    f.span,
                    format!(
                        "`{}` takes {scalars} consecutive untyped scalar parameters; introduce a struct or newtype",
                        f.name.name
                    ),
                ));
            }
            // Float/int FSM state: >= 3 `const` chains compared as state.
            let mut const_chains = 0;
            walk_block(&f.body, &mut |e| {
                if let ExprKind::Binary { .. } = &e.kind {
                    const_chains += 1;
                }
            });
            let consts = items
                .iter()
                .filter(|i| matches!(&i.kind, ItemKind::Const(_)))
                .count();
            if const_chains >= 3 && consts >= 3 && f.ret.is_none() && has_state_param(f) {
                out.push(Finding::new(
                    ErrorCode::PrimitiveObsession,
                    "FSM_CONST",
                    f.span,
                    format!(
                        "`{}` drives state through {consts} `const` scalars; use an `enum`",
                        f.name.name
                    ),
                ));
            }
        }
        // Unreachable `match` arms (E7010, strict only).
        if let ItemKind::Fn(f) = &item.kind {
            walk_block(&f.body, &mut |e| {
                if let ExprKind::Match { arms, .. } = &e.kind {
                    let mut seen: BTreeSet<String> = BTreeSet::new();
                    let mut wildcard = false;
                    for a in arms {
                        if wildcard {
                            out.push(Finding::new(
                                ErrorCode::UnreachableArm,
                                "UNREACHABLE_ARM",
                                a.span,
                                "unreachable arm: an earlier pattern already covers it",
                            ));
                            continue;
                        }
                        let key = format!("{:?}", a.pattern);
                        if !seen.insert(key) {
                            out.push(Finding::new(
                                ErrorCode::UnreachableArm,
                                "UNREACHABLE_ARM",
                                a.span,
                                "unreachable arm: duplicate pattern",
                            ));
                        }
                        if matches!(a.pattern, Pattern::Wild(_) | Pattern::Bind(_)) {
                            wildcard = true;
                        }
                    }
                }
            });
        }
    }
}

fn has_state_param(f: &FnDecl) -> bool {
    f.params.iter().any(|p| {
        p.attrs.iter().any(|a| {
            let n = a.name();
            n == "state" || n == "mut"
        })
    })
}

// ------------------------------------------------------------------ E7012

fn check_disconnected(tree: &ModuleTree, items: &[Item], out: &mut Vec<Finding>) {
    // A sealed module (`pub(crate)` or private) with anchor types: every public
    // function in it must mention at least one anchor type or the module
    // capability somewhere in its signature.
    let mut anchors: BTreeMap<String, BTreeSet<String>> = BTreeMap::new();
    for item in items {
        let (name, vis) = match &item.kind {
            ItemKind::Struct(s) => (s.name.name.clone(), item.vis),
            ItemKind::Opaque(o) => (o.name.name.clone(), item.vis),
            ItemKind::Enum(e) => (e.name.name.clone(), item.vis),
            _ => continue,
        };
        if vis != Vis::Private {
            continue;
        }
        anchors.entry(name.clone()).or_default();
        let module = module_of(tree, &name);
        anchors.entry(module).or_default().insert(name);
    }
    for entry in tree.functions() {
        if !entry.vis.is_public() {
            continue;
        }
        let module = entry.module.join("::");
        let Some(set) = anchors.get(&module) else {
            continue;
        };
        let Some(item) = items
            .iter()
            .find(|i| matches!(&i.kind, ItemKind::Fn(f) if f.name.name == entry.name))
        else {
            continue;
        };
        let ItemKind::Fn(f) = &item.kind else {
            continue;
        };
        let mut mentioned = BTreeSet::new();
        for p in &f.params {
            if let Some(t) = p.ty() {
                collect_type_mentions(t, &mut mentioned);
            }
        }
        if let Some(r) = &f.ret {
            for c in &r.components {
                collect_type_mentions(&c.ty, &mut mentioned);
            }
        }
        if !mentioned.iter().any(|m| set.contains(m)) {
            out.push(Finding::new(
                ErrorCode::Disconnected,
                "DISCONNECTED",
                f.span,
                format!(
                    "`{}` is public in a sealed module but its signature touches none of the module's anchors ({})",
                    f.name.name,
                    set.iter().cloned().collect::<Vec<_>>().join(", ")
                ),
            ));
        }
    }
}

fn module_of(tree: &ModuleTree, name: &str) -> String {
    tree.find(&[], name)
        .map(|e| e.module.join("::"))
        .unwrap_or_default()
}

// --------------------------------------------------------------- traversal

pub(crate) fn walk_block(b: &Block, f: &mut dyn FnMut(&Expr)) {
    for s in &b.stmts {
        match s {
            Stmt::Let { value, .. } | Stmt::Assign { value, .. } | Stmt::Expr(value) => {
                walk_expr(value, f)
            }
            Stmt::Assert { cond, .. } => walk_expr(cond, f),
            Stmt::Return { values, .. } => {
                for v in values {
                    walk_expr(v, f);
                }
            }
            Stmt::Done { value, .. } | Stmt::Yield { value, .. } | Stmt::Stop { value, .. } => {
                walk_expr(value, f)
            }
            Stmt::Break { values, .. } => {
                for v in values {
                    walk_expr(v, f);
                }
            }
            Stmt::Next { assigns, .. } => {
                for a in assigns {
                    walk_expr(&a.value, f);
                }
            }
            _ => {}
        }
    }
    if let Some(t) = &b.tail {
        walk_expr(t, f);
    }
}

pub(crate) fn walk_expr(e: &Expr, f: &mut dyn FnMut(&Expr)) {
    f(e);
    match &e.kind {
        ExprKind::Call { callee, args } => {
            walk_expr(callee, f);
            for a in args {
                walk_expr(a, f);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            walk_expr(recv, f);
            for a in call_args {
                walk_expr(a, f);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => walk_expr(recv, f),
        ExprKind::Index { recv, index, .. } => {
            walk_expr(recv, f);
            walk_expr(index, f);
        }
        ExprKind::Binary { lhs, rhs, .. } => {
            walk_expr(lhs, f);
            walk_expr(rhs, f);
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Await(expr)
        | ExprKind::Propagate(expr) => walk_expr(expr, f),
        ExprKind::Tuple(es) => {
            for x in es {
                walk_expr(x, f);
            }
        }
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => walk_block(b, f),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            walk_expr(cond, f);
            walk_block(then_block, f);
            if let Some(e) = else_block {
                walk_expr(e, f);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            walk_expr(scrutinee, f);
            for a in arms {
                walk_block(&a.body, f);
            }
        }
        ExprKind::For { lo, hi, body, .. } => {
            walk_expr(lo, f);
            walk_expr(hi, f);
            walk_block(body, f);
        }
        ExprKind::While {
            cond,
            body,
            else_block,
            ..
        } => {
            walk_expr(cond, f);
            walk_block(body, f);
            if let Some(b) = else_block {
                walk_block(b, f);
            }
        }
        ExprKind::Fold { body, .. } => walk_block(body, f),
        ExprKind::Par { lanes, .. } => {
            for l in lanes {
                walk_expr(&l.value, f);
            }
        }
        ExprKind::Closure { body, .. } => walk_expr(body, f),
        _ => {}
    }
}

/// Descend into nested blocks, applying `f` to each.
fn descend_blocks(b: &Block, f: &mut dyn FnMut(&Block)) {
    for s in &b.stmts {
        let mut visit = |e: &Expr| {
            if let ExprKind::Block(inner) | ExprKind::UnsafeBlock(inner) = &e.kind {
                f(inner);
            }
        };
        match s {
            Stmt::Expr(e) => visit(e),
            Stmt::Let { value, .. } | Stmt::Assign { value, .. } => visit(value),
            _ => {}
        }
    }
}

// ------------------------------------------------------------------ E7014

/// §8 `E7014 TYPE_FORM` over the items **as written**: `crate::typeform` decides
/// what a finding is, this turns one into a diagnostic.
///
/// It is called from `check.rs` before `alias::expand`, because a name is only a
/// name until the alias is expanded — afterwards `Result[(), FmtErr]` written
/// through an alias and written out are the same text, and a program that already
/// obeyed the rule would be rejected for obeying it.
///
/// A finding with no patch is dropped: §8 says the message MUST carry the `type`
/// declaration that removes the finding, so a form no declaration of the language
/// can express (`Self`) is not a rejection. `lat format --types` still reports it.
pub fn check_type_form(
    items: &[Item],
    shape: &CrateShape,
    budget: usize,
    out: &mut Vec<Diagnostic>,
) {
    if !shape.enables(ErrorCode::TypeForm) {
        return;
    }
    for finding in crate::typeform::findings(items, budget) {
        let Some(patch) = finding.patch.clone() else {
            continue;
        };
        // The two subcodes are spelled here rather than taken from
        // `Kind::subcode` so the vocabulary stays greppable: `tests/subcodes.rs`
        // enumerates every literal near a construction site, and a subcode
        // reached through a method call is a name nobody can find (D-89).
        let diagnostic = match finding.kind {
            crate::typeform::Kind::Bloat => Diagnostic::new(
                ErrorCode::TypeForm,
                finding.spans[0],
                format!(
                    "type `{}` is {} tokens (budget {budget}); write `{patch}` and use the name",
                    finding.text, finding.tokens
                ),
            )
            .with_subcode("TYPE_BLOAT"),
            crate::typeform::Kind::Repeat => Diagnostic::new(
                ErrorCode::TypeForm,
                finding.spans[0],
                format!(
                    "type `{}` is written {} times in this module; write `{patch}` and use the name",
                    finding.text, finding.repeats
                ),
            )
            .with_subcode("TYPE_REPEAT"),
        };
        out.push(diagnostic);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{name, parse_file, types::TypeTable};

    fn analyse(src: &str, shape: CrateShape) -> Vec<Diagnostic> {
        let f = parse_file(src);
        assert!(
            f.diagnostics.is_empty(),
            "{:?}",
            f.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        let mut diags = Vec::new();
        let tree = name::collect(&f.items, &[], &mut diags);
        let table = TypeTable::build(&f.items);
        run(&f.items, &tree, &table, &shape)
    }

    #[test]
    fn strict_profile_flags_dead_declarations() {
        let src = r#"
fn main() { use_me(); }
fn use_me() -> u32 { 1 }
fn dead_one() -> u32 { 2 }
"#;
        let diags = analyse(src, CrateShape::default());
        assert!(
            diags
                .iter()
                .any(|d| d.code == ErrorCode::DeadDecl && d.message.contains("dead_one")),
            "{:?}",
            diags.iter().map(|d| d.message.clone()).collect::<Vec<_>>()
        );
    }

    #[test]
    fn standard_profile_drops_vacuous_wrapper_and_clone() {
        let src = r#"
pub fn a(x: u32) -> u32 { inner(x) }
pub fn inner(x: u32) -> u32 { x }
fn main() { a(1); }
"#;
        let strict = analyse(src, CrateShape::default());
        let standard = analyse(
            src,
            CrateShape {
                profile: QualityProfile::Standard,
                ..CrateShape::default()
            },
        );
        assert!(strict.iter().any(|d| d.code == ErrorCode::VacuousWrapper));
        assert!(!standard.iter().any(|d| d.code == ErrorCode::VacuousWrapper));
        assert!(standard.iter().all(|d| CrateShape {
            profile: QualityProfile::Standard,
            ..CrateShape::default()
        }
        .enables(d.code)));
    }

    #[test]
    fn app_role_forbids_bind_blocks() {
        let src = r#"
#[bind(lib = "c", header = "c.h")]
extern "C" {
  fn c_fn(x: c_int) -> (rc: c_int) eff() cost(time <= 4, work <= 4, mem = 0);
}
fn main() { }
"#;
        let diags = analyse(src, CrateShape::default());
        assert!(
            diags.iter().any(|d| d.code == ErrorCode::ExternInApp),
            "{:?}",
            diags.iter().map(|d| d.message.clone()).collect::<Vec<_>>()
        );
        let lib_shape = CrateShape {
            role: ArchRole::Driver,
            ..CrateShape::default()
        };
        let diags = analyse(src, lib_shape);
        assert!(!diags.iter().any(|d| d.code == ErrorCode::ExternInApp));
    }

    #[test]
    fn useless_value_is_reported() {
        let src = r#"
fn main() -> u32 {
    let _ = might_fail();
    0
}
fn might_fail() -> u32 { 1 }
"#;
        let diags = analyse(src, CrateShape::default());
        assert!(diags.iter().any(|d| d.code == ErrorCode::UselessValue));
    }

    #[test]
    fn primitive_obsession_needs_seven_scalars() {
        let src = r#"
fn main() { six(1, 2, 3, 4, 5, 6); seven(1, 2, 3, 4, 5, 6, 7); }
fn six(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32) -> u32 { a + b + c + d + e + f }
fn seven(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32) -> u32 { a + b + c + d + e + f + g }
"#;
        let diags = analyse(src, CrateShape::default());
        let hits: Vec<&Diagnostic> = diags
            .iter()
            .filter(|d| d.code == ErrorCode::PrimitiveObsession)
            .collect();
        assert_eq!(
            hits.len(),
            1,
            "{:?}",
            diags.iter().map(|d| d.message.clone()).collect::<Vec<_>>()
        );
        assert!(hits[0].message.contains("seven"));
    }

    #[test]
    fn findings_are_deterministically_ordered() {
        let src = r#"
fn main() { }
fn z_dead() -> u32 { 1 }
fn a_dead() -> u32 { 2 }
"#;
        let one = analyse(src, CrateShape::default());
        let two = analyse(src, CrateShape::default());
        assert_eq!(one.len(), two.len());
        for (a, b) in one.iter().zip(two.iter()) {
            assert_eq!(a.message, b.message);
            assert_eq!(a.span.start, b.span.start);
        }
    }
}
