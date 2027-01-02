//! Static monomorphisation of generic Core functions.
//!
//! Surface lowering resolves a call's instantiated signature and records the
//! generic arguments in `CoreSignature::generic_args`.  This pass runs after
//! obligations have been solved: it clones a generic Core function for each
//! closed instantiation, substitutes both type and const arguments throughout
//! the cloned graph, and rewrites direct calls to the resulting symbol.  Generic
//! templates themselves are not executable LIR functions; leaving one in the
//! backend would violate L6 (an unclosed const generic must never acquire a
//! fabricated layout).

use crate::types::{
    head_name, infer_types, substitute, substitute_const_expr, type_key, FnSignature, TypeTable,
};
use lattice_ast::core::{
    CallTarget, CmpPred, CoreFn, CoreInstr, CoreParam, CoreRegion, CoreSignature, FnKind, LitVal,
    Op, RegionId, Terminator, ValueId,
};
use lattice_ast::surface::{Expr, ExprKind, Mode, Type, TypeArg, TypeKind};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone)]
struct Template {
    function: CoreFn,
    signature: FnSignature,
    generics: Vec<String>,
    needed: BTreeSet<String>,
}

/// The executable program and a separate, validation-only enum layout core.
/// The latter is never emitted to a backend: erasing it lets the CLI reject an
/// unresolved enum payload with `E5006` instead of silently dropping it.
pub struct MonomorphisedProgram {
    pub functions: Vec<CoreFn>,
    pub enum_layout_validation: Vec<CoreFn>,
}

/// Close generic functions for execution and collect unresolved enum payload
/// operations for a separate fail-closed layout check.
pub fn monomorphise_for_execution(functions: &[CoreFn], types: &TypeTable) -> MonomorphisedProgram {
    let mut templates = BTreeMap::new();
    for function in functions {
        let Some(signature) = signature_for(types, &function.name) else {
            continue;
        };
        let generics: Vec<String> = signature.generics.iter().map(|g| g.name()).collect();
        if lattice_ast::debug::dump("DERIVE_VALUES") {
            eprintln!(
                "mono candidate {} generics={generics:?} params={:?}",
                function.name, signature.params
            );
        }
        if generics.is_empty() {
            continue;
        }
        let needed = needed_generics(function, &generics);
        templates.insert(
            function.name.clone(),
            Template {
                function: function.clone(),
                signature,
                generics,
                needed,
            },
        );
    }
    if templates.is_empty() {
        return MonomorphisedProgram {
            functions: functions.to_vec(),
            enum_layout_validation: Vec::new(),
        };
    }

    let generic_names: BTreeSet<String> = templates
        .values()
        .flat_map(|template| template.generics.iter().cloned())
        .collect();
    let closures: BTreeMap<String, CoreFn> = functions
        .iter()
        .filter(|function| function.name.contains("$closure"))
        .map(|function| (function.name.clone(), function.clone()))
        .collect();
    let generic_names_vec: Vec<String> = generic_names.iter().cloned().collect();
    let mut mono = Monomorphiser {
        templates,
        generic_names,
        derive_declarations: types.derive_declarations.clone(),
        method_symbols: types
            .impl_methods
            .iter()
            .map(|(bare, sig)| (bare.clone(), sig.symbol.clone()))
            .collect(),
        instance_names: BTreeMap::new(),
        instance_functions: BTreeMap::new(),
        instance_order: Vec::new(),
        instantiated_templates: BTreeSet::new(),
        closures,
    };
    let mut out = Vec::new();
    for function in functions {
        if mono.templates.contains_key(&function.name) {
            continue;
        }
        // A closure body that still mentions a generic is a template in all
        // but name: its closed instances are appended below, and the open
        // original has no layout to erase (D-93).
        if mono.closures.contains_key(&function.name)
            && !needed_generics(function, &generic_names_vec).is_empty()
        {
            continue;
        }
        let mut function = function.clone();
        mono.rewrite_calls(&mut function);
        specialize_derived_schemas(&mut function, &types.derive_declarations);
        function.hash = lattice_ast::hash::canonical_fn(&function);
        out.push(function);
    }
    out.extend(
        mono.instance_order
            .iter()
            .filter_map(|name| mono.instance_functions.get(name).cloned()),
    );

    // An uninstantiated enum constructor/projection has no closed payload
    // layout. Return it separately so execution can reject that condition,
    // while the executable program still contains concrete instances only.
    // Other uninstantiated templates (notably const-generic array lengths) keep
    // the established omission behavior.
    let enum_layout_validation = functions
        .iter()
        .filter(|function| {
            mono.templates.contains_key(&function.name)
                && !mono.instantiated_templates.contains(&function.name)
                && function.regions.iter().any(|region| {
                    region.instrs.iter().any(|ins| {
                        matches!(
                            &ins.op,
                            Op::Construct {
                                variant: Some(_),
                                ..
                            } | Op::Project { .. }
                        )
                    })
                })
        })
        .cloned()
        .collect();
    MonomorphisedProgram {
        functions: out,
        enum_layout_validation,
    }
}

fn signature_for(types: &TypeTable, name: &str) -> Option<FnSignature> {
    types.functions.get(name).cloned().or_else(|| {
        types
            .functions
            .values()
            .find(|signature| signature.symbol == name)
            .cloned()
    })
}

fn needed_generics(function: &CoreFn, generics: &[String]) -> BTreeSet<String> {
    let names: BTreeSet<String> = generics.iter().cloned().collect();
    let mut needed = BTreeSet::new();
    for param in &function.params {
        collect_type_needed(&param.ty, &names, &mut needed);
    }
    for ty in &function.rets {
        collect_type_needed(ty, &names, &mut needed);
    }
    for region in &function.regions {
        for (_, ty) in &region.params {
            collect_type_needed(ty, &names, &mut needed);
        }
        for ins in &region.instrs {
            if let Some(ty) = &ins.result_ty {
                collect_type_needed(ty, &names, &mut needed);
            }
            if let Some(signature) = &ins.signature {
                for ty in signature.params.iter().chain(&signature.rets) {
                    collect_type_needed(ty, &names, &mut needed);
                }
            }
            inspect_op_types(&ins.op, &names, &mut needed);
        }
    }
    needed
}

fn collect_type_needed(ty: &Type, names: &BTreeSet<String>, needed: &mut BTreeSet<String>) {
    for name in names {
        if type_mentions_name(ty, name) {
            needed.insert(name.clone());
        }
    }
}

fn inspect_op_types(op: &Op, names: &BTreeSet<String>, needed: &mut BTreeSet<String>) {
    let mut keys = Vec::new();
    match op {
        Op::Cast { from, to, .. } => {
            keys.push(from.clone());
            keys.push(to.clone());
        }
        Op::Alloc { ty, .. }
        | Op::TryAlloc { ty, .. }
        | Op::AllocFill { ty, .. }
        | Op::Read { ty }
        | Op::Write { ty }
        | Op::PtrLoad { ty }
        | Op::PtrStore { ty }
        | Op::VolatileLoad { ty }
        | Op::VolatileStore { ty }
        | Op::Atomic { ty, .. }
        | Op::Construct { ty, .. }
        | Op::Copy { ty }
        | Op::Field { ty, .. } => keys.push(ty.clone()),
        _ => {}
    }
    for key in keys {
        for name in names {
            if identifier_in_text(&key, name) {
                needed.insert(name.clone());
            }
        }
    }
}

fn type_mentions(ty: &Type, names: &BTreeSet<String>) -> bool {
    names.iter().any(|name| type_mentions_name(ty, name))
}

fn type_mentions_name(ty: &Type, name: &str) -> bool {
    match &ty.kind {
        TypeKind::Path { path, args } => {
            path.segments.iter().any(|segment| segment.name == name)
                || args.iter().any(|arg| match arg {
                    TypeArg::Type(inner) => type_mentions_name(inner, name),
                    TypeArg::Const(expr) => expr_mentions(expr, name),
                    TypeArg::Range(lo, hi) => {
                        expr_mentions(lo, name)
                            || hi.as_ref().is_some_and(|e| expr_mentions(e, name))
                    }
                    _ => false,
                })
        }
        TypeKind::Own(inner) | TypeKind::Slice(inner) => type_mentions_name(inner, name),
        TypeKind::Borrow { inner, .. } => type_mentions_name(inner, name),
        TypeKind::Tuple(types) => types.iter().any(|ty| type_mentions_name(ty, name)),
        TypeKind::Exists { ty, body, .. } => {
            type_mentions_name(ty, name) || type_mentions_name(body, name)
        }
        _ => false,
    }
}

fn expr_mentions(expr: &Expr, name: &str) -> bool {
    match &expr.kind {
        ExprKind::Path { path, .. } => path.segments.iter().any(|segment| segment.name == name),
        ExprKind::Unary { expr, .. } => expr_mentions(expr, name),
        ExprKind::Binary { lhs, rhs, .. } => expr_mentions(lhs, name) || expr_mentions(rhs, name),
        ExprKind::Cast { expr, ty } => expr_mentions(expr, name) || type_mentions_name(ty, name),
        ExprKind::Tuple(items) => items.iter().any(|item| expr_mentions(item, name)),
        _ => identifier_in_text(&crate::lower::expr_text(expr), name),
    }
}

fn identifier_in_text(text: &str, name: &str) -> bool {
    let mut start = 0;
    while start < text.len() {
        let Some(relative) = text[start..].find(name) else {
            break;
        };
        let at = start + relative;
        let end = at + name.len();
        let before = text[..at].chars().next_back();
        let after = text[end..].chars().next();
        let ident = |c: char| c.is_alphanumeric() || c == '_' || c == ':';
        if !before.is_some_and(ident) && !after.is_some_and(ident) {
            return true;
        }
        // Do not skip the remainder of a longer identifier: in `TT`, the
        // second `T` must still be considered with its left boundary intact.
        start = at + text[at..].chars().next().map(char::len_utf8).unwrap_or(1);
    }
    false
}

struct Monomorphiser {
    templates: BTreeMap<String, Template>,
    generic_names: BTreeSet<String>,
    derive_declarations: Vec<lattice_ast::surface::Item>,
    /// Bare `Head::method` → qualified symbol, from the type table's impl
    /// registry. A trait call on a type parameter is rewritten at
    /// instantiation to the concrete head (`T::free` → `PathBuf::free`);
    /// without the qualification the rewritten name is a phantom symbol
    /// no backend can call (the definition is `std::fs::PathBuf::free`)
    /// — the VM's suffix lookup hid it, native rejected the IR (D-127).
    method_symbols: BTreeMap<String, String>,
    instance_names: BTreeMap<String, String>,
    instance_functions: BTreeMap<String, CoreFn>,
    instance_order: Vec<String>,
    instantiated_templates: BTreeSet<String>,
    /// Closure bodies by name (D-93). They are not in the type table, so they
    /// are not templates; a closed instance is cloned from here when the
    /// enclosing generic function is instantiated.
    closures: BTreeMap<String, CoreFn>,
}

impl Monomorphiser {
    fn rewrite_calls(&mut self, function: &mut CoreFn) {
        for region in &mut function.regions {
            for ins in &mut region.instrs {
                // A direct call to a generic template and a `MakeClosure` of
                // one are the same rewrite (D-93): a named function used as a
                // value is a zero-capture closure, and a closure literal in a
                // generic function is a body whose generics are the enclosing
                // function's, recorded as identity `generic_args`.
                let (target, is_closure) = match &ins.op {
                    Op::Call {
                        target: CallTarget::Builtin(target),
                        ..
                    } => (target.clone(), false),
                    Op::MakeClosure { target } => (target.clone(), true),
                    _ => continue,
                };
                let template = self.templates.get(&target).cloned();
                let closure_fn = if template.is_none() {
                    self.closures.get(&target).cloned()
                } else {
                    None
                };
                if template.is_none() && closure_fn.is_none() {
                    continue;
                }
                let Some(signature) = ins.signature.clone() else {
                    continue;
                };
                let mut args = signature.generic_args.clone();
                if lattice_ast::debug::dump("DERIVE_VALUES") {
                    eprintln!("rewrite {target} args={args:?} signature={signature:?}");
                }
                let needed: BTreeSet<String>;
                if let Some(template) = &template {
                    complete_args(template, &signature, &mut args);
                    args.retain(|name, _| {
                        template.generics.contains(name)
                            || name
                                .split("::")
                                .next()
                                .is_some_and(|owner| template.generics.iter().any(|g| g == owner))
                    });
                    needed = template.needed.clone();
                } else {
                    let closure_fn = closure_fn.as_ref().expect("closure body checked above");
                    let mut names: Vec<String> = args.keys().cloned().collect();
                    for name in &self.generic_names {
                        if !names.contains(name) {
                            names.push(name.clone());
                        }
                    }
                    for (param, actual) in closure_fn.params.iter().zip(signature.params.iter()) {
                        infer_types(&param.ty, actual, &names, &mut args);
                    }
                    args.retain(|name, _| names.contains(name));
                    needed = needed_generics(closure_fn, &names);
                    // A concrete closure body needs no instance: retargeting
                    // it to a clone would only duplicate the function.
                    if needed.is_empty() {
                        continue;
                    }
                }
                if !self.args_closed(&needed, &args) {
                    continue;
                }
                let instance = if template.is_some() {
                    self.instantiate(&target, &args)
                } else {
                    self.instantiate_closure(&target, &args)
                };
                if let Some(instance) = instance {
                    match &mut ins.op {
                        Op::Call {
                            target: rewritten, ..
                        } if !is_closure => {
                            *rewritten = CallTarget::Builtin(instance);
                        }
                        Op::MakeClosure { target: rewritten } if is_closure => {
                            *rewritten = instance;
                            // The signature on this instruction may still be
                            // written in generics (a named function value
                            // inferred at its first call); the closed
                            // arguments are what erasure must see.
                            if let Some(sig) = &mut ins.signature {
                                substitute_signature(sig, &args);
                            }
                            if let Some(ty) = &mut ins.result_ty {
                                *ty = substitute(ty, &args);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    fn args_closed(&self, needed: &BTreeSet<String>, args: &BTreeMap<String, TypeArg>) -> bool {
        for name in needed {
            let Some(arg) = args.get(name) else {
                return false;
            };
            if arg_mentions_generic(arg, &self.generic_names) {
                return false;
            }
        }
        true
    }

    fn instantiate(
        &mut self,
        template_name: &str,
        args: &BTreeMap<String, TypeArg>,
    ) -> Option<String> {
        let key = instance_key(template_name, args);
        if let Some(existing) = self.instance_names.get(&key) {
            return Some(existing.clone());
        }
        let template = self.templates.get(template_name)?.clone();
        self.instantiated_templates
            .insert(template_name.to_string());
        let suffix = lattice_ast::hash::hash_str(&key).hex;
        let instance_name = format!("{}@{}", template_name, &suffix[..12]);
        // Insert the name before descending so recursive generic calls terminate
        // with the same instance symbol instead of recursively cloning forever.
        self.instance_names.insert(key, instance_name.clone());
        let mut function = template.function.clone();
        function.name = instance_name.clone();
        let mut helpers = BTreeMap::new();
        substitute_function(&mut function, args, &mut helpers, &self.method_symbols);
        self.rewrite_calls(&mut function);
        let declarations = self.derive_declarations.clone();
        specialize_derived_schemas(&mut function, &declarations);
        function.hash = lattice_ast::hash::canonical_fn(&function);
        self.instance_functions
            .insert(instance_name.clone(), function);
        self.instance_order.push(instance_name.clone());
        for (name, ty) in helpers {
            if self.instance_functions.contains_key(&name) {
                continue;
            }
            let mut helper = scalar_cmp_function(&name, &ty);
            helper.hash = lattice_ast::hash::canonical_fn(&helper);
            self.instance_functions.insert(name.clone(), helper);
            self.instance_order.push(name);
        }
        Some(instance_name)
    }

    /// Close one closure body under the enclosing function's generic
    /// arguments (D-93): the same clone-substitute-rewrite an `instantiate`
    /// does, minus a type-table signature the body never had.
    fn instantiate_closure(
        &mut self,
        target: &str,
        args: &BTreeMap<String, TypeArg>,
    ) -> Option<String> {
        let key = instance_key(target, args);
        if let Some(existing) = self.instance_names.get(&key) {
            return Some(existing.clone());
        }
        let source = self.closures.get(target)?.clone();
        self.instantiated_templates.insert(target.to_string());
        let suffix = lattice_ast::hash::hash_str(&key).hex;
        let instance_name = format!("{}@{}", target, &suffix[..12]);
        self.instance_names.insert(key, instance_name.clone());
        let mut function = source;
        function.name = instance_name.clone();
        let mut helpers = BTreeMap::new();
        substitute_function(&mut function, args, &mut helpers, &self.method_symbols);
        self.rewrite_calls(&mut function);
        let declarations = self.derive_declarations.clone();
        specialize_derived_schemas(&mut function, &declarations);
        function.hash = lattice_ast::hash::canonical_fn(&function);
        self.instance_functions
            .insert(instance_name.clone(), function);
        self.instance_order.push(instance_name.clone());
        for (name, ty) in helpers {
            if self.instance_functions.contains_key(&name) {
                continue;
            }
            let mut helper = scalar_cmp_function(&name, &ty);
            helper.hash = lattice_ast::hash::canonical_fn(&helper);
            self.instance_functions.insert(name.clone(), helper);
            self.instance_order.push(name);
        }
        Some(instance_name)
    }
}

fn complete_args(
    template: &Template,
    signature: &CoreSignature,
    args: &mut BTreeMap<String, TypeArg>,
) {
    let names: Vec<String> = template.generics.clone();
    let mut actual_index = 0;
    for param in &template.signature.params {
        if matches!(param.kind, lattice_ast::surface::ParamKind::AttrOnly(_)) {
            continue;
        }
        let Some(formal) = param.ty() else {
            actual_index += 1;
            continue;
        };
        if let Some(actual) = signature.params.get(actual_index) {
            infer_types(formal, actual, &names, args);
        }
        actual_index += 1;
    }
    // A method's receiver is the one formal the FnSignature spells as a
    // bare `self` (no type to infer from), yet it is where the impl's
    // generics live: `impl[R] Read for BR[R]` records a trait call's
    // receiver argument under "Self", never under `R`, and the call
    // signature's receiver actual is the unresolved `?` — so the call
    // (`r.read(..)` with `r: &mut BR[Stdin]`) stayed an uninstantiated
    // template (the VM reached an unreachable, native emitted the
    // template into the caller). The template CoreFn's own params carry
    // the self type (`&mut BR[R]`); infer the impl generics from it
    // against the call's actual receiver — the recorded "Self" argument
    // when the actual is `?` (insert-only, so a call-site argument
    // already recorded always wins).
    for (param, actual) in template.function.params.iter().zip(&signature.params) {
        let unresolved = matches!(
            &actual.kind,
            TypeKind::Path { path, args } if args.is_empty()
                && path.segments.len() == 1
                && path.segments[0].name == "?"
        );
        let self_actual = if unresolved {
            match args.get("Self") {
                Some(TypeArg::Type(t)) => Some(t.clone()),
                _ => None,
            }
        } else {
            None
        };
        match &self_actual {
            Some(t) => infer_types(&param.ty, t, &names, args),
            None => infer_types(&param.ty, actual, &names, args),
        }
    }
    if signature.params.is_empty() {
        for (formal, actual) in template.signature.params.iter().zip(&signature.rets) {
            if let Some(formal) = formal.ty() {
                infer_types(formal, actual, &names, args);
            }
        }
    }
}

fn instance_key(name: &str, args: &BTreeMap<String, TypeArg>) -> String {
    let mut key = format!("{name}[");
    for (name, arg) in args {
        key.push_str(name);
        key.push('=');
        key.push_str(&arg_key(arg));
        key.push(';');
    }
    key.push(']');
    key
}

fn arg_key(arg: &TypeArg) -> String {
    match arg {
        TypeArg::Type(ty) => type_key(ty),
        TypeArg::Const(expr) => crate::lower::expr_text(expr),
        TypeArg::Lifetime(lifetime) => format!("'{lifetime}"),
        TypeArg::Range(lo, hi) => format!(
            "{}..{}",
            crate::lower::expr_text(lo),
            hi.as_ref().map(crate::lower::expr_text).unwrap_or_default()
        ),
    }
}

fn arg_mentions_generic(arg: &TypeArg, names: &BTreeSet<String>) -> bool {
    match arg {
        TypeArg::Type(ty) => type_mentions(ty, names),
        TypeArg::Const(expr) => names.iter().any(|name| expr_mentions(expr, name)),
        TypeArg::Range(lo, hi) => names.iter().any(|name| {
            expr_mentions(lo, name) || hi.as_ref().is_some_and(|e| expr_mentions(e, name))
        }),
        TypeArg::Lifetime(_) => false,
    }
}

fn substitute_arg(arg: &TypeArg, map: &BTreeMap<String, TypeArg>) -> TypeArg {
    match arg {
        TypeArg::Type(ty) => TypeArg::Type(substitute(ty, map)),
        TypeArg::Const(expr) => TypeArg::Const(substitute_const_expr(expr, map)),
        TypeArg::Range(lo, hi) => TypeArg::Range(
            substitute_const_expr(lo, map),
            hi.as_ref().map(|expr| substitute_const_expr(expr, map)),
        ),
        other => other.clone(),
    }
}

fn substitute_signature(signature: &mut CoreSignature, map: &BTreeMap<String, TypeArg>) {
    for ty in signature.params.iter_mut().chain(&mut signature.rets) {
        *ty = substitute(ty, map);
    }
    for arg in signature.generic_args.values_mut() {
        *arg = substitute_arg(arg, map);
    }
}

fn substitute_key(key: &str, map: &BTreeMap<String, TypeArg>) -> String {
    let mut out = key.to_string();
    // Type keys are a secondary metadata representation.  Structured types are
    // substituted above; this lexical fallback covers Op::{Read,Write,Alloc,...}
    // and preserves symbolic const arguments instead of turning them into `?`.
    for (name, arg) in map {
        let replacement = match arg {
            TypeArg::Type(ty) => type_key(&substitute(ty, map)),
            TypeArg::Const(expr) => {
                let expr = substitute_const_expr(expr, map);
                crate::types::const_int(&expr)
                    .map(|value| value.to_string())
                    .unwrap_or_else(|| crate::lower::expr_text(&expr))
            }
            TypeArg::Range(lo, hi) => format!(
                "{}..{}",
                crate::lower::expr_text(lo),
                hi.as_ref().map(crate::lower::expr_text).unwrap_or_default()
            ),
            TypeArg::Lifetime(lifetime) => format!("'{lifetime}"),
        };
        out = replace_identifier(&out, name, &replacement);
    }
    out
}

fn replace_identifier(text: &str, name: &str, replacement: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut copied = 0;
    let mut search = 0;
    while search < text.len() {
        let Some(relative) = text[search..].find(name) else {
            break;
        };
        let at = search + relative;
        let end = at + name.len();
        let before = text[..at].chars().next_back();
        let after = text[end..].chars().next();
        let ident = |c: char| c.is_alphanumeric() || c == '_' || c == ':';
        if !before.is_some_and(ident) && !after.is_some_and(ident) {
            out.push_str(&text[copied..at]);
            out.push_str(replacement);
            copied = end;
            search = end;
        } else {
            // Keep `copied` unchanged so boundaries refer to the original
            // string, not to a truncated suffix (the `TT` case).
            search = at + text[at..].chars().next().map(char::len_utf8).unwrap_or(1);
        }
    }
    out.push_str(&text[copied..]);
    out
}

fn substitute_op(
    op: &mut Op,
    map: &BTreeMap<String, TypeArg>,
    method_symbols: &BTreeMap<String, String>,
) {
    // A trait call on a type parameter (`T::default()` from a derived `Default`
    // body) is a statically dispatched call on that parameter. At a closed
    // instance the parameter is gone, so the callee name must be rewritten
    // too — otherwise the VM is asked for `T::default` at run time.
    if let Op::Call {
        target: CallTarget::Builtin(target),
        ..
    } = op
    {
        if let Some((owner, rest)) = target.split_once("::") {
            if let Some(arg) = map.get(owner) {
                let arg = substitute_arg(arg, map);
                if let TypeArg::Type(ty) = &arg {
                    let head = crate::types::head_name(&substitute(ty, map));
                    if !head.is_empty() && head != owner {
                        // The bare head is not the callee's symbol: a
                        // spliced type's impl is `std::fs::PathBuf::free`,
                        // and `PathBuf::free` is a phantom no backend can
                        // call (D-127). The type table's impl registry maps
                        // the bare key to the qualified symbol; a head with
                        // no registry entry (a scalar trait call, folded
                        // below) keeps the bare rewrite.
                        let bare = format!("{head}::{rest}");
                        *target = method_symbols.get(&bare).cloned().unwrap_or(bare);
                    }
                }
            }
        }
    }
    match op {
        Op::Cast { from, to, .. } => {
            *from = substitute_key(from, map);
            *to = substitute_key(to, map);
        }
        Op::Alloc { ty, .. }
        | Op::TryAlloc { ty, .. }
        | Op::AllocFill { ty, .. }
        | Op::Read { ty }
        | Op::Write { ty }
        | Op::PtrLoad { ty }
        | Op::PtrStore { ty }
        | Op::VolatileLoad { ty }
        | Op::VolatileStore { ty }
        | Op::Atomic { ty, .. }
        | Op::Construct { ty, .. }
        | Op::Copy { ty }
        | Op::Field { ty, .. } => *ty = substitute_key(ty, map),
        _ => {}
    }
}

/// Rebuild embedded §12.2 schemas for a closed function instance. The schema
/// literal is call metadata, not a stringly type: its root is taken from the
/// already substituted call signature and all generic arguments are resolved
/// by `SchemaBuilder` while the declaration is walked again.
fn specialize_derived_schemas(function: &mut CoreFn, declarations: &[lattice_ast::surface::Item]) {
    for region in &mut function.regions {
        for ins in &mut region.instrs {
            let Some((operation, _old_hex)) = derived_target(ins) else {
                continue;
            };
            let Some(actual) = derived_actual_type(ins, &operation) else {
                continue;
            };
            let mut builder = crate::derive_schema::SchemaBuilder::new(declarations);
            let Some(schema) = builder.for_type(&actual) else {
                continue;
            };
            let replacement = format!(
                "__lat_derive_{operation}:{}",
                lattice_ast::derive::hex_encode(&schema.encode())
            );
            if let Op::Call {
                target: CallTarget::Builtin(target),
                ..
            } = &mut ins.op
            {
                *target = replacement;
            }
        }
    }
}

fn derived_target(ins: &lattice_ast::core::CoreInstr) -> Option<(String, String)> {
    let Op::Call {
        target: CallTarget::Builtin(target),
        ..
    } = &ins.op
    else {
        return None;
    };
    let rest = target.strip_prefix("__lat_derive_")?;
    let (operation, hex) = rest.split_once(':')?;
    if !matches!(
        operation,
        "debug"
            | "hash"
            | "serialize"
            | "deserialize"
            | "to-string"
            | "to-json"
            | "from-json"
            | "to-bytes"
            | "from-bytes"
    ) {
        return None;
    }
    Some((operation.to_string(), hex.to_string()))
}

fn derived_actual_type(
    ins: &lattice_ast::core::CoreInstr,
    operation: &str,
) -> Option<lattice_ast::surface::Type> {
    let signature = ins.signature.as_ref()?;
    if matches!(operation, "deserialize" | "from-json" | "from-bytes") {
        return signature
            .rets
            .first()
            .or(ins.result_ty.as_ref())
            .and_then(result_ok_type);
    }
    signature.params.first().map(strip_value_mode)
}

fn strip_value_mode(mut ty: &lattice_ast::surface::Type) -> lattice_ast::surface::Type {
    loop {
        match &ty.kind {
            TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } => ty = inner,
            _ => return ty.clone(),
        }
    }
}

fn result_ok_type(ty: &lattice_ast::surface::Type) -> Option<lattice_ast::surface::Type> {
    let TypeKind::Path { path, args } = &ty.kind else {
        return None;
    };
    if path.segments.last()?.name != "Result" {
        return None;
    }
    let Some(TypeArg::Type(ok)) = args.first() else {
        return None;
    };
    Some(strip_value_mode(ok))
}

fn substitute_function(
    function: &mut CoreFn,
    map: &BTreeMap<String, TypeArg>,
    helpers: &mut BTreeMap<String, Type>,
    method_symbols: &BTreeMap<String, String>,
) {
    for param in &mut function.params {
        param.ty = substitute(&param.ty, map);
    }
    for ty in &mut function.rets {
        *ty = substitute(ty, map);
    }
    for region in &mut function.regions {
        for (_, ty) in &mut region.params {
            *ty = substitute(ty, map);
        }
        for ins in &mut region.instrs {
            if let Some(ty) = &mut ins.result_ty {
                *ty = substitute(ty, map);
            }
            if let Some(signature) = &mut ins.signature {
                substitute_signature(signature, map);
            }
            substitute_op(&mut ins.op, map, method_symbols);
            fold_scalar_default(ins);
            fold_scalar_trait(ins, helpers);
        }
    }
}

/// Close a scalar `Default::default()` left behind by a generic derived body.
///
/// A derived `Default` for `struct P[T] { x: T }` lowers `x: Default::default()`
/// once, with `T` still open, into the statically dispatched call `T::default`.
/// At an instance `T = u64` there is no `u64::default` runtime symbol — the
/// scalar impls are intrinsics — so the call becomes the zero value directly.
/// Erasure turns an instruction that has a result, no operands and one literal
/// into `Const`, which both backends already emit.
fn fold_scalar_default(ins: &mut lattice_ast::core::CoreInstr) {
    let lattice_ast::core::Op::Call {
        target: lattice_ast::core::CallTarget::Builtin(target),
        ..
    } = &ins.op
    else {
        return;
    };
    let Some((owner, method)) = target.split_once("::") else {
        return;
    };
    if method != "default" || owner.contains("::") || !ins.operands.is_empty() {
        return;
    }
    // Only a scalar owner is folded; a nominal owner (`P::default`) is a real
    // runtime function and stays a call.
    let ty = ins
        .signature
        .as_ref()
        .and_then(|signature| signature.rets.first().cloned())
        .or_else(|| ins.result_ty.clone());
    let Some(ty) = ty else { return };
    let literal = match crate::types::scalar_primitive(ty.strip_mode()).as_deref() {
        Some("bool") => lattice_ast::core::LitVal::Bool(false),
        Some("char") => lattice_ast::core::LitVal::Char('\0'),
        Some(name) if name.starts_with('f') => lattice_ast::core::LitVal::Float(0.0),
        Some(_) => lattice_ast::core::LitVal::Int(0),
        None if matches!(ty.strip_mode().kind, lattice_ast::surface::TypeKind::Unit) => {
            lattice_ast::core::LitVal::Unit
        }
        None => return,
    };
    ins.op = lattice_ast::core::Op::Ghost {
        note: "scalar default".into(),
    };
    ins.operands.clear();
    ins.lits = vec![literal];
    ins.result_ty = Some(ty);
    ins.signature = None;
}

/// The symbol prefix of the comparison helper this pass synthesizes.
const SCALAR_CMP_PREFIX: &str = "__lat_scalar_cmp";

/// Close a scalar trait call left behind by a generic derived body.
///
/// `#[derive(Clone/Eq/Ord)]` for `struct P[T] { x: T }` lowers the field
/// operation once, with `T` still open, as the statically dispatched call
/// `T::clone`/`T::eq`/`T::cmp`.  At an instance `T = u64` there is no such
/// runtime symbol — the scalar impls are lowering intrinsics, not functions —
/// so each call becomes the operation a concrete `u64` receiver would have
/// produced.  A nominal owner (`Q::eq` for a derived `Q`) stays a call: that is
/// a real function of the instance.
fn fold_scalar_trait(ins: &mut CoreInstr, helpers: &mut BTreeMap<String, Type>) {
    let Op::Call {
        target: CallTarget::Builtin(target),
        ..
    } = &ins.op
    else {
        return;
    };
    let Some((owner, method)) = target.split_once("::") else {
        return;
    };
    if owner.contains("::") {
        return;
    }
    let Some(signature) = ins.signature.clone() else {
        return;
    };
    // The compared value is the borrowed argument; `clone` has no `&self` in its
    // resolved parameter list, so it is identified by the result instead.
    let value = match method {
        "clone" => signature.rets.first(),
        "eq" | "cmp" => signature.params.get(1),
        _ => None,
    };
    let Some((name, ty)) = value.and_then(scalar_type) else {
        return;
    };
    if name != owner {
        return;
    }
    // `Eq`/`Ord` reject f32/f64 fields at declaration and again at the concrete
    // receiver of a derived call (`instantiated_diagnostic`), so a float owner
    // here means the check was bypassed: leave the call to fail closed rather
    // than give the instance an IEEE comparison an `Eq`/`Ord` impl may not have.
    if matches!(method, "eq" | "cmp") && comparison_op(&ty, CmpPred::Eq).is_none() {
        return;
    }
    match method {
        "clone" if ins.operands.len() == 1 => {
            ins.op = Op::Copy { ty: type_key(&ty) };
            ins.lits.clear();
            ins.result_ty = Some(ty);
            ins.signature = None;
        }
        "eq" if ins.operands.len() == 2 => {
            let is_bool = signature
                .rets
                .first()
                .is_some_and(|ret| head_name(ret) == "bool");
            if !is_bool {
                return;
            }
            let Some(op) = comparison_op(&ty, CmpPred::Eq) else {
                return;
            };
            ins.op = op;
            ins.lits.clear();
            ins.result_ty = signature.rets.first().cloned();
            ins.signature = None;
        }
        "cmp" if ins.operands.len() == 2 => {
            // `Ordering` needs control flow (three variants), so the instance
            // calls a synthesized function instead of an inline comparison.
            let Some(ordering) = signature.rets.first().cloned() else {
                return;
            };
            if head_name(&ordering) != "Ordering" {
                return;
            }
            let helper = format!("{}::{}", SCALAR_CMP_PREFIX, type_key(&ty));
            helpers.insert(helper.clone(), ty.clone());
            if let Op::Call {
                target: CallTarget::Builtin(target),
                ..
            } = &mut ins.op
            {
                *target = helper;
            }
            ins.signature = Some(lattice_ast::core::CoreSignature {
                params: vec![ty.clone(), ty.clone()],
                rets: vec![ordering],
                generic_args: BTreeMap::new(),
            });
        }
        _ => {}
    }
}

/// A closed scalar type and the type name its statically dispatched call uses.
fn scalar_type(ty: &Type) -> Option<(String, Type)> {
    let ty = ty.strip_mode().clone();
    crate::types::scalar_primitive(&ty)?;
    Some((head_name(&ty), ty))
}

/// The Core comparison that a concrete receiver of this scalar type uses, or
/// `None` for the float primitives, whose `Eq`/`Ord` instances are rejected.
fn comparison_op(ty: &Type, pred: CmpPred) -> Option<Op> {
    match head_name(ty).as_str() {
        name if lattice_ast::scalars::is_float(name) => None,
        _ => Some(Op::Cmp(pred)),
    }
}

/// The `Ordering`-producing body for one scalar type.
///
/// This is the same diamond lowering emits for a concrete `a.cmp(&b)`
/// (`scalar_cmp.less/equality/equal/greater/join`), written once per instance
/// type: every operation in it already has a VM and an LLVM form, so the
/// instance needs no new backend support and no fabricated layout.
fn scalar_cmp_function(name: &str, ty: &Type) -> CoreFn {
    let span = ty.span;
    let bool_ty = Type::path(lattice_ast::surface::Path::new(
        vec![lattice_ast::surface::Ident::new("bool", span)],
        span,
    ));
    let ordering = Type::path(lattice_ast::surface::Path::new(
        vec![lattice_ast::surface::Ident::new("Ordering", span)],
        span,
    ));
    let instr = |result: ValueId, op: Op, operands: Vec<ValueId>, lits, ty: Type| CoreInstr {
        result: Some(result),
        op,
        operands,
        lits,
        cert: None,
        trap: false,
        result_ty: Some(ty),
        signature: None,
    };
    let compare = |result: ValueId, pred: CmpPred| {
        let op = comparison_op(ty, pred).expect("a non-float scalar comparison");
        instr(result, op, vec![0, 1], vec![], bool_ty.clone())
    };
    // A variant value is a symbolic tag operand plus the declared payload; the
    // tag is a literal, which lowering also spells `Ghost` + one literal.
    let variant = |tag: ValueId, value: ValueId, name: &str| {
        [
            instr(
                tag,
                Op::Ghost {
                    note: format!("const {name}"),
                },
                vec![],
                vec![LitVal::Sym(name.into())],
                Type::unit(span),
            ),
            instr(
                value,
                Op::Construct {
                    ty: "Ordering".into(),
                    variant: Some(name.into()),
                    arity: 1,
                },
                vec![tag],
                vec![],
                ordering.clone(),
            ),
        ]
    };
    let region = |id: RegionId, label: &str, params, instrs, term| CoreRegion {
        id,
        label: label.into(),
        params,
        instrs,
        term,
    };
    let [less_tag, less] = variant(3, 4, "Less");
    let [equal_tag, equal] = variant(6, 7, "Equal");
    let [greater_tag, greater] = variant(9, 10, "Greater");
    CoreFn {
        hash: lattice_ast::hash::Hash::zero(),
        name: name.into(),
        params: vec![
            CoreParam {
                name: "self".into(),
                ty: ty.clone(),
                mode: Mode::Elided,
            },
            CoreParam {
                name: "other".into(),
                ty: ty.clone(),
                mode: Mode::Elided,
            },
        ],
        rets: vec![ordering.clone()],
        entry: 0,
        regions: vec![
            region(
                0,
                "scalar_cmp.entry",
                vec![],
                vec![
                    instr(
                        0,
                        Op::Ghost {
                            note: "param self".into(),
                        },
                        vec![],
                        vec![],
                        ty.clone(),
                    ),
                    instr(
                        1,
                        Op::Ghost {
                            note: "param other".into(),
                        },
                        vec![],
                        vec![],
                        ty.clone(),
                    ),
                    compare(2, CmpPred::Lt),
                ],
                Terminator::Br {
                    cond: 2,
                    then_args: vec![],
                    then_region: 1,
                    else_args: vec![],
                    else_region: 2,
                },
            ),
            region(
                1,
                "scalar_cmp.less",
                vec![],
                vec![less_tag, less],
                Terminator::Jmp {
                    target: 4,
                    args: vec![4],
                },
            ),
            region(
                2,
                "scalar_cmp.equality",
                vec![],
                vec![compare(5, CmpPred::Eq)],
                Terminator::Br {
                    cond: 5,
                    then_args: vec![],
                    then_region: 3,
                    else_args: vec![],
                    else_region: 5,
                },
            ),
            region(
                3,
                "scalar_cmp.equal",
                vec![],
                vec![equal_tag, equal],
                Terminator::Jmp {
                    target: 4,
                    args: vec![7],
                },
            ),
            region(
                4,
                "scalar_cmp.join",
                vec![(8, ordering.clone())],
                vec![],
                Terminator::Ret(vec![8], Vec::new()),
            ),
            region(
                5,
                "scalar_cmp.greater",
                vec![],
                vec![greater_tag, greater],
                Terminator::Jmp {
                    target: 4,
                    args: vec![10],
                },
            ),
        ],
        kind: FnKind::Sync,
        eff: vec![],
        cost: vec![],
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identifier_replacement_does_not_rewrite_longer_names() {
        assert_eq!(replace_identifier("Arr[T, n]", "T", "u64"), "Arr[u64, n]");
        assert_eq!(replace_identifier("Nat[T]", "T", "u64"), "Nat[u64]");
        assert_eq!(replace_identifier("TT", "T", "u64"), "TT");
    }
}
