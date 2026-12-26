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
    infer_types, substitute, substitute_const_expr, type_key, FnSignature, TypeTable,
};
use lattice_ast::core::{CallTarget, CoreFn, CoreSignature, Op};
use lattice_ast::surface::{Expr, ExprKind, Type, TypeArg, TypeKind};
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

/// Monomorphise a lowered program after certificate/trap attachment.
///
/// Non-generic functions retain their names.  A generic function is emitted
/// only as a concrete instance reached from a call; an uninstantiated template
/// is deliberately omitted rather than being silently erased with a wrong
/// array/layout.  The original `Lowered` list remains available to the solver,
/// which has already attached certificates to the cloned instructions.
pub fn monomorphise_program(functions: &[CoreFn], types: &TypeTable) -> Vec<CoreFn> {
    monomorphise_for_execution(functions, types).functions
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
    let mut mono = Monomorphiser {
        templates,
        generic_names,
        instance_names: BTreeMap::new(),
        instance_functions: BTreeMap::new(),
        instance_order: Vec::new(),
        instantiated_templates: BTreeSet::new(),
    };
    let mut out = Vec::new();
    for function in functions {
        if mono.templates.contains_key(&function.name) {
            continue;
        }
        let mut function = function.clone();
        mono.rewrite_calls(&mut function);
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
    instance_names: BTreeMap<String, String>,
    instance_functions: BTreeMap<String, CoreFn>,
    instance_order: Vec<String>,
    instantiated_templates: BTreeSet<String>,
}

impl Monomorphiser {
    fn rewrite_calls(&mut self, function: &mut CoreFn) {
        for region in &mut function.regions {
            for ins in &mut region.instrs {
                let target = match &ins.op {
                    Op::Call {
                        target: CallTarget::Builtin(target),
                        ..
                    } => Some(target.clone()),
                    _ => None,
                };
                let Some(target) = target else {
                    continue;
                };
                let Some(template) = self.templates.get(&target).cloned() else {
                    continue;
                };
                let Some(signature) = ins.signature.clone() else {
                    continue;
                };
                let mut args = signature.generic_args.clone();
                complete_args(&template, &signature, &mut args);
                args.retain(|name, _| template.generics.contains(name));
                if !self.args_are_closed(&template, &args) {
                    continue;
                }
                if let Some(instance) = self.instantiate(&target, &args) {
                    if let Op::Call {
                        target: CallTarget::Builtin(target),
                        ..
                    } = &mut ins.op
                    {
                        *target = instance;
                    }
                }
            }
        }
    }

    fn args_are_closed(&self, template: &Template, args: &BTreeMap<String, TypeArg>) -> bool {
        for name in &template.needed {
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
        substitute_function(&mut function, args);
        self.rewrite_calls(&mut function);
        function.hash = lattice_ast::hash::canonical_fn(&function);
        self.instance_functions
            .insert(instance_name.clone(), function);
        self.instance_order.push(instance_name.clone());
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

fn substitute_op(op: &mut Op, map: &BTreeMap<String, TypeArg>) {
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
        | Op::Field { ty, .. } => *ty = substitute_key(ty, map),
        _ => {}
    }
}

fn substitute_function(function: &mut CoreFn, map: &BTreeMap<String, TypeArg>) {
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
            substitute_op(&mut ins.op, map);
        }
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
