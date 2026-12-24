//! `#[derive(Clone, Eq, Ord, Default)]` for structs (SPEC §4.1, §12.1).
//!
//! Deriving is source-to-source expansion: for each requested trait this module
//! synthesises an `impl Trait for S` whose methods are lowered, certified and
//! erased by the *same* pipeline as user-written impls. Generated method names
//! are qualified (`S::clone`, `S::eq`, …) so two derived structs in one module
//! never collide in Core or LIR, and method calls `s.clone()` resolve to them
//! through the receiver's type.
//!
//! Marker predicates (`Copy`, `Pod`, `Send`, …) need no generated code: they are
//! already derived from the type's structure by `lattice_core::derive_predicate`.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    Attr, AttrArg, AttrValue, FieldDecl, ImplItem, Item, ItemKind, StructDecl,
};
use lattice_ast::Span;

const IMPL_TRAITS: &[&str] = &["Clone", "Eq", "Ord", "Default"];
const MARKER_PREDICATES: &[&str] = &[
    "Copy", "Pod", "Send", "Sync", "Public", "CAbi", "Zeroize", "Diff",
];

/// Expand `#[derive(...)]` on every struct in `items`, including nested `mod`s.
/// Generated impls are inserted immediately after the struct they belong to.
pub fn expand_derives(items: &mut Vec<Item>, diags: &mut Vec<Diagnostic>) {
    let mut out = Vec::with_capacity(items.len());
    for item in items.iter() {
        out.push(item.clone());
        match &item.kind {
            ItemKind::Mod(m) => {
                if let Some(inner) = &m.items {
                    let mut expanded = inner.clone();
                    expand_derives(&mut expanded, diags);
                    if let ItemKind::Mod(m) = &mut out.last_mut().unwrap().kind {
                        m.items = Some(expanded);
                    }
                }
            }
            ItemKind::Struct(s) => {
                let traits = derive_traits(&item.attrs, diags);
                if !traits.is_empty() {
                    generate(item, s, &traits, &mut out, diags);
                }
            }
            _ => {}
        }
    }
    *items = out;
}

/// The trait names requested by the item's `#[derive(...)]` attributes, in
/// source order, without duplicates.
fn derive_traits(attrs: &[Attr], diags: &mut Vec<Diagnostic>) -> Vec<String> {
    let mut names = Vec::new();
    for attr in attrs {
        if attr.name() != "derive" {
            continue;
        }
        let Attr::Plain { args, span, .. } = attr else {
            continue;
        };
        if args.is_empty() {
            diags.push(
                Diagnostic::new(ErrorCode::Name, *span, "`#[derive]` needs at least one trait")
                    .with_subcode("DERIVE"),
            );
            continue;
        }
        for arg in args {
            let name = match arg {
                AttrArg::Flag(id) => id.name.clone(),
                AttrArg::Lit(AttrValue::Ident(s)) => s.clone(),
                other => {
                    diags.push(
                        Diagnostic::new(
                            ErrorCode::Name,
                            attr.span(),
                            format!("unsupported derive argument `{other:?}`"),
                        )
                        .with_subcode("DERIVE"),
                    );
                    continue;
                }
            };
            if !IMPL_TRAITS.contains(&name.as_str())
                && !MARKER_PREDICATES.contains(&name.as_str())
            {
                diags.push(
                    Diagnostic::new(
                        ErrorCode::Name,
                        attr.span(),
                        format!("unknown derive trait `{name}`"),
                    )
                    .with_subcode("DERIVE"),
                );
                continue;
            }
            if !names.contains(&name) {
                names.push(name);
            }
        }
    }
    names
}

fn is_int(ty: &str) -> bool {
    matches!(
        ty,
        "i8" | "i16" | "i32" | "i64" | "isize" | "u8" | "u16" | "u32" | "u64" | "usize"
            | "c_int" | "c_uint" | "c_long" | "c_ulong" | "c_size_t" | "c_ssize_t" | "Fin" | "Nat"
    )
}

fn is_float(ty: &str) -> bool {
    matches!(ty, "f16" | "bf16" | "f32" | "f64")
}

fn is_scalar(ty: &str) -> bool {
    is_int(ty) || is_float(ty) || matches!(ty, "bool" | "char")
}

/// Head name of a field type (ignoring generic arguments).
fn head_of(ty: &str) -> &str {
    ty.split('[').next().unwrap_or(ty).trim()
}

fn default_value(ty: &str) -> Option<&'static str> {
    let head = head_of(ty);
    if is_int(head) {
        Some("0")
    } else if is_float(head) {
        Some("0.0")
    } else if head == "bool" {
        Some("false")
    } else {
        None
    }
}

/// Generate the impls for one struct and append them to `out`.
fn generate(
    item: &Item,
    s: &StructDecl,
    traits: &[String],
    out: &mut Vec<Item>,
    diags: &mut Vec<Diagnostic>,
) {
    let name = s.name.name.clone();
    if !s.generics.params.is_empty() {
        diags.push(
            Diagnostic::new(
                ErrorCode::Name,
                item.span,
                format!("`#[derive]` on generic struct `{name}` is not supported"),
            )
            .with_subcode("DERIVE"),
        );
        return;
    }
    let fields: Vec<(String, String)> = s
        .fields
        .iter()
        .map(|f: &FieldDecl| (f.name.name.clone(), f.ty.describe()))
        .collect();

    let mut impls = String::new();
    for tr in traits {
        match tr.as_str() {
            "Copy" | "Pod" | "Send" | "Sync" | "Public" | "CAbi" | "Zeroize" | "Diff" => {}
            "Clone" | "Eq" | "Ord" => {
                if let Some((f, ty)) = fields.iter().find(|(_, ty)| !is_scalar(head_of(ty))) {
                    diags.push(
                        Diagnostic::new(
                            ErrorCode::Name,
                            item.span,
                            format!("cannot derive `{tr}`: field `{f}` has type `{ty}`"),
                        )
                        .with_subcode("DERIVE"),
                    );
                    continue;
                }
                match tr.as_str() {
                    "Clone" => impls.push_str(&clone_impl(&name, &fields)),
                    "Eq" => impls.push_str(&eq_impl(&name, &fields)),
                    "Ord" => impls.push_str(&ord_impl(&name, &fields)),
                    _ => {}
                }
            }
            "Default" => impls.push_str(&default_impl(&name, &fields, item.span, diags)),
            _ => {}
        }
    }
    if impls.is_empty() {
        return;
    }

    // Pad the generated source so its spans point at the deriving struct in the
    // user's file rather than at line 1..N of a synthetic buffer.
    let padded = format!("{}{}", " ".repeat(item.span.start as usize), impls);
    let parsed = lattice_parser::parse_program(0, &padded);
    for d in parsed.diagnostics {
        diags.push(d);
    }
    for mut gen in parsed.program.items {
        qualify_methods(&mut gen, &name);
        out.push(gen);
    }
}

/// Rename generated impl methods from `clone` to `S::clone` etc., so their Core
/// and LIR names match `lower_method`'s `Head::method` call targets and cannot
/// clash with another struct's derived impl.
fn qualify_methods(item: &mut Item, struct_name: &str) {
    if let ItemKind::Impl(imp) = &mut item.kind {
        for m in &mut imp.items {
            if let ImplItem::Fn(f) = m {
                f.name.name = format!("{struct_name}::{}", f.name.name);
            }
        }
    }
}

fn struct_lit(name: &str, fields: &[(String, String)], values: &[String]) -> String {
    let inits: Vec<String> = fields
        .iter()
        .zip(values.iter())
        .map(|((f, _), v)| format!("{f}: {v}"))
        .collect();
    format!("{name} {{ {} }}", inits.join(", "))
}

fn clone_impl(name: &str, fields: &[(String, String)]) -> String {
    let vals: Vec<String> = fields.iter().map(|(f, _)| format!("self.{f}")).collect();
    let body = struct_lit(name, fields, &vals);
    format!(
        "impl Clone for {name} {{\n  fn clone(&self) -> {name}\n    eff() cost(time <= 2, work <= 2, mem = 0)\n  {{ {body} }}\n}}\n"
    )
}

fn eq_impl(name: &str, fields: &[(String, String)]) -> String {
    let body = if fields.is_empty() {
        "true".to_string()
    } else {
        fields
            .iter()
            .map(|(f, _)| format!("self.{f} == other.{f}"))
            .collect::<Vec<_>>()
            .join(" && ")
    };
    format!(
        "impl Eq for {name} {{\n  fn eq(&self, other: {name}) -> bool\n    eff() cost(time <= 2, work <= 2, mem = 0)\n  {{ {body} }}\n}}\n"
    )
}

fn ord_impl(name: &str, fields: &[(String, String)]) -> String {
    let mut chain = "Ordering::Equal".to_string();
    for (f, _) in fields.iter().rev() {
        chain = format!(
            "if self.{f} < other.{f} {{ Ordering::Less }} else if other.{f} < self.{f} {{ Ordering::Greater }} else {{ {chain} }}"
        );
    }
    format!(
        "impl Ord for {name} {{\n  fn cmp(&self, other: {name}) -> Ordering\n    eff() cost(time <= 4, work <= 4, mem = 0)\n  {{ {chain} }}\n}}\n"
    )
}

fn default_impl(
    name: &str,
    fields: &[(String, String)],
    span: Span,
    diags: &mut Vec<Diagnostic>,
) -> String {
    for (f, ty) in fields {
        if default_value(ty).is_none() {
            diags.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    span,
                    format!("cannot derive `Default`: field `{f}` has type `{ty}`"),
                )
                .with_subcode("DERIVE"),
            );
            return String::new();
        }
    }
    let vals: Vec<String> = fields
        .iter()
        .map(|(_, ty)| default_value(ty).unwrap_or("0").to_string())
        .collect();
    let body = struct_lit(name, fields, &vals);
    format!(
        "impl Default for {name} {{\n  fn default() -> {name}\n    eff() cost(time <= 2, work <= 2, mem = 0)\n  {{ {body} }}\n}}\n"
    )
}
