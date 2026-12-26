//! `#[derive(...)]` synthesis (SPEC §12.2).
//!
//! The generator is untrusted. It writes each derived impl as source text,
//! parses it with collapsed spans, and returns ordinary `impl` items to the
//! pipeline, so every derived body is re-checked like hand-written code
//! (trait resolution, linearity, effects, costs). This module only validates
//! the closed derive family (`E2008`) and produces the bodies.
//!
//! Implemented in this build: `Clone`, `Eq`, `Ord`, `Free` (structs and
//! enums), and `Default` (structs and enums with one `#[default]` unit
//! variant). `Debug`, `Hash`, `Serialize`, and `Deserialize` are named by the
//! closed set but their generators are not implemented yet; they are rejected
//! with `E2008/DERIVE_NOT_IMPLEMENTED` rather than silently ignored.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::*;
use lattice_ast::Span;

/// The closed name list of §12.2.
pub const DERIVE_NAMES: &[&str] = &[
    "Serialize",
    "Deserialize",
    "Debug",
    "Clone",
    "Free",
    "Eq",
    "Ord",
    "Hash",
    "Default",
];

/// Derives whose generator exists in this build.
const IMPLEMENTED: &[&str] = &["Clone", "Eq", "Ord", "Free", "Default"];

/// Expand every `#[derive]` in `items` (recursing into inline modules),
/// appending the generated impls directly after their type definition.
pub fn expand_derives(items: &[Item], diags: &mut Vec<Diagnostic>) -> Vec<Item> {
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        if let ItemKind::Mod(m) = &item.kind {
            if let Some(inner) = &m.items {
                let mut m2 = m.clone();
                m2.items = Some(expand_derives(inner, diags));
                out.push(Item {
                    kind: ItemKind::Mod(m2),
                    ..item.clone()
                });
                continue;
            }
        }
        out.push(item.clone());
        match &item.kind {
            ItemKind::Struct(_) | ItemKind::Enum(_) => {
                for name in derive_names(item, diags) {
                    if let Some(imp) = derive_one(item, &name, diags) {
                        out.push(imp);
                    }
                }
            }
            _ => check_placement(item, diags),
        }
    }
    out
}

fn e2008(span: Span, sub: &'static str, msg: String) -> Diagnostic {
    Diagnostic::new(ErrorCode::Derive, span, msg).with_subcode(sub)
}

/// Placement of the derive family on items other than `struct`/`enum`.
fn check_placement(item: &Item, diags: &mut Vec<Diagnostic>) {
    for a in &item.attrs {
        if let Attr::Plain { name, span, .. } = a {
            if matches!(name.name.as_str(), "derive" | "ser" | "dbg" | "default") {
                diags.push(e2008(
                    *span,
                    "DERIVE_PLACEMENT",
                    format!(
                        "`#[{}]` is only legal on struct/enum definitions (SPEC §12.2)",
                        name.name
                    ),
                ));
            }
        }
    }
}

/// Validate the `#[derive(...)]` list of a type definition (names only,
/// duplicates rejected) and return the names in source order.
fn derive_names(item: &Item, diags: &mut Vec<Diagnostic>) -> Vec<String> {
    let mut seen: Vec<String> = Vec::new();
    for a in &item.attrs {
        let Attr::Plain { name, args, span } = a else {
            continue;
        };
        if name.name == "ser" || name.name == "dbg" || name.name == "default" {
            diags.push(e2008(
                *span,
                "DERIVE_PLACEMENT",
                format!(
                    "`#[{}]` is only legal on fields or variants (SPEC §12.2)",
                    name.name
                ),
            ));
        }
        if name.name != "derive" {
            continue;
        }
        for arg in args {
            let id = match arg {
                AttrArg::Flag(id) => id,
                _ => {
                    diags.push(e2008(
                        *span,
                        "DERIVE_UNKNOWN",
                        "`#[derive(...)]` takes bare derive names only".into(),
                    ));
                    continue;
                }
            };
            if !DERIVE_NAMES.contains(&id.name.as_str()) {
                diags.push(e2008(
                    id.span,
                    "DERIVE_UNKNOWN",
                    format!("unknown derive `{}` (closed set, SPEC §12.2)", id.name),
                ));
            } else if seen.contains(&id.name) {
                diags.push(e2008(
                    id.span,
                    "DERIVE_DUPLICATE",
                    format!("derive `{}` requested twice", id.name),
                ));
            } else {
                seen.push(id.name.clone());
            }
        }
    }
    seen
}

/// Field types of a type definition, in declaration order.
fn field_types(item: &Item) -> Vec<Type> {
    match &item.kind {
        ItemKind::Struct(s) => s.fields.iter().map(|f| f.ty.clone()).collect(),
        ItemKind::Enum(e) => e.variants.iter().flat_map(|v| v.payload_types()).collect(),
        _ => Vec::new(),
    }
}

/// Whether any path in `ty` (at any depth) has a first segment accepted by
/// `pred`.
fn any_path(ty: &Type, pred: &dyn Fn(&str) -> bool) -> bool {
    match &ty.kind {
        TypeKind::Own(t) | TypeKind::Slice(t) => any_path(t, pred),
        TypeKind::Borrow { inner, .. } => any_path(inner, pred),
        TypeKind::Path { path, args } => {
            path.segments.first().is_some_and(|s| pred(&s.name))
                || args.iter().any(|a| match a {
                    TypeArg::Type(t) => any_path(t, pred),
                    _ => false,
                })
        }
        TypeKind::Tuple(ts) => ts.iter().any(|t| any_path(t, pred)),
        TypeKind::Exists { ty, body, .. } => any_path(ty, pred) || any_path(body, pred),
        TypeKind::Unit | TypeKind::Never | TypeKind::Impl(_) => false,
    }
}

fn derive_one(item: &Item, name: &str, diags: &mut Vec<Diagnostic>) -> Option<Item> {
    if !matches!(item.kind, ItemKind::Struct(_) | ItemKind::Enum(_)) {
        return None;
    }
    let is_enum = matches!(item.kind, ItemKind::Enum(_));
    let generics = match &item.kind {
        ItemKind::Struct(s) => &s.generics,
        ItemKind::Enum(e) => &e.generics,
        _ => return None,
    };
    let type_name = match &item.kind {
        ItemKind::Struct(s) => s.name.name.clone(),
        ItemKind::Enum(e) => e.name.name.clone(),
        _ => return None,
    };
    let not_impl = |what: &str| {
        e2008(
            item.span,
            "DERIVE_NOT_IMPLEMENTED",
            format!("`#[derive({name})]` {what} is not implemented in this build (SPEC §12.2)"),
        )
    };
    // Validate the float exclusion before reporting that a generator is absent:
    // `Hash` has the same axiomatic exclusion even though its traversal is not
    // implemented in this build.
    if matches!(name, "Eq" | "Ord" | "Hash") {
        let float = |n: &str| n == "f32" || n == "f64";
        if field_types(item).iter().any(|t| any_path(t, &float)) {
            diags.push(e2008(
                item.span,
                "DERIVE_FLOAT_FIELD",
                format!("`#[derive({name})]` on `{type_name}`: a field contains a float type (SPEC §12.2)"),
            ));
            return None;
        }
    }
    if !IMPLEMENTED.contains(&name) {
        diags.push(not_impl("for this type shape"));
        return None;
    }
    if name == "Default" && is_enum {
        let ItemKind::Enum(e) = &item.kind else {
            unreachable!()
        };
        let defaults: Vec<&VariantDecl> = e
            .variants
            .iter()
            .filter(|v| {
                v.attrs
                    .iter()
                    .any(|a| matches!(a, Attr::Plain { name, .. } if name.name == "default"))
            })
            .collect();
        if defaults.len() != 1 || !defaults[0].payload.is_empty() || !defaults[0].fields.is_empty()
        {
            diags.push(e2008(
                item.span,
                "DEFAULT_VARIANT",
                "enum Default requires exactly one #[default] unit variant (SPEC §12.2)".into(),
            ));
            return None;
        }
    }
    let self_ty = self_text(&type_name, generics);
    let body = match &item.kind {
        ItemKind::Struct(s) => struct_body(name, &type_name, &self_ty, s),
        ItemKind::Enum(e) => enum_body(name, &type_name, &self_ty, e),
        _ => return None,
    };
    let trait_name = name;
    let src = format!("impl {trait_name} for D {{ {body} }}");
    let parsed = lattice_parser::parser::parse_program_at(&src, item.span);
    if !parsed.diagnostics.is_empty() {
        diags.push(e2008(
            item.span,
            "DERIVE_NOT_IMPLEMENTED",
            format!("internal: generated `{name}` for `{type_name}` did not parse"),
        ));
        return None;
    }
    let mut imp = match parsed.program.items.into_iter().next() {
        Some(Item {
            kind: ItemKind::Impl(imp),
            ..
        }) => imp,
        _ => return None,
    };

    // Header: the type with its own generic parameters, plus the derived
    // trait as a bound on each type parameter that occurs in a field (§12.2).
    let span = item.span;
    let mut args = Vec::new();
    let mut params = Vec::new();
    for p in &generics.params {
        match p {
            GenericParam::Lifetime(l, sp) => {
                args.push(TypeArg::Lifetime(l.clone()));
                params.push(GenericParam::Lifetime(l.clone(), *sp));
            }
            GenericParam::Type(id, bounds) => {
                let occurs = field_types(item)
                    .iter()
                    .any(|t| any_path(t, &|n: &str| n == id.name));
                let mut bounds = bounds.clone();
                if occurs {
                    bounds.push(Bound {
                        path: Path::new(vec![Ident::new(trait_name, span)], span),
                        args: Vec::new(),
                        fn_sugar: None,
                    });
                }
                args.push(TypeArg::Type(Type::path(Path::new(vec![id.clone()], span))));
                params.push(GenericParam::Type(id.clone(), bounds));
            }
            GenericParam::Const(id, ty) => {
                args.push(TypeArg::Type(Type::path(Path::new(
                    vec![id.clone()],
                    span,
                ))));
                params.push(GenericParam::Const(id.clone(), ty.clone()));
            }
        }
    }
    imp.generics = Generics {
        params,
        span: generics.span,
    };
    imp.self_ty = Type::new(
        TypeKind::Path {
            path: Path::new(vec![Ident::new(type_name, span)], span),
            args,
        },
        span,
    );
    Some(Item {
        attrs: Vec::new(),
        vis: Vis::Private,
        kind: ItemKind::Impl(imp),
        span,
    })
}

/// `(lhs, rhs)` pairs, compared as `lhs.eq(rhs)` and conjoined.
fn chain_eq(pairs: &[(String, String)]) -> String {
    if pairs.is_empty() {
        return "true".into();
    }
    pairs
        .iter()
        .map(|(l, r)| format!("{l}.eq({r})"))
        .collect::<Vec<_>>()
        .join(" && ")
}

/// Lexicographic `cmp` over `(lhs, rhs)` pairs, first non-equal wins.
fn chain_cmp(pairs: &[(String, String)]) -> String {
    match pairs {
        [] => "Ordering::Equal".into(),
        [(l, r)] => format!("{l}.cmp({r})"),
        [(l, r), rest @ ..] => format!(
            "match {l}.cmp({r}) {{ Ordering::Equal => {}, o => o, }}",
            chain_cmp(rest)
        ),
    }
}

/// Pattern `Path(p0, p1, ...)` or `Path` for a variant with payload names.
fn variant_pat(path: &str, names: &[String]) -> String {
    if names.is_empty() {
        path.to_string()
    } else {
        format!("{path}({})", names.join(", "))
    }
}

/// Concrete self-type spelling for the generated text (`N` or `N[T, 'a]`).
/// `Self` is avoided: the type table resolves impl return types by name, and
/// a bare `Self` does not resolve to the defining type (checked, §3.3).
fn self_text(type_name: &str, generics: &Generics) -> String {
    if generics.params.is_empty() {
        return type_name.to_string();
    }
    let args: Vec<String> = generics
        .params
        .iter()
        .map(|p| match p {
            GenericParam::Lifetime(l, _) => format!("'{l}"),
            other => other.name(),
        })
        .collect();
    format!("{type_name}[{}]", args.join(", "))
}

fn struct_body(trait_name: &str, type_name: &str, self_ty: &str, s: &StructDecl) -> String {
    let fields: Vec<&str> = s.fields.iter().map(|f| f.name.name.as_str()).collect();
    match trait_name {
        "Clone" => {
            let inits: Vec<String> = fields
                .iter()
                .map(|f| format!("{f}: self.{f}.clone()"))
                .collect();
            format!(
                "fn clone(&self) -> {self_ty} {{ {type_name} {{ {} }} }}",
                inits.join(", ")
            )
        }
        "Default" => {
            let inits: Vec<String> = fields
                .iter()
                .map(|f| format!("{f}: Default::default()"))
                .collect();
            format!(
                "fn default() -> {self_ty} {{ {type_name} {{ {} }} }}",
                inits.join(", ")
            )
        }
        "Free" => {
            let bindings = fields
                .iter()
                .map(|f| format!("{f},"))
                .collect::<Vec<_>>()
                .join(" ");
            let frees = s
                .fields
                .iter()
                .rev()
                .map(|f| format!("{}.free();", f.name.name))
                .collect::<Vec<_>>()
                .join(" ");
            format!(
                "fn free(self: own Self) -> () {{ let {type_name} {{ {bindings} }} = self; {frees} }}"
            )
        }
        "Eq" => {
            let pairs: Vec<(String, String)> = fields
                .iter()
                .map(|f| (format!("self.{f}"), format!("&other.{f}")))
                .collect();
            format!(
                "fn eq(&self, other: &{self_ty}) -> bool {{ {} }}",
                chain_eq(&pairs)
            )
        }
        "Ord" => {
            let pairs: Vec<(String, String)> = fields
                .iter()
                .map(|f| (format!("self.{f}"), format!("&other.{f}")))
                .collect();
            format!(
                "fn cmp(&self, other: &{self_ty}) -> Ordering {{ {} }}",
                chain_cmp(&pairs)
            )
        }
        _ => String::new(),
    }
}

fn enum_body(trait_name: &str, type_name: &str, self_ty: &str, e: &EnumDecl) -> String {
    // Payload binding names per variant: `a0, a1` for `self`, `b0, b1` for `other`.
    let names = |prefix: &str, n: usize| -> Vec<String> {
        (0..n).map(|k| format!("{prefix}{k}")).collect()
    };
    let wild = |n: usize| -> Vec<String> { vec!["_".to_string(); n] };
    let vpath = |v: &VariantDecl| format!("{type_name}::{}", v.name.name);
    match trait_name {
        "Default" => {
            let variant = e
                .variants
                .iter()
                .find(|v| {
                    v.attrs
                        .iter()
                        .any(|a| matches!(a, Attr::Plain { name, .. } if name.name == "default"))
                })
                .expect("validated default variant");
            format!("fn default() -> {self_ty} {{ {} }}", vpath(variant))
        }
        "Free" => {
            let arms: Vec<String> = e
                .variants
                .iter()
                .map(|v| {
                    let count = v.payload_types().len();
                    let names = names("a", count);
                    let frees = names
                        .iter()
                        .rev()
                        .map(|name| format!("{name}.free();"))
                        .collect::<Vec<_>>()
                        .join(" ");
                    format!("{} => {{ {frees} }},", variant_pat(&vpath(v), &names))
                })
                .collect();
            format!(
                "fn free(self: own Self) -> () {{ match self {{ {} }} }}",
                arms.join(" ")
            )
        }
        "Clone" => {
            let arms: Vec<String> = e
                .variants
                .iter()
                .map(|v| {
                    let a = names("a", v.payload_types().len());
                    let built: Vec<String> = a.iter().map(|x| format!("{x}.clone()")).collect();
                    let rhs = if a.is_empty() {
                        vpath(v)
                    } else {
                        format!("{}({})", vpath(v), built.join(", "))
                    };
                    format!("{} => {rhs},", variant_pat(&vpath(v), &a))
                })
                .collect();
            format!(
                "fn clone(&self) -> {self_ty} {{ match self {{ {} }} }}",
                arms.join(" ")
            )
        }
        "Eq" => {
            let mut arms = Vec::new();
            for v in &e.variants {
                let a = names("a", v.payload_types().len());
                let b = names("b", v.payload_types().len());
                let pairs: Vec<(String, String)> = a
                    .iter()
                    .cloned()
                    .zip(b.iter().map(|n| format!("&{n}")))
                    .collect();
                let inner_true = chain_eq(&pairs);
                let mut inner = vec![format!("{} => {inner_true},", variant_pat(&vpath(v), &b))];
                if e.variants.len() > 1 {
                    inner.push("_ => false,".into());
                }
                arms.push(format!(
                    "{} => match other {{ {} }},",
                    variant_pat(&vpath(v), &a),
                    inner.join(" ")
                ));
            }
            format!(
                "fn eq(&self, other: &{self_ty}) -> bool {{ match self {{ {} }} }}",
                arms.join(" ")
            )
        }
        "Ord" => {
            let mut arms = Vec::new();
            for (i, v) in e.variants.iter().enumerate() {
                let a = names("a", v.payload_types().len());
                let mut inner = Vec::new();
                for (j, w) in e.variants.iter().enumerate() {
                    let b_names = names("b", w.payload_types().len());
                    let rhs = if i == j {
                        let pairs: Vec<(String, String)> = a
                            .iter()
                            .cloned()
                            .zip(b_names.iter().map(|n| format!("&{n}")))
                            .collect();
                        chain_cmp(&pairs)
                    } else if j > i {
                        "Ordering::Less".into()
                    } else {
                        "Ordering::Greater".into()
                    };
                    let pat = if i == j {
                        variant_pat(&vpath(w), &b_names)
                    } else {
                        variant_pat(&vpath(w), &wild(w.payload_types().len()))
                    };
                    inner.push(format!("{pat} => {rhs},"));
                }
                arms.push(format!(
                    "{} => match other {{ {} }},",
                    variant_pat(&vpath(v), &a),
                    inner.join(" ")
                ));
            }
            format!(
                "fn cmp(&self, other: &{self_ty}) -> Ordering {{ match self {{ {} }} }}",
                arms.join(" ")
            )
        }
        _ => String::new(),
    }
}
