//! `#[derive(...)]` synthesis (SPEC §12.2).
//!
//! The generator is untrusted. It writes each derived impl as source text,
//! parses it with collapsed spans, and returns ordinary `impl` items to the
//! pipeline, so every derived body is re-checked like hand-written code
//! (trait resolution, linearity, effects, costs). This module only validates
//! the closed derive family (`E2008`) and produces the bodies.
//!
//! All nine names of the closed set have a generator: `Clone`, `Eq`, `Ord`,
//! `Free` and `Default` write fieldwise source, while `Debug`, `Hash`,
//! `Serialize` and `Deserialize` hand a typed traversal schema to the runtime
//! builtin (the schema is built here, executed by the VM/LLVM runtime). An
//! option from the second closed attribute (`#[ser(...)]`, `#[dbg(...)]`) is
//! validated here and never left inert; a schema that cannot be built is
//! `E2008/DERIVE_NOT_IMPLEMENTED` rather than a silently skipped name.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::*;
use lattice_ast::Span;
use std::collections::{BTreeMap, BTreeSet};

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

/// Expand every `#[derive]` in `items` (recursing into inline modules),
/// appending the generated impls directly after their type definition.
pub fn expand_derives(items: &[Item], diags: &mut Vec<Diagnostic>) -> Vec<Item> {
    let mut schemas = crate::derive_schema::SchemaBuilder::new(items);
    expand_derives_with_schemas(items, diags, &mut schemas)
}

/// The derive names attached to one declaration, without producing diagnostics.
pub fn derived_trait_names(item: &Item) -> Vec<String> {
    derive_names(item, &mut Vec::new())
}

/// Count successfully requested derived impls per trait.  This deliberately
/// uses the surface declarations (including macro-expanded ones), not Core
/// opcode names: a generated impl and its traversal are one source item.
pub fn derived_impl_counts(items: &[Item]) -> BTreeMap<String, usize> {
    fn visit(items: &[Item], counts: &mut BTreeMap<String, usize>) {
        for item in items {
            if let ItemKind::Mod(module) = &item.kind {
                if let Some(inner) = &module.items {
                    visit(inner, counts);
                }
            }
            if !matches!(item.kind, ItemKind::Struct(_) | ItemKind::Enum(_)) {
                continue;
            }
            let mut ignored = Vec::new();
            for name in derive_names(item, &mut ignored) {
                if DERIVE_NAMES.contains(&name.as_str()) {
                    *counts.entry(name).or_insert(0) += 1;
                }
            }
        }
    }
    let mut counts = BTreeMap::new();
    visit(items, &mut counts);
    counts
}

fn expand_derives_with_schemas(
    items: &[Item],
    diags: &mut Vec<Diagnostic>,
    schemas: &mut crate::derive_schema::SchemaBuilder,
) -> Vec<Item> {
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        check_nested_placement(item, diags);
        if let ItemKind::Mod(m) = &item.kind {
            if let Some(inner) = &m.items {
                check_placement(item, diags);
                let mut m2 = m.clone();
                m2.items = Some(expand_derives_with_schemas(inner, diags, schemas));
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
                let names = derive_names(item, diags);
                validate_nested_attributes(item, &names, diags);
                for name in names {
                    if let Some(imp) = derive_one(item, &name, diags, schemas) {
                        out.push(imp);
                    }
                }
            }
            _ => check_placement(item, diags),
        }
    }
    out
}

/// The one text for a non-skipped `Secret` field reached by a data-model
/// generator. The declaration site and the instantiated call site both check
/// this fact; one wording (and one span) makes the second report an identical
/// diagnostic, which the pipeline collapses instead of stating the same
/// problem twice in different words.
fn secret_traversal_diagnostic(trait_name: &str, span: Span) -> Diagnostic {
    e2008(
        span,
        "DERIVE_SECRET_FIELD",
        format!(
            "`{trait_name}` reaches a non-skipped Secret field; declassify explicitly or use #[ser(skip)] (SPEC §12.2)"
        ),
    )
}

fn e2008(span: Span, sub: &'static str, msg: String) -> Diagnostic {
    Diagnostic::new(ErrorCode::Derive, span, msg).with_subcode(sub)
}

/// Placement of the derive family on attributes which have no derive-family
/// meaning at all.
fn check_attrs_placement(attrs: &[Attr], diags: &mut Vec<Diagnostic>) {
    for a in attrs {
        if let Attr::Plain { name, span, .. } = a {
            if matches!(name.name.as_str(), "derive" | "ser" | "dbg" | "default") {
                diags.push(e2008(
                    *span,
                    "DERIVE_PLACEMENT",
                    format!(
                        "`#[{}]` is not legal at this position (SPEC §12.2)",
                        name.name
                    ),
                ));
            }
        }
    }
}

/// Placement of the derive family on items other than `struct`/`enum`.
fn check_placement(item: &Item, diags: &mut Vec<Diagnostic>) {
    check_attrs_placement(&item.attrs, diags);
}

fn check_params_placement(params: &[Param], diags: &mut Vec<Diagnostic>) {
    for param in params {
        check_attrs_placement(&param.attrs, diags);
    }
}

fn check_fn_params_placement(function: &FnDecl, diags: &mut Vec<Diagnostic>) {
    check_params_placement(&function.params, diags);
    check_params_placement(&function.state, diags);
}

/// Attributes on parameters and nested callable items are not visited by the
/// struct/enum derive generator.  They must nevertheless be rejected rather
/// than surviving as inert attributes.
fn check_nested_placement(item: &Item, diags: &mut Vec<Diagnostic>) {
    match &item.kind {
        ItemKind::Fn(function) => check_fn_params_placement(function, diags),
        ItemKind::Lemma(lemma) => check_params_placement(&lemma.params, diags),
        ItemKind::Trait(trait_decl) => {
            for trait_item in &trait_decl.items {
                match trait_item {
                    TraitItem::Fn(signature) => check_params_placement(&signature.params, diags),
                    TraitItem::Lemma(lemma) => check_params_placement(&lemma.params, diags),
                    TraitItem::AssocType { .. } | TraitItem::Const(_) => {}
                }
            }
        }
        ItemKind::Impl(impl_decl) => {
            for impl_item in &impl_decl.items {
                if let ImplItem::Fn(function) = impl_item {
                    check_fn_params_placement(function, diags);
                }
            }
        }
        ItemKind::Extern(extern_block) => {
            for function in &extern_block.items {
                check_attrs_placement(&function.attrs, diags);
                check_params_placement(&function.params, diags);
            }
        }
        _ => {}
    }
}

/// Validate the closed derive attribute family at type, field and variant
/// positions.
///
/// Every option in the closed set has its generator (D-34), so the rules here
/// are about placement and vocabulary: an unknown option is `SER_OPTION_UNKNOWN`,
/// an option without its deriving trait, or a field-only option on a variant, is
/// `E2008`. No option is ever an inert attribute.
/// Type-level `rename_all`/`rename_all_fields` are the documented exceptions to
/// the field/variant-only rule; they must not be misreported as a placement
/// error.
fn validate_nested_attributes(item: &Item, derives: &[String], diags: &mut Vec<Diagnostic>) {
    let ser_requested = derives
        .iter()
        .any(|name| matches!(name.as_str(), "Serialize" | "Deserialize"));
    let debug_requested = derives.iter().any(|name| name == "Debug");
    let default_requested = derives.iter().any(|name| name == "Default");
    let rename_case = |value: &AttrValue| {
        matches!(
            value,
            AttrValue::Str(s)
                if matches!(s.as_str(), "snake_case" | "camelCase" | "PascalCase")
        )
    };

    // `rename_all` and `rename_all_fields` are the type-level exceptions to
    // the field/variant-only rule in §12.2.  Other `ser` options on a type are
    // placement errors; unknown options retain their specific subcode.
    let mut valid_type_ser = false;
    for attr in &item.attrs {
        let Attr::Plain { name, args, span } = attr else {
            continue;
        };
        match name.name.as_str() {
            "default" | "dbg" => {
                diags.push(e2008(
                    *span,
                    "DERIVE_PLACEMENT",
                    format!(
                        "`#[{}]` is not a type-level attribute (SPEC §12.2)",
                        name.name
                    ),
                ));
            }
            "ser" => {
                let mut valid = !args.is_empty();
                if args.is_empty() {
                    diags.push(e2008(
                        *span,
                        "SER_OPTION_UNKNOWN",
                        "`#[ser]` requires at least one option".into(),
                    ));
                }
                for arg in args {
                    let option = match arg {
                        AttrArg::Flag(id) | AttrArg::NameValue(id, _) => id.name.as_str(),
                        AttrArg::Lit(_) => "<literal>",
                    };
                    let valid_type_option = match arg {
                        AttrArg::NameValue(id, value)
                            if id.name == "rename_all" && rename_case(value) =>
                        {
                            true
                        }
                        AttrArg::NameValue(id, value)
                            if id.name == "rename_all_fields"
                                && matches!(item.kind, ItemKind::Enum(_))
                                && rename_case(value) =>
                        {
                            true
                        }
                        _ => false,
                    };
                    if valid_type_option {
                        valid_type_ser = true;
                        continue;
                    }
                    valid = false;
                    if matches!(option, "skip" | "default" | "rename" | "transparent")
                        || (option == "rename_all_fields"
                            && !matches!(item.kind, ItemKind::Enum(_)))
                    {
                        diags.push(e2008(
                            *span,
                            "DERIVE_PLACEMENT",
                            format!("`#[ser({option})]` is not a type-level option (SPEC §12.2)"),
                        ));
                    } else {
                        diags.push(e2008(
                            name.span,
                            "SER_OPTION_UNKNOWN",
                            format!(
                                "unknown or invalid type-level `#[ser]` option `{option}` (SPEC §12.2)"
                            ),
                        ));
                    }
                }
                if valid && valid_type_ser && !ser_requested {
                    diags.push(e2008(
                        *span,
                        "DERIVE_OPTION_WITHOUT_DERIVE",
                        "type-level `#[ser]` requires `#[derive(Serialize)]` or `#[derive(Deserialize)]`"
                            .into(),
                    ));
                }
            }
            _ => {}
        }
    }

    let validate = |attrs: &[Attr],
                    is_variant: bool,
                    field_count: usize,
                    diags: &mut Vec<Diagnostic>| {
        let mut default_markers = 0usize;
        for attr in attrs {
            let Attr::Plain { name, args, span } = attr else {
                continue;
            };
            match name.name.as_str() {
                "derive" => {
                    diags.push(e2008(
                        *span,
                        "DERIVE_PLACEMENT",
                        "`#[derive]` is only legal on struct/enum definitions".into(),
                    ));
                }
                "default" => {
                    default_markers += 1;
                    if default_markers > 1 {
                        diags.push(e2008(
                            *span,
                            "DERIVE_DUPLICATE",
                            "`#[default]` is repeated on the same field or variant".into(),
                        ));
                    }
                    if !is_variant || !args.is_empty() || !default_requested {
                        diags.push(e2008(
                            *span,
                            "DERIVE_PLACEMENT",
                            "`#[default]` is only a bare enum-variant marker for `#[derive(Default)]`".into(),
                        ));
                    }
                }
                "ser" | "dbg" => {
                    let is_ser = name.name == "ser";
                    let mut valid = !args.is_empty();
                    if args.is_empty() {
                        diags.push(e2008(
                            *span,
                            "SER_OPTION_UNKNOWN",
                            format!("`#[{}]` requires at least one option", name.name),
                        ));
                    }
                    for arg in args {
                        let allowed = match arg {
                            AttrArg::Flag(id) if is_ser => {
                                matches!(id.name.as_str(), "skip" | "default" | "transparent")
                            }
                            AttrArg::Flag(id) => matches!(id.name.as_str(), "skip" | "redacted"),
                            AttrArg::NameValue(id, AttrValue::Str(_)) => {
                                is_ser && id.name == "rename"
                            }
                            _ => false,
                        };
                        if !allowed {
                            valid = false;
                            let option = match arg {
                                AttrArg::Flag(id) | AttrArg::NameValue(id, _) => id.name.as_str(),
                                AttrArg::Lit(_) => "<literal>",
                            };
                            diags.push(e2008(
                                name.span,
                                "SER_OPTION_UNKNOWN",
                                format!(
                                    "unknown `#[{}]` option `{option}` (SPEC §12.2)",
                                    name.name
                                ),
                            ));
                            continue;
                        }
                        if is_ser
                            && matches!(arg, AttrArg::Flag(id) if id.name == "transparent")
                            && field_count != 1
                        {
                            valid = false;
                            diags.push(e2008(
                                name.span,
                                "TRANSPARENT_ARITY",
                                "`#[ser(transparent)]` requires exactly one field".into(),
                            ));
                            continue;
                        }
                        // `skip`, `rename` and `transparent` are field *and*
                        // variant options (§12.2).  `dbg` describes how a field
                        // is rendered, and `ser(default)` fills a missing field,
                        // so neither has a meaning on a variant: they are
                        // rejected instead of being stored and ignored.
                        let misplaced = if is_variant && !is_ser {
                            Some(
                                "`#[dbg(...)]` is a field option: Debug renders a value, so \
                                 `skip`/`redacted` name fields (SPEC §12.2)"
                                    .to_string(),
                            )
                        } else if is_variant
                            && matches!(arg, AttrArg::Flag(id) if id.name == "default")
                        {
                            Some(
                                "`#[ser(default)]` is a field option; an enum's default variant \
                                 is marked `#[default]` (SPEC §12.2)"
                                    .to_string(),
                            )
                        } else {
                            None
                        };
                        if let Some(message) = misplaced {
                            valid = false;
                            diags.push(e2008(name.span, "DERIVE_PLACEMENT", message));
                        }
                    }
                    if !valid {
                        continue;
                    }
                    let requested = if is_ser {
                        ser_requested
                    } else {
                        debug_requested
                    };
                    if !requested {
                        diags.push(e2008(
                            *span,
                            "DERIVE_OPTION_WITHOUT_DERIVE",
                            format!(
                                "`#[{}]` requires `#[derive({})]`",
                                name.name,
                                if is_ser {
                                    "Serialize/Deserialize"
                                } else {
                                    "Debug"
                                }
                            ),
                        ));
                    }
                }
                _ => {}
            }
        }
    };

    match &item.kind {
        ItemKind::Struct(s) => {
            for field in &s.fields {
                validate(&field.attrs, false, s.fields.len(), diags);
            }
        }
        ItemKind::Enum(e) => {
            for variant in &e.variants {
                let field_count = if variant.named {
                    variant.fields.len()
                } else {
                    variant.payload.len()
                };
                validate(&variant.attrs, true, field_count, diags);
                for field in &variant.fields {
                    validate(&field.attrs, false, field_count, diags);
                }
            }
        }
        _ => {}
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
        if name.name != "derive" {
            continue;
        }
        if args.is_empty() {
            diags.push(e2008(
                *span,
                "DERIVE_UNKNOWN",
                "`#[derive(...)]` requires at least one derive name".into(),
            ));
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
/// Types whose trait bounds are needed by one derived operation.  Serialization
/// options affect only the traversal that consumes the field; they do not
/// remove a field from `Clone`, `Free`, `Eq`, `Ord`, `Hash`, or `Default`.
fn derive_field_types(item: &Item, trait_name: &str) -> Vec<Type> {
    let included = |attrs: &[Attr]| {
        let ser_skip = has_flag(attrs, "ser", "skip");
        let dbg_omit = has_flag(attrs, "dbg", "skip") || has_flag(attrs, "dbg", "redacted");
        match trait_name {
            "Serialize" | "Deserialize" => !ser_skip,
            "Debug" => !dbg_omit,
            _ => true,
        }
    };
    match &item.kind {
        ItemKind::Struct(s) => s
            .fields
            .iter()
            .filter(|field| included(&field.attrs))
            .map(|field| field.ty.clone())
            .collect(),
        ItemKind::Enum(e) => e
            .variants
            .iter()
            .filter(|variant| included(&variant.attrs))
            .flat_map(|variant| {
                if variant.named {
                    variant
                        .fields
                        .iter()
                        .filter(|field| included(&field.attrs))
                        .map(|field| field.ty.clone())
                        .collect::<Vec<_>>()
                } else {
                    variant.payload.clone()
                }
            })
            .collect(),
        _ => Vec::new(),
    }
}

fn has_flag(attrs: &[Attr], attribute: &str, option: &str) -> bool {
    attrs.iter().any(|attr| {
        matches!(attr, Attr::Plain { name, args, .. } if name.name == attribute
            && args.iter().any(|arg| matches!(arg, AttrArg::Flag(id) if id.name == option)))
    })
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
        TypeKind::Some(bound) | TypeKind::Any(bound) => {
            bound.path.segments.iter().any(|s| pred(&s.name))
                || bound.args.iter().any(|a| match a {
                    lattice_ast::surface::TypeArg::Type(t) => any_path(t, pred),
                    _ => false,
                })
                || bound.fn_sugar.as_ref().is_some_and(|(args, ret)| {
                    args.iter().any(|t| any_path(t, pred))
                        || ret.as_ref().is_some_and(|t| any_path(t, pred))
                })
        }
        TypeKind::Unit | TypeKind::Never => false,
    }
}

fn derive_one(
    item: &Item,
    name: &str,
    diags: &mut Vec<Diagnostic>,
    schemas: &mut crate::derive_schema::SchemaBuilder,
) -> Option<Item> {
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
    let runtime_derive = matches!(name, "Debug" | "Hash" | "Serialize" | "Deserialize");
    let schema_hex = if runtime_derive {
        match schemas.for_item(item) {
            Some(schema) => lattice_ast::derive::hex_encode(&schema.encode()),
            None => {
                diags.push(e2008(
                    item.span,
                    "DERIVE_NOT_IMPLEMENTED",
                    format!("could not construct a typed traversal schema for `{name}`"),
                ));
                return None;
            }
        }
    } else {
        String::new()
    };
    let body = if runtime_derive {
        runtime_body(name, &self_ty, &schema_hex)
    } else {
        match &item.kind {
            ItemKind::Struct(s) => struct_body(name, &type_name, &self_ty, s),
            ItemKind::Enum(e) => enum_body(name, &type_name, &self_ty, e),
            _ => return None,
        }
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
                let occurs = derive_field_types(item, trait_name)
                    .iter()
                    .any(|t| any_path(t, &|n: &str| n == id.name));
                let mut bounds = bounds.clone();
                let mut required = Vec::new();
                if occurs {
                    required.push(trait_name);
                }
                if trait_name == "Deserialize"
                    && declaration_fields(item).iter().any(|field| {
                        (has_flag(&field.attrs, "ser", "default")
                            || has_flag(&field.attrs, "ser", "skip"))
                            && any_path(&field.ty, &|n: &str| n == id.name)
                    })
                {
                    required.push("Default");
                }
                for required_trait in required {
                    if !bounds.iter().any(|bound| {
                        bound.path.segments.last().map(|id| id.name.as_str())
                            == Some(required_trait)
                    }) {
                        bounds.push(Bound {
                            path: Path::new(vec![Ident::new(required_trait, span)], span),
                            args: Vec::new(),
                            fn_sugar: None,
                        });
                    }
                }
                args.push(TypeArg::Type(Type::path(Path::new(vec![id.clone()], span))));
                params.push(GenericParam::Type(id.clone(), bounds));
            }
            GenericParam::Const(id, ty) => {
                let expr = Expr::new(
                    ExprKind::Path {
                        path: Path::new(vec![id.clone()], span),
                        args: Vec::new(),
                    },
                    span,
                );
                args.push(TypeArg::Const(expr));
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

/// Does a derived schema reach a secret through a field that the format will
/// actually traverse?  Skipped fields and skipped variants are deliberately
/// not followed; this is the IFC distinction between serialization and Debug.
fn schema_contains_secret(
    schema: &lattice_ast::derive::DeriveSchema,
    id: u32,
    visiting: &mut BTreeSet<u32>,
) -> bool {
    if !visiting.insert(id) {
        return false;
    }
    let result = (|| {
        let Some(ty) = schema.types.get(id as usize) else {
            return false;
        };
        use lattice_ast::derive::DeriveType;
        match ty {
            DeriveType::Secret(_) => true,
            DeriveType::Ref(inner) | DeriveType::Option(inner) | DeriveType::Vec(inner) => {
                schema_contains_secret(schema, *inner, visiting)
            }
            DeriveType::Array { elem, .. } => schema_contains_secret(schema, *elem, visiting),
            DeriveType::Result(ok, err) => {
                schema_contains_secret(schema, *ok, visiting)
                    || schema_contains_secret(schema, *err, visiting)
            }
            DeriveType::Tuple(elements) => elements
                .iter()
                .any(|element| schema_contains_secret(schema, *element, visiting)),
            DeriveType::Struct(st) => st.fields.iter().any(|field| {
                field.flags & lattice_ast::derive::SER_SKIP == 0
                    && schema_contains_secret(schema, field.ty, visiting)
            }),
            DeriveType::Enum(en) => en.variants.iter().any(|variant| {
                variant.flags & lattice_ast::derive::SER_SKIP == 0
                    && variant.fields.iter().any(|field| {
                        field.flags & lattice_ast::derive::SER_SKIP == 0
                            && schema_contains_secret(schema, field.ty, visiting)
                    })
            }),
            _ => false,
        }
    })();
    visiting.remove(&id);
    result
}

/// Re-check the semantic obligations of derived declarations after the ordinary
/// type table (including generated impls) has been built.  Expansion emits the
/// items; this pass does not silently repair a missing field bound.
pub fn validate_derived_items(
    items: &[Item],
    table: &crate::types::TypeTable,
    diags: &mut Vec<Diagnostic>,
) {
    for item in items {
        if let ItemKind::Mod(module) = &item.kind {
            if let Some(inner) = &module.items {
                validate_derived_items(inner, table, diags);
            }
            continue;
        }
        if !matches!(item.kind, ItemKind::Struct(_) | ItemKind::Enum(_)) {
            continue;
        }
        let names = derive_names(item, &mut Vec::new());
        if names.is_empty() {
            continue;
        }
        let fields = declaration_fields(item);
        let (generics, type_name) = match &item.kind {
            ItemKind::Struct(s) => (&s.generics, s.name.name.clone()),
            ItemKind::Enum(e) => (&e.generics, e.name.name.clone()),
            _ => continue,
        };
        let derived_schema = table.derive_schemas.get(&type_name);
        for name in names {
            if matches!(name.as_str(), "Eq" | "Ord" | "Hash")
                && fields.iter().any(|field| {
                    type_has_fact(
                        &field.ty,
                        TypeFact::Float,
                        table,
                        &BTreeMap::new(),
                        &mut BTreeSet::new(),
                    )
                })
            {
                diags.push(e2008(
                    item.span,
                    "DERIVE_FLOAT_FIELD",
                    format!(
                        "`#[derive({name})]` on a type whose fields recursively contain f32/f64 (SPEC §12.2)"
                    ),
                ));
            }
            if matches!(name.as_str(), "Serialize" | "Deserialize")
                && derived_schema.is_some_and(|schema| {
                    schema_contains_secret(schema, schema.root, &mut BTreeSet::new())
                })
            {
                diags.push(secret_traversal_diagnostic(&name, item.span));
            }
            for field in &fields {
                let ser_skip = has_flag(&field.attrs, "ser", "skip");
                let needs_default = has_flag(&field.attrs, "ser", "default") || ser_skip;
                // A `Secret` field has no data-model impl by design (§12.2), so
                // "does not implement Serialize" is implied by — and noisier
                // than — the `DERIVE_SECRET_FIELD` finding above.
                let secret_field = type_has_fact(
                    &field.ty,
                    TypeFact::Secret,
                    table,
                    &BTreeMap::new(),
                    &mut BTreeSet::new(),
                );
                match name.as_str() {
                    "Serialize" => {
                        if ser_skip {
                            continue;
                        }
                        if !secret_field
                            && !has_trait_impl(
                                table,
                                &field.ty,
                                "Serialize",
                                generics,
                                &mut BTreeSet::new(),
                            )
                        {
                            diags.push(e2008(
                                field.span,
                                "DERIVE_NO_SERIALIZE",
                                format!(
                                    "field `{}` of type `{}` does not implement Serialize",
                                    field.name.name,
                                    crate::types::type_key(&field.ty)
                                ),
                            ));
                        }
                    }
                    "Deserialize" => {
                        if type_has_fact(
                            &field.ty,
                            TypeFact::Borrow,
                            table,
                            &BTreeMap::new(),
                            &mut BTreeSet::new(),
                        ) {
                            diags.push(e2008(
                                field.span,
                                "DERIVE_BORROWED_FIELD",
                                format!(
                                    "borrowed field `{}` cannot be deserialized by the owned v1 formats (SPEC §12.2)",
                                    field.name.name
                                ),
                            ));
                        }
                        if needs_default
                            && !has_trait_impl(
                                table,
                                &field.ty,
                                "Default",
                                generics,
                                &mut BTreeSet::new(),
                            )
                        {
                            diags.push(e2008(
                                field.span,
                                "DERIVE_SKIP_NO_DEFAULT",
                                format!(
                                    "skipped/default field `{}` requires Default (SPEC §12.2)",
                                    field.name.name
                                ),
                            ));
                        }
                        if table.is_linear(&field.ty)
                            && !has_trait_impl(
                                table,
                                &field.ty,
                                "Free",
                                generics,
                                &mut BTreeSet::new(),
                            )
                        {
                            diags.push(e2008(
                                field.span,
                                "DERIVE_NO_FREE",
                                format!(
                                    "linear field `{}` of type `{}` needs Free for reverse-order decode cleanup (SPEC §12.2)",
                                    field.name.name,
                                    crate::types::type_key(&field.ty)
                                ),
                            ));
                        }
                        if !ser_skip
                            && !secret_field
                            && !has_trait_impl(
                                table,
                                &field.ty,
                                "Deserialize",
                                generics,
                                &mut BTreeSet::new(),
                            )
                        {
                            diags.push(e2008(
                                field.span,
                                "DERIVE_NO_DESERIALIZE",
                                format!(
                                    "field `{}` of type `{}` does not implement Deserialize",
                                    field.name.name,
                                    crate::types::type_key(&field.ty)
                                ),
                            ));
                        }
                    }
                    "Debug" => {
                        let omitted = has_flag(&field.attrs, "dbg", "skip")
                            || has_flag(&field.attrs, "dbg", "redacted");
                        if !omitted
                            && !secret_field
                            && !has_trait_impl(
                                table,
                                &field.ty,
                                "Debug",
                                generics,
                                &mut BTreeSet::new(),
                            )
                        {
                            diags.push(e2008(
                                field.span,
                                "DERIVE_NO_DEBUG",
                                format!(
                                    "field `{}` of type `{}` does not implement Debug",
                                    field.name.name,
                                    crate::types::type_key(&field.ty)
                                ),
                            ));
                        }
                    }
                    "Hash"
                        if !secret_field
                            && !has_trait_impl(
                                table,
                                &field.ty,
                                "Hash",
                                generics,
                                &mut BTreeSet::new(),
                            ) =>
                    {
                        diags.push(e2008(
                            field.span,
                            "DERIVE_NO_HASH",
                            format!(
                                "field `{}` of type `{}` does not implement Hash",
                                field.name.name,
                                crate::types::type_key(&field.ty)
                            ),
                        ));
                    }
                    _ => {}
                }
            }
        }
    }
}

/// Validate facts that become known only after a generic derived operation is
/// instantiated.  Declaration-site validation intentionally leaves type
/// parameters open; this check sees the actual argument at the call.
pub fn instantiated_diagnostic(
    ty: &Type,
    ambient: &BTreeSet<String>,
    table: &crate::types::TypeTable,
    operation: &str,
    span: Span,
) -> Option<Diagnostic> {
    // `Eq`/`Ord` reject f32/f64 at the declaration, where a generic field is
    // still an open parameter. The same law therefore has to be enforced at the
    // concrete receiver of a derived `eq`/`cmp` call: an instance at `f64` would
    // otherwise produce an `Eq` that is not reflexive for NaN, and an `Ord` that
    // is not total. Clone has no such restriction.
    if matches!(operation, "eq" | "cmp") {
        let owner = crate::types::head_name(ty.strip_mode());
        let trait_name = if operation == "eq" { "Eq" } else { "Ord" };
        let derived = table.has_derived_impl(trait_name, ty, &[]);
        if derived
            && type_has_fact(
                ty.strip_mode(),
                TypeFact::Float,
                table,
                &BTreeMap::new(),
                &mut BTreeSet::new(),
            )
        {
            return Some(e2008(
                span,
                "DERIVE_FLOAT_FIELD",
                format!(
                    "derived `{operation}` for `{owner}` reaches an f32/f64 instance (SPEC §12.2)"
                ),
            ));
        }
        return None;
    }
    let deserialize = matches!(operation, "deserialize" | "from-json" | "from-bytes");
    if deserialize
        && type_has_fact(
            ty,
            TypeFact::Borrow,
            table,
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        )
    {
        return Some(e2008(
            span,
            "DERIVE_BORROWED_FIELD",
            "borrowed field cannot be deserialized by the owned v1 formats (SPEC §12.2)".into(),
        ));
    }
    if operation == "hash"
        && type_has_fact(
            ty,
            TypeFact::Float,
            table,
            &BTreeMap::new(),
            &mut BTreeSet::new(),
        )
    {
        return Some(e2008(
            span,
            "DERIVE_FLOAT_FIELD",
            "derived Hash excludes f32/f64 at any field depth (SPEC §12.2)".into(),
        ));
    }
    let trait_name = match operation {
        "debug" | "to-string" => "Debug",
        "hash" => "Hash",
        "serialize" | "to-json" | "to-bytes" => "Serialize",
        "deserialize" | "from-json" | "from-bytes" => "Deserialize",
        _ => return None,
    };
    let mut builder = crate::derive_schema::SchemaBuilder::new(&table.derive_declarations);
    let schema = builder.with_generics(ambient).for_type(ty)?;
    if matches!(trait_name, "Serialize" | "Deserialize")
        && schema_contains_secret(&schema, schema.root, &mut BTreeSet::new())
    {
        return Some(secret_traversal_diagnostic(trait_name, span));
    }
    if let Some(missing) = missing_schema_trait(
        &schema,
        schema.root,
        trait_name,
        table,
        &mut BTreeSet::new(),
    ) {
        let subcode = match trait_name {
            "Debug" => "DERIVE_NO_DEBUG",
            "Hash" => "DERIVE_NO_HASH",
            "Serialize" => "DERIVE_NO_SERIALIZE",
            _ => "DERIVE_NO_DESERIALIZE",
        };
        return Some(e2008(
            span,
            subcode,
            format!("derived `{operation}` requires `{trait_name}` for `{missing}` (SPEC §12.2)"),
        ));
    }
    None
}

/// Find the first closed type for which an operation's trait is not available.
/// Derived named types are walked fieldwise; a manual impl is a checked opaque
/// implementation and therefore stops the walk.
fn missing_schema_trait(
    schema: &lattice_ast::derive::DeriveSchema,
    id: u32,
    trait_name: &str,
    table: &crate::types::TypeTable,
    visiting: &mut BTreeSet<u32>,
) -> Option<String> {
    if !visiting.insert(id) {
        return None;
    }
    let result = (|| {
        use lattice_ast::derive::DeriveType;
        let node = schema.types.get(id as usize)?;
        // A derived implementation is generated item by item; the table records
        // it per (trait, type). A manual impl is a checked opaque implementation
        // and stops the walk.
        let generated = |name: &str| table.has_derived_impl_named(trait_name, name);
        match node {
            DeriveType::Ref(inner)
            | DeriveType::Option(inner)
            | DeriveType::Vec(inner)
            | DeriveType::Array { elem: inner, .. } => {
                missing_schema_trait(schema, *inner, trait_name, table, visiting)
            }
            DeriveType::Result(ok, err) => {
                missing_schema_trait(schema, *ok, trait_name, table, visiting)
                    .or_else(|| missing_schema_trait(schema, *err, trait_name, table, visiting))
            }
            DeriveType::Tuple(elements) => elements.iter().find_map(|element| {
                missing_schema_trait(schema, *element, trait_name, table, visiting)
            }),
            DeriveType::Struct(st) => {
                let name = st.name.as_str();
                if !generated(name) {
                    return (!named_schema_trait_available(table, name, trait_name))
                        .then(|| name.to_string());
                }
                st.fields
                    .iter()
                    .filter(|field| !schema_omitted(field.flags, trait_name))
                    .find_map(|field| {
                        missing_schema_trait(schema, field.ty, trait_name, table, visiting)
                    })
            }
            DeriveType::Enum(en) => {
                let name = en.name.as_str();
                if !generated(name) {
                    return (!named_schema_trait_available(table, name, trait_name))
                        .then(|| name.to_string());
                }
                en.variants
                    .iter()
                    .filter(|variant| !schema_omitted(variant.flags, trait_name))
                    .flat_map(|variant| variant.fields.iter())
                    .filter(|field| !schema_omitted(field.flags, trait_name))
                    .find_map(|field| {
                        missing_schema_trait(schema, field.ty, trait_name, table, visiting)
                    })
            }
            DeriveType::Secret(_) => (trait_name != "Debug").then(|| "Secret".to_string()),
            DeriveType::Float { .. } => (trait_name == "Hash").then(|| "float".to_string()),
            DeriveType::Generic(_) => None,
            DeriveType::Opaque(name) => {
                (!named_schema_trait_available(table, name, trait_name)).then(|| name.clone())
            }
            DeriveType::Unit
            | DeriveType::Bool
            | DeriveType::Char
            | DeriveType::Int { .. }
            | DeriveType::Str
            | DeriveType::String
            | DeriveType::Bytes => None,
        }
    })();
    visiting.remove(&id);
    result
}

/// A field, or a variant, the generator omits for `trait_name`: `#[ser(skip)]`
/// leaves the form, and for `Debug` a `#[dbg(skip)]`/`#[dbg(redacted)]` field is
/// neither read nor rendered.  Both omit the field's own trait obligation (`T`
/// there needs no `Serialize`/`Debug`).
fn schema_omitted(flags: u8, trait_name: &str) -> bool {
    match trait_name {
        "Serialize" | "Deserialize" => flags & lattice_ast::derive::SER_SKIP != 0,
        "Debug" => flags & (lattice_ast::derive::DBG_SKIP | lattice_ast::derive::DBG_REDACTED) != 0,
        _ => false,
    }
}

fn named_schema_trait_available(
    table: &crate::types::TypeTable,
    name: &str,
    trait_name: &str,
) -> bool {
    table
        .trait_impls
        .contains(&(trait_name.to_string(), name.to_string()))
        || matches!(name, "Duration" | "SockAddr" | "PathBuf")
}

fn declaration_fields(item: &Item) -> Vec<FieldDecl> {
    match &item.kind {
        ItemKind::Struct(s) => s.fields.clone(),
        ItemKind::Enum(e) => {
            let mut out = Vec::new();
            for variant in &e.variants {
                if variant.named {
                    out.extend(variant.fields.clone());
                } else {
                    for (index, ty) in variant.payload.iter().enumerate() {
                        out.push(FieldDecl {
                            attrs: variant.attrs.clone(),
                            vis: Vis::Private,
                            name: Ident::new(
                                format!("{}_{}", variant.name.name, index),
                                variant.span,
                            ),
                            ty: ty.clone(),
                            span: variant.span,
                        });
                    }
                }
            }
            out
        }
        _ => Vec::new(),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TypeFact {
    Borrow,
    Secret,
    Float,
}

/// Recursively inspect a type, substituting the actual arguments of named
/// aggregates.  The visited set is a recursion stack, not a global cache, so a
/// recursive declaration still has all of its other fields examined.
fn type_has_fact(
    ty: &Type,
    fact: TypeFact,
    table: &crate::types::TypeTable,
    env: &BTreeMap<String, TypeArg>,
    visiting: &mut BTreeSet<String>,
) -> bool {
    let ty = crate::types::substitute(ty, env);
    match &ty.kind {
        TypeKind::Borrow { .. } if fact == TypeFact::Borrow => true,
        TypeKind::Borrow { inner, .. } | TypeKind::Own(inner) | TypeKind::Slice(inner) => {
            type_has_fact(inner, fact, table, env, visiting)
        }
        TypeKind::Tuple(types) => types
            .iter()
            .any(|ty| type_has_fact(ty, fact, table, env, visiting)),
        TypeKind::Some(bound) | TypeKind::Any(bound) => {
            bound.args.iter().any(|a| match a {
                lattice_ast::surface::TypeArg::Type(t) => {
                    type_has_fact(t, fact, table, env, visiting)
                }
                _ => false,
            }) || bound.fn_sugar.as_ref().is_some_and(|(args, ret)| {
                args.iter()
                    .any(|t| type_has_fact(t, fact, table, env, visiting))
                    || ret
                        .as_ref()
                        .is_some_and(|t| type_has_fact(t, fact, table, env, visiting))
            })
        }
        TypeKind::Path { path, args } => {
            let name = path
                .segments
                .last()
                .map(|id| id.name.as_str())
                .unwrap_or("");
            if (fact == TypeFact::Secret && name == "Secret")
                || (fact == TypeFact::Float && matches!(name, "f32" | "f64"))
            {
                return true;
            }
            if let Some(alias) = table.aliases.get(name) {
                if type_has_fact(alias, fact, table, env, visiting) {
                    return true;
                }
            }
            if let Some(opaque) = table.opaque_types.get(name) {
                if type_has_fact(opaque, fact, table, env, visiting) {
                    return true;
                }
            }
            let (fields, generic_names) = if let Some(info) = table.struct_for_name(name, &[]) {
                (
                    info.fields
                        .iter()
                        .map(|(_, ty)| ty.clone())
                        .collect::<Vec<_>>(),
                    info.generic_arities.clone(),
                )
            } else if let Some(info) = table.enum_for_name(name, &[]) {
                let mut fields = info
                    .variants
                    .iter()
                    .flat_map(|(_, types)| types.clone())
                    .collect::<Vec<_>>();
                fields.extend(
                    info.variant_fields
                        .values()
                        .flatten()
                        .map(|(_, ty)| ty.clone())
                        .collect::<Vec<_>>(),
                );
                (fields, info.generics.clone())
            } else {
                (Vec::new(), Vec::new())
            };
            if !fields.is_empty() && visiting.insert(name.to_string()) {
                let child_env = generic_names
                    .iter()
                    .zip(args.iter())
                    .filter_map(|(name, arg)| match arg {
                        TypeArg::Type(_) => Some((name.clone(), arg.clone())),
                        _ => None,
                    })
                    .collect::<BTreeMap<_, _>>();
                let found = fields
                    .iter()
                    .any(|field| type_has_fact(field, fact, table, &child_env, visiting));
                visiting.remove(name);
                if found {
                    return true;
                }
            }
            args.iter().any(|arg| match arg {
                TypeArg::Type(ty) => type_has_fact(ty, fact, table, env, visiting),
                _ => false,
            })
        }
        TypeKind::Unit | TypeKind::Never => false,
    }
}

/// Whether a field type has the trait required by a generated traversal.  The
/// standard scalar/container impls are part of §12.2; nominal user types must
/// have an actual impl in the ordinary type table.
fn has_trait_impl(
    table: &crate::types::TypeTable,
    ty: &Type,
    trait_name: &str,
    generics: &Generics,
    visiting: &mut BTreeSet<String>,
) -> bool {
    let ty = ty.strip_mode();
    let TypeKind::Path { path, args } = &ty.kind else {
        return match &ty.kind {
            TypeKind::Tuple(types) => types
                .iter()
                .all(|ty| has_trait_impl(table, ty, trait_name, generics, visiting)),
            TypeKind::Unit => true,
            TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } | TypeKind::Slice(inner) => {
                has_trait_impl(table, inner, trait_name, generics, visiting)
            }
            _ => false,
        };
    };
    let name = path
        .segments
        .last()
        .map(|id| id.name.as_str())
        .unwrap_or("");
    // A generic field's obligation is attached to the generated impl header.
    // The declaration itself does not know the eventual argument, so accepting
    // it here is not a fabricated implementation; instantiation/checking still
    // has to satisfy the bound.
    if path.segments.len() == 1 && generics.params.iter().any(|param| param.name() == name) {
        return true;
    }
    if table
        .trait_impls
        .contains(&(trait_name.to_string(), name.to_string()))
    {
        return true;
    }
    if let Some(param) = generics.params.iter().find(|param| param.name() == name) {
        if trait_name == "Clone" && param_bounds_have(param, "Copy") {
            return true;
        }
        return param_bounds_have(param, trait_name);
    }
    if !visiting.insert(name.to_string()) {
        return false;
    }
    let result = match name {
        "Secret" => trait_name == "Debug" || trait_name == "Free",
        "bool" | "char" | "str" | "String" | "StringBuf" | "ByteBuf" | "Bytes" | "Ptr" | "u8"
        | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" | "f16"
        | "bf16" | "f32" | "f64" => trait_name != "Default" || name != "str",
        "Option" => {
            if trait_name == "Default" {
                true
            } else {
                type_arg_has_trait(table, args.first(), trait_name, generics, visiting)
            }
        }
        "Result" => {
            trait_name != "Default"
                && type_arg_has_trait(table, args.first(), trait_name, generics, visiting)
                && type_arg_has_trait(table, args.get(1), trait_name, generics, visiting)
        }
        "Vec" | "DynVec" => {
            if trait_name == "Default" || trait_name == "Free" && args.is_empty() {
                true
            } else {
                type_arg_has_trait(table, args.first(), trait_name, generics, visiting)
            }
        }
        "Arr" => {
            if trait_name == "Free" && table.holds(ty, "Copy") {
                true
            } else {
                type_arg_has_trait(table, args.first(), trait_name, generics, visiting)
            }
        }
        "Box" => type_arg_has_trait(table, args.first(), trait_name, generics, visiting),
        "Duration" | "SockAddr" | "PathBuf" => true,
        _ => {
            (trait_name == "Clone" && table.holds(ty, "Copy"))
                || (trait_name == "Free" && !table.is_linear(ty))
        }
    };
    visiting.remove(name);
    result
}

fn type_arg_has_trait(
    table: &crate::types::TypeTable,
    arg: Option<&TypeArg>,
    trait_name: &str,
    generics: &Generics,
    visiting: &mut BTreeSet<String>,
) -> bool {
    match arg {
        Some(TypeArg::Type(ty)) => has_trait_impl(table, ty, trait_name, generics, visiting),
        _ => false,
    }
}

fn param_bounds_have(param: &GenericParam, trait_name: &str) -> bool {
    let GenericParam::Type(_, bounds) = param else {
        return false;
    };
    bounds
        .iter()
        .any(|bound| bound.path.segments.last().map(|id| id.name.as_str()) == Some(trait_name))
}

/// Bodies for the traversal derives use a private, typed-call builtin. The
/// schema is data carried by the call; it is not a stringly runtime dispatch
/// or a fabricated value. The normal function return checking supplies the
/// result type, including an associated `F::Error` after instantiation.
fn runtime_body(trait_name: &str, self_ty: &str, schema_hex: &str) -> String {
    match trait_name {
        "Debug" => format!(
            "fn fmt_debug(&self, out: &mut Formatter) -> Result[(), FmtErr] {{ __lat_derive_debug(self, out, \"{schema_hex}\") }}"
        ),
        // `hash` returns `()`: the builtin's unit result is discarded with a
        // statement, otherwise the generated region would be lowered as
        // returning one value where the signature requires none.
        "Hash" => format!(
            "fn hash[H: Hasher](&self, state: &mut H) {{ __lat_derive_hash(self, state, \"{schema_hex}\"); }}"
        ),
        "Serialize" => format!(
            "fn serialize[F: Serializer](&self, out: &mut F) -> Result[(), F::Error] {{ __lat_derive_serialize(self, out, \"{schema_hex}\") }}"
        ),
        "Deserialize" => format!(
            "fn deserialize[F: Deserializer](src: &mut F) -> Result[own {self_ty}, F::Error] {{ __lat_derive_deserialize(src, \"{schema_hex}\") }}"
        ),
        _ => String::new(),
    }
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
