//! `field` expansion (`docs/SIMULATION.md` §4.1).
//!
//! A `field` declaration names a population of cells with one storage
//! column per entry. Expansion turns it into an ordinary struct whose
//! fields are `Arr[T, N]` columns — struct-of-arrays by construction, so
//! the layout a simulation engine wants (cache-linear scans, no pointer
//! chasing between cells) is what the program *is*, not what a runtime
//! reconstructs. The edge policy and neighbourhood radius do not survive
//! in the struct; they are recorded in [`crate::types::FieldInfo`] for
//! the `step` lowering (§4.3), keyed by the struct's qualified name.
//!
//! The generated struct is an ordinary item: it is re-checked like
//! hand-written code (like `#[derive]` synthesis, §12.2), so a field
//! type a column cannot have is the checker's error, not this pass's.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::*;
use lattice_ast::Span;
use std::collections::BTreeSet;

fn e_type(span: Span, sub: &'static str, msg: String) -> Diagnostic {
    Diagnostic::new(ErrorCode::Type, span, msg).with_subcode(sub)
}

fn qualified(module: &[String], name: &str) -> String {
    if module.is_empty() {
        name.to_string()
    } else {
        format!("{}::{name}", module.join("::"))
    }
}

/// Expand every `field` in `items` (recursing into inline modules),
/// replacing each with its generated struct and recording the
/// [`crate::types::FieldInfo`] under its qualified name.
pub fn expand_fields(
    items: &[Item],
    module: &mut Vec<String>,
    diags: &mut Vec<Diagnostic>,
    infos: &mut Vec<(String, crate::types::FieldInfo)>,
) -> Vec<Item> {
    let mut out = Vec::with_capacity(items.len());
    for item in items {
        if let ItemKind::Mod(m) = &item.kind {
            if let Some(inner) = &m.items {
                module.push(m.name.name.clone());
                let expanded = expand_fields(inner, module, diags, infos);
                module.pop();
                let mut m2 = m.clone();
                m2.items = Some(expanded);
                out.push(Item {
                    kind: ItemKind::Mod(m2),
                    ..item.clone()
                });
                continue;
            }
        }
        if let ItemKind::Field(fd) = &item.kind {
            out.push(expand_one(item, fd, module, diags, infos));
        } else {
            out.push(item.clone());
        }
    }
    out
}

fn expand_one(
    item: &Item,
    fd: &FieldDeclItem,
    module: &[String],
    diags: &mut Vec<Diagnostic>,
    infos: &mut Vec<(String, crate::types::FieldInfo)>,
) -> Item {
    let span = fd.span;
    // The size parameter: the one `const` generic. A field without a
    // declared size has no fixed population, and two size parameters
    // would make the column length ambiguous — both are refused here
    // rather than guessed.
    let mut size_params: Vec<&Ident> = fd
        .generics
        .params
        .iter()
        .filter_map(|p| match p {
            GenericParam::Const(id, _) => Some(id),
            _ => None,
        })
        .collect();
    let size = if size_params.len() == 1 {
        size_params.pop().unwrap().clone()
    } else {
        diags.push(e_type(
            span,
            "FIELD_SIZE_PARAM",
            format!(
                "`field {}` needs exactly one const size parameter (`[const N: u64]`); \
                 a field's population is fixed by its type",
                fd.name.name
            ),
        ));
        Ident::new("N", span)
    };

    if fd.columns.is_empty() {
        diags.push(e_type(
            span,
            "FIELD_NO_COLUMNS",
            format!("`field {}` declares no columns", fd.name.name),
        ));
    }
    let mut seen: BTreeSet<&str> = BTreeSet::new();
    for col in &fd.columns {
        if !seen.insert(col.name.name.as_str()) {
            diags.push(e_type(
                col.span,
                "FIELD_DUP_COLUMN",
                format!(
                    "column `{}` is declared twice in `field {}`",
                    col.name.name, fd.name.name
                ),
            ));
        }
    }
    if let FieldEdge::Fixed(v) = &fd.edge {
        if !matches!(v.kind, ExprKind::Lit(_)) {
            diags.push(e_type(
                v.span,
                "FIELD_FIXED_NOT_LITERAL",
                "`edge: Fixed(value)` takes a literal in v1; the boundary \
                 value is a declared constant of the model, not a computation"
                    .to_string(),
            ));
        }
    }

    infos.push((
        qualified(module, &fd.name.name),
        crate::types::FieldInfo {
            size_param: size.name.clone(),
            columns: fd.columns.iter().map(|c| c.name.name.clone()).collect(),
            edge: Some(fd.edge.clone()),
            radius: fd.radius,
        },
    ));

    let fields: Vec<FieldDecl> = fd
        .columns
        .iter()
        .map(|col| FieldDecl {
            attrs: col.attrs.clone(),
            vis: col.vis,
            name: col.name.clone(),
            ty: arr_column_type(&col.ty, &size, col.span),
            span: col.span,
        })
        .collect();
    Item {
        kind: ItemKind::Struct(StructDecl {
            name: fd.name.clone(),
            generics: fd.generics.clone(),
            fields,
        }),
        ..item.clone()
    }
}

/// `Arr[T, N]` for a column of element type `T` in a field of size `N`.
fn arr_column_type(elem: &Type, size: &Ident, span: Span) -> Type {
    let size_expr = Expr::new(
        ExprKind::Path {
            path: Path::new(vec![size.clone()], size.span),
            args: Vec::new(),
        },
        size.span,
    );
    Type::new(
        TypeKind::Path {
            path: Path::new(vec![Ident::new("Arr", span)], span),
            args: vec![TypeArg::Type(elem.clone()), TypeArg::Const(size_expr)],
        },
        span,
    )
}
