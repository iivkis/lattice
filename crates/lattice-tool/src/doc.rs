//! `lat doc` (§13): the documentation a module already carries, extracted.
//!
//! A doc comment is the `///` block immediately above an item. The tool does not
//! invent prose: an undocumented public item is listed as undocumented, because a
//! generated "documentation" that says nothing is worse than an empty section.

use crate::json::{json_array, json_object, Json};
use lattice_ast::surface::{Item, ItemKind};

/// One documented item.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DocEntry {
    pub kind: String,
    pub name: String,
    pub docs: Vec<String>,
    pub public: bool,
    /// The cost triple as the checker materialised it (§4.7): declared
    /// bounds as written and derived bounds (§3 COST-AUTO) as synthesised.
    /// Empty until `apply_core_cost` has run — `extract` alone sees only the
    /// surface clauses.
    pub cost: Vec<(String, String)>,
}

/// The surface-written cost of one item, before synthesis: the written
/// spelling of each declared dimension (`auto` stays `auto`).
fn surface_cost(item: &Item, src: &str) -> Vec<(String, String)> {
    let ItemKind::Fn(decl) = &item.kind else {
        return Vec::new();
    };
    decl.clauses
        .cost
        .iter()
        .map(|b| {
            let dim = match b.dim {
                lattice_ast::surface::CostDim::Time => "time",
                lattice_ast::surface::CostDim::Work => "work",
                lattice_ast::surface::CostDim::Mem => "mem",
                lattice_ast::surface::CostDim::Span => "span",
                lattice_ast::surface::CostDim::Model => "model",
            };
            let start = (b.expr.span.start as usize).min(src.len());
            let end = (b.expr.span.end as usize).min(src.len()).max(start);
            (dim.to_string(), src[start..end].trim().to_string())
        })
        .collect()
}

/// Replace each function entry's surface cost with the materialised one
/// from the lowered program: derived bounds appear alongside declared
/// ones, because after synthesis the two are the same claim (§4.7).
pub fn apply_core_cost(entries: &mut [DocEntry], funcs: &[lattice_ast::core::CoreFn]) {
    for e in entries.iter_mut() {
        if e.kind != "fn" {
            continue;
        }
        let mut hits = funcs
            .iter()
            .filter(|f| f.name.rsplit("::").next() == Some(e.name.as_str()));
        if let (Some(f), None) = (hits.next(), hits.next()) {
            if !f.cost.is_empty() {
                e.cost = f.cost.clone();
            }
        }
    }
}

fn kind_of(item: &Item) -> String {
    match &item.kind {
        ItemKind::Fn(_) => "fn".into(),
        ItemKind::Struct(_) => "struct".into(),
        ItemKind::Enum(_) => "enum".into(),
        ItemKind::Trait(_) => "trait".into(),
        ItemKind::Impl(_) => "impl".into(),
        ItemKind::Const(_) => "const".into(),
        ItemKind::TypeAlias(_) => "type".into(),
        ItemKind::Extern(_) => "extern".into(),
        ItemKind::Mod(_) => "mod".into(),
        ItemKind::Use(_) => "use".into(),
        ItemKind::Surface(_) => "surface".into(),
        ItemKind::Opaque(_) => "opaque".into(),
        ItemKind::Lemma(_) => "lemma".into(),
        ItemKind::SurfaceInvoke { .. } => "surface-invoke".into(),
    }
}

fn name_of(item: &Item) -> String {
    match &item.kind {
        ItemKind::Fn(f) => f.name.as_str().to_string(),
        ItemKind::Struct(s) => s.name.as_str().to_string(),
        ItemKind::Enum(e) => e.name.as_str().to_string(),
        ItemKind::Trait(t) => t.name.as_str().to_string(),
        ItemKind::Impl(_) => "<impl>".into(),
        ItemKind::Const(c) => c.name.as_str().to_string(),
        ItemKind::TypeAlias(t) => t.name.as_str().to_string(),
        ItemKind::Extern(e) => format!("extern \"{}\"", e.abi),
        ItemKind::Mod(m) => m.name.as_str().to_string(),
        ItemKind::Use(_) => "<use>".into(),
        ItemKind::Surface(m) => m.name.as_str().to_string(),
        ItemKind::Opaque(o) => o.name.as_str().to_string(),
        ItemKind::Lemma(l) => l.name.as_str().to_string(),
        ItemKind::SurfaceInvoke { name, .. } => name.as_str().to_string(),
    }
}

/// The `///` block immediately above an item.
///
/// Doc comments are not part of the AST — the lexer drops comments, as §2.1
/// requires for the grammar — so the tool reads them from the source using the
/// item's start offset. A doc comment must be contiguous: one blank line between
/// the comment and the item detaches it.
///
/// `start` is a **byte** offset, as spans are, so the walk happens on bytes.
/// Treating it as a character index silently detaches the documentation of every
/// item that follows a non-ASCII character — which is how `Option` in
/// `stdlib/core/option.lat` (after an em dash in the module header) lost its
/// doc comment.
pub fn docs_before(src: &str, start: usize) -> Vec<String> {
    // Clamp to a character boundary without walking back into the item.
    let mut upto = start.min(src.len());
    while upto > 0 && !src.is_char_boundary(upto) {
        upto -= 1;
    }
    let head = &src[..upto];
    // Walk back over the whitespace that precedes the item.
    let body = head.trim_end();
    let gap = &head[body.len()..];
    // A blank line detaches the docs: the whitespace run then holds two newlines.
    if gap.matches('\n').count() > 1 {
        return Vec::new();
    }
    let mut rest = body;
    let mut lines = Vec::new();
    loop {
        let line_start = rest.rfind('\n').map(|i| i + 1).unwrap_or(0);
        let line = rest[line_start..].trim_end();
        match line.strip_prefix("///") {
            Some(text) => {
                lines.push(text.strip_prefix(' ').unwrap_or(text).to_string());
                if line_start == 0 {
                    break;
                }
                rest = &rest[..line_start - 1];
            }
            None => break,
        }
    }
    lines.reverse();
    lines
}

fn is_public(item: &Item) -> bool {
    item.vis.is_public()
}

/// Extract the documentation of every item, including nested modules.
pub fn extract(items: &[Item], src: &str) -> Vec<DocEntry> {
    let mut out = Vec::new();
    for item in items {
        out.push(DocEntry {
            kind: kind_of(item),
            name: name_of(item),
            docs: docs_before(src, item.span.start as usize),
            public: is_public(item),
            cost: surface_cost(item, src),
        });
        if let ItemKind::Mod(m) = &item.kind {
            if let Some(items) = &m.items {
                out.extend(extract(items, src));
            }
        }
    }
    out
}

/// Render as Markdown.
pub fn to_markdown(entries: &[DocEntry]) -> String {
    let mut out = String::from("# Module documentation\n\n");
    if entries.is_empty() {
        out.push_str("_No items._\n");
        return out;
    }
    for e in entries {
        out.push_str(&format!(
            "## `{} {}`{}\n\n",
            e.kind,
            e.name,
            if e.public { "" } else { " (private)" }
        ));
        if e.docs.is_empty() {
            out.push_str("_Undocumented._\n\n");
        } else {
            for line in &e.docs {
                out.push_str(line);
                out.push('\n');
            }
            out.push('\n');
        }
        if !e.cost.is_empty() {
            out.push_str(&format!(
                "cost: {}\n\n",
                e.cost
                    .iter()
                    .map(|(d, t)| format!("{d} <= {t}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            ));
        }
    }
    out
}

/// Render as JSON, for the LSP hover contract.
pub fn to_json(entries: &[DocEntry]) -> Json {
    json_array(
        entries
            .iter()
            .map(|e| {
                json_object(vec![
                    ("kind", Json::Str(e.kind.clone())),
                    ("name", Json::Str(e.name.clone())),
                    ("public", Json::Bool(e.public)),
                    (
                        "docs",
                        json_array(e.docs.iter().map(|d| Json::Str(d.clone())).collect()),
                    ),
                    ("documented", Json::Bool(!e.docs.is_empty())),
                    (
                        "cost",
                        Json::Str(
                            e.cost
                                .iter()
                                .map(|(d, t)| format!("{d} <= {t}"))
                                .collect::<Vec<_>>()
                                .join(", "),
                        ),
                    ),
                ])
            })
            .collect(),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(src: &str) -> Vec<DocEntry> {
        let f = lattice_expand::parse_file(src);
        assert!(f.diagnostics.is_empty(), "{:?}", f.diagnostics);
        extract(&f.items, src)
    }

    #[test]
    fn doc_comments_are_attached_to_items() {
        let e = parse("/// Adds one.\n/// Twice the fun.\npub fn add1(x: u32) -> u32 { x }");
        assert_eq!(e.len(), 1);
        assert_eq!(e[0].kind, "fn");
        assert_eq!(e[0].name, "add1");
        assert_eq!(e[0].docs, vec!["Adds one.", "Twice the fun."]);
        assert!(e[0].public);
    }

    #[test]
    fn an_undocumented_public_item_says_so() {
        let e = parse("pub fn undocumented(x: u32) -> u32 { x }");
        let md = to_markdown(&e);
        assert!(md.contains("_Undocumented._"));
    }

    #[test]
    fn nested_modules_are_documented() {
        let e = parse("mod inner { pub fn f(x: u32) -> u32 { x } }");
        assert!(e.iter().any(|x| x.name == "inner"));
        assert!(e.iter().any(|x| x.name == "f"));
    }

    #[test]
    fn documentation_survives_non_ascii_text_above_the_item() {
        // Spans are byte offsets; an em dash earlier in the file must not shift
        // where the doc block is looked for.
        let src = "//! Module — with a dash §12.1.\n\n/// A value.\npub enum Option[T] { Some(T), None }\n";
        let e = parse(src);
        assert_eq!(e[0].docs, vec!["A value.".to_string()], "{:?}", e[0].docs);
    }

    #[test]
    fn a_detached_doc_comment_does_not_attach() {
        let e = parse("/// orphan\n\nfn f(x: u32) -> u32 { x }");
        assert!(e[0].docs.is_empty(), "{:?}", e[0].docs);
    }

    #[test]
    fn json_carries_the_documented_flag() {
        let e = parse("/// doc\nfn f(x: u32) -> u32 { x }");
        let j = to_json(&e).compact();
        assert!(j.contains(r#""documented":true"#));
        assert!(j.contains(r#""public":false"#));
    }
}
