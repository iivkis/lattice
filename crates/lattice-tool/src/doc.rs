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
        ItemKind::Macro(_) => "macro".into(),
        ItemKind::Opaque(_) => "opaque".into(),
        ItemKind::Lemma(_) => "lemma".into(),
        ItemKind::Syntax(_) => "syntax".into(),
        ItemKind::MacroInvoke { .. } => "macro-invoke".into(),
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
        ItemKind::Macro(m) => m.name.as_str().to_string(),
        ItemKind::Opaque(o) => o.name.as_str().to_string(),
        ItemKind::Lemma(l) => l.name.as_str().to_string(),
        ItemKind::Syntax(s) => s.name.as_str().to_string(),
        ItemKind::MacroInvoke { name, .. } => name.as_str().to_string(),
    }
}

/// The `///` block immediately above an item.
///
/// Doc comments are not part of the AST — the lexer drops comments, as §2.1
/// requires for the grammar — so the tool reads them from the source using the
/// item's start offset. A doc comment must be contiguous: one blank line between
/// the comment and the item detaches it.
pub fn docs_before(src: &str, start: usize) -> Vec<String> {
    let chars: Vec<char> = src.chars().collect();
    let upto = start.min(chars.len());
    // Walk back over the whitespace that precedes the item.
    let mut i = upto;
    while i > 0 && chars[i - 1].is_whitespace() {
        i -= 1;
    }
    // A blank line (two newlines in the whitespace run) detaches the docs.
    let gap: String = chars[i..upto].iter().collect();
    if gap.matches('\n').count() > 1 {
        return Vec::new();
    }
    let mut lines = Vec::new();
    loop {
        // Find the start of the current line.
        let mut ls = i;
        while ls > 0 && chars[ls - 1] != '\n' {
            ls -= 1;
        }
        let line: String = chars[ls..i].iter().collect();
        let trimmed = line.trim_end();
        if let Some(rest) = trimmed.strip_prefix("///") {
            lines.push(rest.strip_prefix(' ').unwrap_or(rest).to_string());
            i = ls;
            if i == 0 {
                break;
            }
            // Skip the newline before this line.
            i -= 1;
        } else {
            break;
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
