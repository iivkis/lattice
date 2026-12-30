//! Sandboxed declarative macros and `syntax` rules (SPEC §3.4).
//!
//! Macros are a *front-end convenience*: expansion is bounded (depth 64, token
//! and node budgets), hygienic for introduced binders, and may not touch the
//! filesystem, environment or network. An unexpanded invocation that reaches
//! lowering is rejected (`E1004/UNEXPANDED`), never guessed at.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{Item, ItemKind, MacroDecl, TokenTree};
use lattice_ast::tok::TokenKind;
use lattice_ast::Span;
use lattice_ast::{Punct, Token};
use std::collections::BTreeMap;

/// Maximum nesting depth of macro expansion (§3.4).
pub const MAX_DEPTH: usize = 64;
/// Maximum number of tokens a single expansion may produce.
pub const MAX_TOKENS: usize = 4096;
/// Maximum number of items one invocation may expand to.
pub const MAX_ITEMS: usize = 256;

/// A captured fragment.
#[derive(Clone, Debug, PartialEq)]
pub enum Fragment {
    Tokens(Vec<TokenTree>),
}

/// Bindings produced by matching one rule.
pub type Bindings = BTreeMap<String, Fragment>;

/// The macro table of a crate.
#[derive(Clone, Debug, Default)]
pub struct MacroTable {
    pub tokens: BTreeMap<String, MacroRuleSet>,
    pub syntax: BTreeMap<String, MacroRuleSet>,
}

#[derive(Clone, Debug, Default)]
pub struct MacroRuleSet {
    pub name: String,
    pub rules: Vec<(TokenTree, TokenTree)>,
    pub span: Span,
}

impl MacroTable {
    pub fn collect(items: &[Item]) -> (MacroTable, Vec<Diagnostic>) {
        let mut t = MacroTable::default();
        let mut out = Vec::new();
        for item in items {
            match &item.kind {
                ItemKind::Macro(m) => match macro_rules(m) {
                    Ok(rs) => {
                        if t.tokens.insert(m.name.name.clone(), rs).is_some() {
                            out.push(duplicate(&m.name.name, m.span));
                        }
                    }
                    Err(d) => out.push(d),
                },
                ItemKind::Syntax(s) => {
                    let rs = syntax_rules(s);
                    if t.syntax.insert(s.name.name.clone(), rs).is_some() {
                        out.push(duplicate(&s.name.name, s.span));
                    }
                }
                _ => {}
            }
        }
        (t, out)
    }

    pub fn is_macro(&self, name: &str) -> bool {
        self.tokens.contains_key(name)
    }

    /// Expand one invocation to the token stream of its body.
    pub fn expand_tokens(
        &self,
        name: &str,
        args: &[TokenTree],
        depth: usize,
        span: Span,
    ) -> Result<Vec<TokenTree>, Diagnostic> {
        if depth >= MAX_DEPTH {
            return Err(Diagnostic::new(
                ErrorCode::Macro,
                span,
                format!("macro expansion exceeded depth {MAX_DEPTH}"),
            )
            .with_subcode("MACRO_DEPTH"));
        }
        let set = self.tokens.get(name).ok_or_else(|| undefined(name, span))?;
        for (lhs, rhs) in &set.rules {
            if let Some(binds) = match_tt(lhs, args) {
                // Hygiene: mark the identifiers the *template* introduces before
                // the caller's fragments are spliced in, so a macro can never
                // capture a name at the invocation site.
                let marked = hygienic(std::slice::from_ref(rhs), depth);
                let out = flatten(substitute(&marked[0], &binds));
                if count_tokens(&out) > MAX_TOKENS {
                    return Err(Diagnostic::new(
                        ErrorCode::Macro,
                        span,
                        format!("expansion of `{name}!` exceeds {MAX_TOKENS} tokens"),
                    )
                    .with_subcode("MACRO_BUDGET"));
                }
                return Ok(out);
            }
        }
        Err(Diagnostic::new(
            ErrorCode::Macro,
            span,
            format!("no rule of `{name}!` matches these arguments"),
        )
        .with_subcode("MACRO_NO_RULE"))
    }

    /// Expand every item-level invocation, producing new items.
    pub fn expand_items(&self, items: &[Item], out: &mut Vec<Diagnostic>) -> Vec<Item> {
        let mut result = Vec::new();
        for item in items {
            match &item.kind {
                ItemKind::MacroInvoke {
                    name, tokens, span, ..
                } => {
                    if let Some(mut more) =
                        self.expand_items_invocation(name.name.as_str(), tokens, 0, *span, out)
                    {
                        result.append(&mut more);
                    }
                }
                _ => result.push(item.clone()),
            }
        }
        result
    }

    fn expand_items_invocation(
        &self,
        name: &str,
        tokens: &[TokenTree],
        depth: usize,
        span: Span,
        out: &mut Vec<Diagnostic>,
    ) -> Option<Vec<Item>> {
        let expanded = match self.expand_tokens(name, tokens, depth, span) {
            Ok(e) => e,
            Err(d) => {
                out.push(d);
                return None;
            }
        };
        let src = render(&expanded);
        let parsed = crate::parse_file(&src);
        if !parsed.diagnostics.is_empty() {
            for mut d in parsed.diagnostics {
                d.message = format!("in expansion of `{name}!`: {}", d.message);
                d.code = ErrorCode::Macro;
                out.push(d);
            }
            return None;
        }
        let mut items = parsed.items;
        if items.len() > MAX_ITEMS {
            out.push(
                Diagnostic::new(
                    ErrorCode::Macro,
                    span,
                    format!("`{name}!` expands to too many items"),
                )
                .with_subcode("MACRO_BUDGET"),
            );
            return None;
        }
        // Recurse into freshly produced invocations.
        items = self.expand_items_at(&items, depth + 1, out);
        Some(items)
    }

    fn expand_items_at(
        &self,
        items: &[Item],
        depth: usize,
        out: &mut Vec<Diagnostic>,
    ) -> Vec<Item> {
        let mut result = Vec::new();
        for item in items {
            match &item.kind {
                ItemKind::MacroInvoke {
                    name, tokens, span, ..
                } => {
                    if let Some(mut more) =
                        self.expand_items_invocation(&name.name, tokens, depth, *span, out)
                    {
                        result.append(&mut more);
                    }
                }
                _ => result.push(item.clone()),
            }
        }
        result
    }
}

fn duplicate(name: &str, span: Span) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Macro,
        span,
        format!("macro `{name}!` is defined twice"),
    )
    .with_subcode("DUPLICATE")
}

fn undefined(name: &str, span: Span) -> Diagnostic {
    Diagnostic::new(ErrorCode::Macro, span, format!("unknown macro `{name}!`"))
        .with_subcode("UNKNOWN_MACRO")
}

fn macro_rules(m: &MacroDecl) -> Result<MacroRuleSet, Diagnostic> {
    if m.rules.is_empty() {
        return Err(Diagnostic::new(
            ErrorCode::Macro,
            m.span,
            format!("macro `{0}!` has no rules", m.name.name),
        )
        .with_subcode("MACRO_NO_RULE"));
    }
    Ok(MacroRuleSet {
        name: m.name.name.clone(),
        rules: m
            .rules
            .iter()
            .map(|r| (r.lhs.clone(), r.rhs.clone()))
            .collect(),
        span: m.span,
    })
}

fn syntax_rules(s: &lattice_ast::surface::SyntaxDecl) -> MacroRuleSet {
    MacroRuleSet {
        name: s.name.name.clone(),
        rules: Vec::new(),
        span: s.span,
    }
}

/// Match `pattern` against `input`, capturing `$x:frag` fragments.
pub fn match_tt(pattern: &TokenTree, input: &[TokenTree]) -> Option<Bindings> {
    let mut binds = Bindings::new();
    let mut pat = inner_of(pattern);
    // A rule's `lhs` is captured as one delimited group holding the pattern.
    if pat.len() == 1 {
        if let TokenTree::Delimited { inner, .. } = &pat[0] {
            pat = inner.clone();
        }
    }
    if match_seq(&pat, input, &mut binds) && binds.len() <= 32 {
        Some(binds)
    } else {
        None
    }
}

fn inner_of(tt: &TokenTree) -> Vec<TokenTree> {
    match tt {
        TokenTree::Delimited { inner, .. } => inner.clone(),
        TokenTree::Leaf(t) => vec![TokenTree::Leaf(t.clone())],
    }
}

/// A repetition `$( … )sep*` in a pattern.
struct Repeat<'a> {
    body: &'a [TokenTree],
    sep: Option<Punct>,
}

fn is_dollar(tt: &TokenTree) -> bool {
    matches!(
        tt,
        TokenTree::Leaf(Token {
            kind: TokenKind::P(Punct::Dollar),
            ..
        })
    )
}

fn punct_of(tt: &TokenTree) -> Option<Punct> {
    match tt {
        TokenTree::Leaf(Token {
            kind: TokenKind::P(p),
            ..
        }) => Some(*p),
        _ => None,
    }
}

/// Recognise `$ ( body ) sep*` starting at `i`; returns the repetition and the
/// number of pattern tokens it occupies.
fn repeat_at<'a>(pat: &'a [TokenTree], i: usize) -> Option<(Repeat<'a>, usize)> {
    if !pat.get(i).map(is_dollar).unwrap_or(false) {
        return None;
    }
    let body = match pat.get(i + 1) {
        Some(TokenTree::Delimited { inner, .. }) => inner.as_slice(),
        _ => return None,
    };
    let mut j = i + 2;
    let mut sep = None;
    if let Some(p @ (Punct::Comma | Punct::Semi)) = pat.get(j).and_then(punct_of) {
        sep = Some(p);
        j += 1;
    }
    match pat.get(j).and_then(punct_of) {
        Some(Punct::Star | Punct::Plus) => Some((Repeat { body, sep }, j + 1 - i)),
        _ => None,
    }
}

fn match_seq(pat: &[TokenTree], input: &[TokenTree], binds: &mut Bindings) -> bool {
    // Fast path: no repetition anywhere.
    if !(0..pat.len()).any(|i| repeat_at(pat, i).is_some()) {
        return match_fixed(pat, input, binds);
    }
    let idx = (0..pat.len())
        .find(|i| repeat_at(pat, *i).is_some())
        .expect("checked above");
    let (rep, used) = repeat_at(pat, idx).expect("checked above");
    let before = &pat[..idx];
    let after = &pat[idx + used..];

    let mut prefix = binds.clone();
    let Some(mut pos) = match_fixed_consumed(before, input, &mut prefix) else {
        return false;
    };
    let mut slices: Vec<&[TokenTree]> = Vec::new();
    loop {
        // Can the fixed tail cover exactly the rest, with the repetitions bound?
        let mut probe = prefix.clone();
        let tail_fits = matches!(match_fixed_consumed(after, &input[pos..], &mut probe), Some(n) if n == input.len() - pos);
        if tail_fits {
            let mut all = prefix.clone();
            let mut ok = true;
            for slice in &slices {
                match match_fixed_consumed(rep.body, slice, &mut all) {
                    Some(m) if m == slice.len() => {}
                    _ => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                *binds = all;
                return true;
            }
        }
        if pos >= input.len() {
            return false;
        }
        let Some(n) = take_group(rep.body, &input[pos..]) else {
            return false;
        };
        slices.push(&input[pos..pos + n]);
        pos += n;
        if let Some(s) = rep.sep {
            if pos < input.len() && punct_of(&input[pos]) == Some(s) {
                pos += 1;
            }
        }
    }
}

fn take_group(body: &[TokenTree], input: &[TokenTree]) -> Option<usize> {
    let n = body.len().max(1);
    if input.len() < n {
        return None;
    }
    let mut probe = Bindings::new();
    match_fixed_consumed(body, &input[..n], &mut probe)
}

/// Match a fixed pattern against a prefix of `input`; return tokens consumed.
fn match_fixed_consumed(
    pat: &[TokenTree],
    input: &[TokenTree],
    binds: &mut Bindings,
) -> Option<usize> {
    let mut i = 0;
    let mut j = 0;
    while i < pat.len() {
        if is_dollar(&pat[i]) {
            // `$ name : frag`
            let name = match pat.get(i + 1) {
                Some(TokenTree::Leaf(Token {
                    kind: TokenKind::Ident(n),
                    ..
                })) => n.clone(),
                _ => return None,
            };
            if pat.get(i + 2).and_then(punct_of) != Some(Punct::Colon) {
                return None;
            }
            let frag = match pat.get(i + 3) {
                Some(TokenTree::Leaf(Token {
                    kind: TokenKind::Ident(f),
                    ..
                })) if matches!(
                    f.as_str(),
                    "ident"
                        | "ty"
                        | "expr"
                        | "path"
                        | "pat"
                        | "tt"
                        | "block"
                        | "group"
                        | "literal"
                        | "lit"
                ) =>
                {
                    f.clone()
                }
                _ => return None,
            };
            if frag == "expr" {
                // An expression fragment is not one token tree: capture the
                // longest prefix that parses as a single expression and
                // still lets the rest of the pattern match (so
                // `twice!(n + 1u64)` and a nested `twice!(twice!(n))` bind
                // whole expressions, as §3.4's `$e:expr` promises).
                if j >= input.len() {
                    return None;
                }
                let saved = binds.clone();
                let mut end = input.len();
                while end > j {
                    if lattice_parser::parse_expr_tokens(&input[j..end], false, false).is_ok() {
                        binds.insert(name.clone(), Fragment::Tokens(input[j..end].to_vec()));
                        if let Some(total) =
                            match_fixed_consumed(&pat[i + 4..], &input[end..], binds)
                        {
                            return Some(end + total);
                        }
                        *binds = saved.clone();
                    }
                    end -= 1;
                }
                return None;
            }
            if j >= input.len() {
                return None;
            }
            binds.insert(name, Fragment::Tokens(vec![input[j].clone()]));
            j += 1;
            i += 4;
            continue;
        }
        if j >= input.len() || !tt_eq(&pat[i], &input[j]) {
            return None;
        }
        i += 1;
        j += 1;
    }
    Some(j)
}

fn match_fixed(pat: &[TokenTree], input: &[TokenTree], binds: &mut Bindings) -> bool {
    match match_fixed_consumed(pat, input, binds) {
        Some(n) => n == input.len(),
        None => false,
    }
}

fn tt_eq(a: &TokenTree, b: &TokenTree) -> bool {
    match (a, b) {
        (TokenTree::Leaf(x), TokenTree::Leaf(y)) => x.kind == y.kind,
        (
            TokenTree::Delimited {
                delim: d1,
                inner: i1,
                ..
            },
            TokenTree::Delimited {
                delim: d2,
                inner: i2,
                ..
            },
        ) => d1 == d2 && i1.len() == i2.len() && i1.iter().zip(i2).all(|(p, q)| tt_eq(p, q)),
        _ => false,
    }
}

/// Replace `$name` by its fragment, dropping the `:frag` markers.
pub fn substitute(rhs: &TokenTree, binds: &Bindings) -> Vec<TokenTree> {
    match rhs {
        TokenTree::Leaf(t) => vec![TokenTree::Leaf(t.clone())],
        TokenTree::Delimited { delim, inner, span } => {
            let mut out = Vec::new();
            let mut i = 0;
            while i < inner.len() {
                if let TokenTree::Leaf(Token {
                    kind: TokenKind::P(Punct::Dollar),
                    ..
                }) = &inner[i]
                {
                    if let Some(TokenTree::Leaf(Token {
                        kind: TokenKind::Ident(name),
                        ..
                    })) = inner.get(i + 1)
                    {
                        if let Some(Fragment::Tokens(ts)) = binds.get(name) {
                            out.extend(ts.iter().cloned());
                            i += 2;
                            continue;
                        }
                    }
                }
                if let TokenTree::Delimited { .. } = &inner[i] {
                    // Preserve the group's own delimiter.
                    out.extend(substitute(&inner[i], binds));
                    i += 1;
                    continue;
                }
                out.push(inner[i].clone());
                i += 1;
            }
            vec![TokenTree::Delimited {
                delim: *delim,
                inner: out,
                span: *span,
            }]
        }
    }
}

/// Mark the *binders* the template introduces, so a macro can never capture a
/// name at the invocation site (§3.4 hygiene). Type and path names are left
/// alone: renaming them would change the meaning of the expanded program rather
/// than protect it.
fn hygienic(ts: &[TokenTree], depth: usize) -> Vec<TokenTree> {
    let mut introduced = BTreeMap::new();
    hygienic_inner(ts, depth, &mut introduced)
}

fn hygienic_inner(
    ts: &[TokenTree],
    depth: usize,
    introduced: &mut BTreeMap<String, String>,
) -> Vec<TokenTree> {
    // `fn`/`for` lex as hard keywords; `let`/`own` are soft and arrive as
    // plain identifiers — both spellings introduce the binder that follows.
    fn is_binder_kw(t: &TokenTree) -> bool {
        match t {
            TokenTree::Leaf(Token {
                kind: TokenKind::Kw(k),
                ..
            }) => matches!(*k, "fn" | "let" | "for" | "own"),
            TokenTree::Leaf(Token {
                kind: TokenKind::Ident(n),
                ..
            }) => matches!(n.as_str(), "let" | "own"),
            _ => false,
        }
    }
    fn renamed(t: &TokenTree, name: &str) -> TokenTree {
        TokenTree::Leaf(Token {
            kind: TokenKind::Ident(name.to_string()),
            span: t.span(),
            unicode_alias: false,
        })
    }
    let mut out = Vec::with_capacity(ts.len());
    let mut after_binder = false;
    let mut prev_dot = false;
    for (idx, t) in ts.iter().enumerate() {
        match t {
            TokenTree::Leaf(Token {
                kind: TokenKind::Ident(n),
                ..
            }) => {
                // A field name after `.` or a field/type name before `:`
                // is not a variable use, whatever binders share its spelling.
                let before_colon = matches!(
                    ts.get(idx + 1),
                    Some(TokenTree::Leaf(Token {
                        kind: TokenKind::P(Punct::Colon),
                        ..
                    }))
                );
                if is_binder_kw(t) && !prev_dot {
                    after_binder = true;
                    out.push(t.clone());
                } else if after_binder && !n.starts_with('#') {
                    let name = format!("{n}__m{depth}");
                    introduced.insert(n.clone(), name.clone());
                    out.push(renamed(t, &name));
                    after_binder = false;
                } else {
                    match introduced.get(n) {
                        Some(r) if !prev_dot && !before_colon => out.push(renamed(t, r)),
                        _ => out.push(t.clone()),
                    }
                    after_binder = false;
                }
                prev_dot = false;
            }
            TokenTree::Leaf(tok) => {
                after_binder = is_binder_kw(t);
                prev_dot = matches!(tok.kind, TokenKind::P(Punct::Dot));
                out.push(t.clone());
            }
            TokenTree::Delimited { delim, inner, span } => {
                // Uses inside a nested group still see the introduced
                // binders; binders introduced inside do not leak back out.
                let mut child = introduced.clone();
                out.push(TokenTree::Delimited {
                    delim: *delim,
                    inner: hygienic_inner(inner, depth, &mut child),
                    span: *span,
                });
                after_binder = false;
                prev_dot = false;
            }
        }
    }
    out
}

/// Remove the delimiters a rule body is wrapped in, so an expansion is the item
/// or expression token stream it denotes.
fn flatten(ts: Vec<TokenTree>) -> Vec<TokenTree> {
    let mut cur = ts;
    for _ in 0..8 {
        if cur.len() != 1 {
            return cur;
        }
        let (delim, inner) = match &cur[0] {
            TokenTree::Delimited { delim, inner, .. } => (*delim, inner.clone()),
            TokenTree::Leaf(_) => return cur,
        };
        match delim {
            Punct::LParen | Punct::LBrace => {
                cur = inner;
            }
            _ => return cur,
        }
    }
    cur
}

pub fn count_tokens(ts: &[TokenTree]) -> usize {
    ts.iter()
        .map(|t| match t {
            TokenTree::Leaf(_) => 1,
            TokenTree::Delimited { inner, .. } => 1 + count_tokens(inner),
        })
        .sum()
}

/// Render a token stream back to source text (used to re-parse an expansion).
pub fn render(ts: &[TokenTree]) -> String {
    let mut s = String::new();
    render_into(ts, &mut s);
    s
}

fn render_into(ts: &[TokenTree], s: &mut String) {
    for t in ts {
        match t {
            TokenTree::Delimited { delim, inner, .. } => {
                let (open, close) = match delim {
                    Punct::LParen => ("(", ")"),
                    Punct::LBracket => ("[", "]"),
                    Punct::LBrace | Punct::Dollar => ("{", "}"),
                    _ => ("(", ")"),
                };
                s.push_str(open);
                render_into(inner, s);
                s.push_str(close);
                s.push(' ');
            }
            TokenTree::Leaf(tok) => {
                match &tok.kind {
                    TokenKind::Ident(n) => s.push_str(n),
                    TokenKind::Kw(k) => s.push_str(k),
                    TokenKind::Lifetime(l) => {
                        s.push('\'');
                        s.push_str(l);
                    }
                    TokenKind::Int { text, .. } => s.push_str(text),
                    TokenKind::Bool(b) => s.push_str(if *b { "true" } else { "false" }),
                    TokenKind::Float { text, .. } => s.push_str(text),
                    TokenKind::Str(v) => {
                        s.push('"');
                        s.push_str(&v.replace('\\', "\\\\").replace('"', "\\\""));
                        s.push('"');
                    }
                    TokenKind::Char(c) => {
                        s.push('\'');
                        s.push(*c);
                        s.push('\'');
                    }
                    TokenKind::HashLit(h) => {
                        s.push('#');
                        s.push_str(h);
                    }
                    TokenKind::HashIdent(h) => {
                        s.push('#');
                        s.push_str(h);
                    }
                    TokenKind::ByteStr(_) => s.push_str("b\"\""),
                    TokenKind::P(p) => s.push_str(p.as_str()),
                    TokenKind::Eof => {}
                }
                s.push(' ');
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_file;

    fn rules(src: &str) -> (MacroTable, Vec<Diagnostic>) {
        let f = parse_file(src);
        assert!(
            f.diagnostics.is_empty(),
            "{:?}",
            f.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        MacroTable::collect(&f.items)
    }

    #[test]
    fn recognises_macro_definitions() {
        let (t, diags) = rules("macro sq { ($x:tt) => { $x }; }");
        assert!(diags.is_empty(), "{diags:?}");
        assert!(t.is_macro("sq"));
    }

    #[test]
    fn unknown_macro_is_rejected() {
        let (t, _) = rules("macro sq { ($x:tt) => { $x }; }");
        let err = t.expand_tokens("nope", &[], 0, Span::dummy()).unwrap_err();
        assert_eq!(err.subcode, Some("UNKNOWN_MACRO"));
        assert_eq!(err.code, ErrorCode::Macro);
    }

    #[test]
    fn depth_limit_is_enforced() {
        let (t, _) = rules("macro sq { ($x:tt) => { $x }; }");
        let err = t
            .expand_tokens("sq", &[], MAX_DEPTH, Span::dummy())
            .unwrap_err();
        assert_eq!(err.subcode, Some("MACRO_DEPTH"));
    }

    #[test]
    fn item_macro_expands_to_parsed_items() {
        let src = r#"
macro idfn { ($name:ident) => { fn $name() -> u32 { 0 } }; }
idfn!(answer);
"#;
        let (t, _) = rules(src);
        let mut diags = Vec::new();
        let f = parse_file(src);
        assert!(
            f.diagnostics.is_empty(),
            "{:?}",
            f.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        let items = t.expand_items(&f.items, &mut diags);
        assert!(diags.is_empty(), "{diags:?}");
        assert!(items
            .iter()
            .any(|i| matches!(&i.kind, ItemKind::Fn(fd) if fd.name.name == "answer")));
    }

    #[test]
    fn hygiene_marks_introduced_identifiers() {
        let ts = vec![
            TokenTree::Leaf(Token {
                kind: TokenKind::Kw("fn"),
                span: Span::dummy(),
                unicode_alias: false,
            }),
            TokenTree::Leaf(Token {
                kind: TokenKind::Ident("tmp".into()),
                span: Span::dummy(),
                unicode_alias: false,
            }),
        ];
        let marked = hygienic(&ts, 2);
        assert!(render(&marked).contains("tmp__m2"), "{}", render(&marked));
    }

    #[test]
    fn render_round_trips_simple_tokens() {
        let src = "fn f() -> u32 { 1 }";
        let f = parse_file(src);
        assert!(f.diagnostics.is_empty());
        assert!(render_source(src).contains("fn"));
    }

    fn render_source(src: &str) -> String {
        let (toks, _) = lattice_parser::lex(src);
        let ts: Vec<TokenTree> = toks
            .into_iter()
            .filter(|t| !matches!(t.kind, TokenKind::Eof))
            .map(TokenTree::Leaf)
            .collect();
        render(&ts)
    }
}
