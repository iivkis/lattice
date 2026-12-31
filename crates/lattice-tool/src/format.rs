//! `lat fmt` — canonical formatting (§13).
//!
//! Formatting works on the **token stream**, not on the AST, so it can never
//! change meaning: it decides only where whitespace goes. The rules are fixed and
//! documented, which is what makes `format(format(x)) == format(x)` a property
//! rather than a hope. Comments are not tokens (the lexer skips them), so they
//! are re-emitted from the gaps between token spans: a trailing comment stays
//! on its token's line, the rest keep their own lines (and one blank line of
//! separation where the source had one). A formatter must never delete
//! documentation to move whitespace around.
//!
//! The one exception is opt-in: `--sizes` also rewrites a numeric literal to
//! its suffixed spelling (`1000` → `1K`, `1048576` → `1MiB`). That changes the
//! literal's *text* but, by construction, never its value — the lexer scales
//! the suffix back before any range check (`docs/design/COST-AUTO.md` §5), and
//! the rewrite is refused unless the suffixed spelling denotes exactly the
//! token's value again.

use lattice_ast::tok::{Punct, Token, TokenKind};
use lattice_parser::lex;

/// The canonical form of a source file.
pub struct Formatted {
    pub text: String,
    /// Diagnostics the lexer produced (formatting still emits a maximal prefix).
    pub diagnostics: usize,
}

/// Options beyond whitespace: what the plain canonical form may also rewrite.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FormatOptions {
    /// Write plain numbers with a scale suffix where one denotes the same
    /// value: `1000` → `1K`, `1048576` → `1MiB` (`lat format --sizes`).
    pub sizes: bool,
}

fn is_close(p: Punct) -> bool {
    matches!(p, Punct::RParen | Punct::RBracket | Punct::RBrace)
}

/// Whether writing `a` immediately followed by `b` would lex as something other
/// than `a` then `b`. Only a token boundary that the lexer would read across
/// (`!` `=>`, `1` `.`, `x` `1`) can glue; the check asks the lexer itself, so
/// the list of dangerous pairs cannot drift from the lexer.
fn glues(a: &str, b: &str) -> bool {
    let joined = format!("{a}{b}");
    let (tokens, _) = lex(&joined);
    tokens
        .first()
        .is_some_and(|t| (t.span.end as usize) > a.len())
}

/// Punctuation that never has a space before it.
fn tight_left(p: Punct) -> bool {
    matches!(
        p,
        Punct::RParen
            | Punct::RBracket
            | Punct::Comma
            | Punct::Semi
            | Punct::Colon
            | Punct::Dot
            | Punct::DotDot
            | Punct::DotDotEq
            | Punct::Question
            | Punct::ColonColon
    )
}

/// Punctuation that never has a space after it. `Lt`/`Gt` are absent on
/// purpose: Lattice generics use brackets, so `<`/`>` are comparisons and
/// take a space on both sides (`a < b`). `Amp` is listed for the reference
/// reading (`&Cap[stdio]`); the binary reading (`a & b`) is decided in the
/// loop from the token before the `&`.
fn tight_right(p: Punct) -> bool {
    matches!(
        p,
        Punct::LBracket
            | Punct::Dot
            | Punct::DotDot
            | Punct::DotDotEq
            | Punct::ColonColon
            | Punct::Hash
            | Punct::Dollar
            | Punct::At
            | Punct::Bang
            | Punct::Amp
    ) || p == Punct::LParen
}

/// The suffixed spelling of an integer token, when one denotes exactly its
/// value (`--sizes`): the largest unit — binary units first, then the
/// decimal powers of 1000 — that divides the value with a quotient below
/// 1000. A non-integer quotient is never written (`1500` stays `1500`), an
/// already-typed or hexadecimal literal is left alone (a scale suffix cannot
/// combine with a type suffix, and a hex literal is a bit pattern, not a size).
fn scaled_int(value: i128, suffix: &Option<String>, text: &str) -> Option<String> {
    if suffix.is_some() || value <= 0 || text.starts_with("0x") || text.starts_with("0X") {
        return None;
    }
    const UNITS: &[(i128, &str)] = &[
        (1 << 30, "Gi"),
        (1_000_000_000, "G"),
        (1 << 20, "Mi"),
        (1_000_000, "M"),
        (1 << 10, "Ki"),
        (1_000, "K"),
    ];
    for &(mult, name) in UNITS {
        if value >= mult && value % mult == 0 {
            let q = value / mult;
            if q < 1000 {
                return Some(format!("{q}{name}"));
            }
        }
    }
    None
}

/// The suffixed spelling of a float token (`--sizes`). Only the decimal
/// scales apply (byte suffixes are integer-only), and only when the mantissa
/// the formatter prints parses back to exactly the same `f64`, times the
/// scale — a spelling that merely approximates the value is a different
/// program. The mantissa always carries a `.` so the token stays a float.
fn scaled_float(value: f64, suffix: &Option<String>, _text: &str) -> Option<String> {
    if suffix.is_some() || !value.is_finite() || value <= 0.0 {
        return None;
    }
    const UNITS: &[(f64, &str)] = &[(1_000_000_000.0, "G"), (1_000_000.0, "M"), (1_000.0, "K")];
    for &(mult, name) in UNITS {
        let mantissa = value / mult;
        if !(1.0..1000.0).contains(&mantissa) {
            continue;
        }
        let mut m = format!("{mantissa}");
        if m.contains('e') || m.contains('E') {
            continue;
        }
        let Ok(back) = m.parse::<f64>() else { continue };
        if back * mult != value {
            continue;
        }
        if !m.contains('.') {
            m.push_str(".0");
        }
        return Some(format!("{m}{name}"));
    }
    None
}

/// Escape a string body the way the lexer reads it back: the escapes the
/// lexer knows (`\n \r \t \0 \\ \xNN`), never `\u{...}`.
fn escape_body(s: &str, out: &mut String) {
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if (c as u32) < 0x20 || c as u32 == 0x7f => {
                out.push_str(&format!("\\x{:02x}", c as u32));
            }
            c => out.push(c),
        }
    }
}

fn quoted(s: &str) -> String {
    let mut out = String::from("\"");
    escape_body(s, &mut out);
    out.push('"');
    out
}

/// A string token's spelling. A value containing newlines keeps the raw
/// form (`r#"…"#`, with as many `#` as the value forces) — escaping an
/// `#[example]` program into a one-line `\n` literal would bury the very
/// text `lat doc` renders. The hash count is the smallest whose closer
/// does not occur in the value, so the spelling denotes it exactly.
fn spell_str(s: &str) -> String {
    if !s.contains('\n') {
        return quoted(s);
    }
    let mut n = 0;
    while s.contains(&format!("\"{}", "#".repeat(n))) {
        n += 1;
    }
    let h = "#".repeat(n);
    format!("r{h}\"{s}\"{h}")
}

/// A byte-string token's spelling. Bytes from the lexer are the UTF-8
/// encoding of the decoded chars, so the faithful spelling is the escaped
/// quoted form of that text; the per-byte fallback only serves tokens
/// constructed programmatically (never from source).
fn spell_bytes(b: &[u8]) -> String {
    match std::str::from_utf8(b) {
        Ok(s) => format!("b{}", quoted(s)),
        Err(_) => {
            let mut out = String::from("b\"");
            for &byte in b {
                match byte {
                    b'"' => out.push_str("\\\""),
                    b'\\' => out.push_str("\\\\"),
                    0x20..=0x7e => out.push(byte as char),
                    _ => out.push_str(&format!("\\x{byte:02x}")),
                }
            }
            out.push('"');
            out
        }
    }
}

fn spell_char(c: char) -> String {
    match c {
        '\'' => "'\\''".to_string(),
        '"' => "'\"'".to_string(),
        '\\' => "'\\\\'".to_string(),
        '\n' => "'\\n'".to_string(),
        '\r' => "'\\r'".to_string(),
        '\t' => "'\\t'".to_string(),
        '\0' => "'\\0'".to_string(),
        c if (c as u32) < 0x20 || c as u32 == 0x7f => format!("'\\x{:02x}'", c as u32),
        c => format!("'{c}'"),
    }
}

fn spell(tok: &Token, opts: FormatOptions) -> Option<String> {
    Some(match &tok.kind {
        TokenKind::Eof => return None,
        TokenKind::Ident(s) => s.clone(),
        TokenKind::Kw(s) => (*s).to_string(),
        TokenKind::Lifetime(s) => format!("'{s}"),
        TokenKind::Int {
            value,
            suffix,
            text,
        } => {
            if opts.sizes {
                scaled_int(*value, suffix, text).unwrap_or_else(|| text.clone())
            } else {
                text.clone()
            }
        }
        TokenKind::Float {
            value,
            suffix,
            text,
        } => {
            if opts.sizes {
                scaled_float(*value, suffix, text).unwrap_or_else(|| text.clone())
            } else {
                text.clone()
            }
        }
        TokenKind::Bool(b) => b.to_string(),
        TokenKind::Str(s) => spell_str(s),
        TokenKind::ByteStr(b) => spell_bytes(b),
        TokenKind::Char(c) => spell_char(*c),
        TokenKind::HashLit(h) => format!("#{h}"),
        TokenKind::HashIdent(h) => format!("#{h}"),
        TokenKind::P(p) => p.as_str().to_string(),
    })
}

/// Format `src` with the default options (whitespace only).
pub fn format_source(src: &str) -> Formatted {
    format_source_with(src, FormatOptions::default())
}

/// What a `{` means, decided from its neighbours. `Literal` (struct
/// literal / enum-variant fields written on one line) is printed on one
/// line; the others open an indented block. `Match` breaks its arms onto
/// their own lines; `Enum` does the same for variants (a nine-variant
/// error enum crammed onto one 134-column line is the failure that
/// motivated the kind — `std::ser::JsonError`).
#[derive(Clone, Copy, PartialEq, Eq)]
enum BraceKind {
    Literal,
    Block,
    Match,
    Enum,
}

/// The identifier or keyword a token spells, if any.
fn name_of(k: Option<&TokenKind>) -> Option<&str> {
    match k {
        Some(TokenKind::Ident(s)) => Some(s.as_str()),
        Some(TokenKind::Kw(s)) => Some(*s),
        _ => None,
    }
}

/// Is the `{` at `brace` a `match` body? The scrutinee may be any
/// expression (`match a.cmp(&b) {`), so scan back to a `match` keyword at
/// this brace's own nesting level, stopping at the previous statement or
/// arm boundary.
fn is_match_brace(tokens: &[Token], brace: usize) -> bool {
    let mut lvl = 0i32;
    let mut j = brace;
    while j > 0 {
        j -= 1;
        match &tokens[j].kind {
            TokenKind::P(Punct::RParen)
            | TokenKind::P(Punct::RBracket)
            | TokenKind::P(Punct::RBrace) => lvl += 1,
            TokenKind::P(Punct::LParen) | TokenKind::P(Punct::LBracket) => lvl -= 1,
            TokenKind::P(Punct::LBrace) => {
                if lvl == 0 {
                    return false;
                }
                lvl -= 1;
            }
            TokenKind::Kw(kw) if *kw == "match" && lvl == 0 => return true,
            TokenKind::P(Punct::Semi) if lvl == 0 => return false,
            TokenKind::P(Punct::Comma) if lvl == 0 => return false,
            _ => {}
        }
    }
    false
}

/// Is the `{` at `brace` an enum declaration body? The header before it
/// is `enum Name`, `enum Name[T]` or `pub enum ...`: scan back over
/// balanced `[...]`/`(...)` groups (generics) to the name, then require
/// the `enum` keyword right before it.
fn is_enum_brace(tokens: &[Token], brace: usize) -> bool {
    let mut lvl = 0i32;
    let mut j = brace;
    while j > 0 {
        j -= 1;
        match &tokens[j].kind {
            TokenKind::P(Punct::RBracket) | TokenKind::P(Punct::RParen) => lvl += 1,
            TokenKind::P(Punct::LBracket) | TokenKind::P(Punct::LParen) => lvl -= 1,
            TokenKind::Ident(_) if lvl == 0 => {
                return j > 0 && matches!(&tokens[j - 1].kind, TokenKind::Kw("enum"));
            }
            _ if lvl == 0 => return false,
            _ => {}
        }
    }
    false
}

fn classify_brace(tokens: &[Token], i: usize) -> BraceKind {
    let kind_at = |j: isize| -> Option<&TokenKind> {
        if j < 0 {
            None
        } else {
            tokens.get(j as usize).map(|t| &t.kind)
        }
    };
    let ii = i as isize;
    let prev = kind_at(ii - 1);
    let next = kind_at(ii + 1);
    let next2 = kind_at(ii + 2);
    let next3 = kind_at(ii + 3);
    let is_p = |k: Option<&TokenKind>, q: Punct| matches!(k, Some(TokenKind::P(p)) if *p == q);
    if is_match_brace(tokens, i) {
        return BraceKind::Match;
    }
    if is_p(prev, Punct::FatArrow) {
        return BraceKind::Block;
    }
    if is_enum_brace(tokens, i) {
        return BraceKind::Enum;
    }
    // `ident { field :` — struct literal, enum-variant fields, or a
    // struct declaration header (a `pub` on the field is allowed).
    if name_of(prev).is_some()
        && ((name_of(next).is_some() && is_p(next2, Punct::Colon))
            || (name_of(next) == Some("pub")
                && name_of(next2).is_some()
                && is_p(next3, Punct::Colon)))
    {
        return BraceKind::Literal;
    }
    BraceKind::Block
}

/// Does the `{` at `lbrace` have any token before its matching `}`?
fn has_content(tokens: &[Token], lbrace: usize) -> bool {
    match tokens.get(lbrace + 1).map(|t| &t.kind) {
        Some(TokenKind::P(Punct::RBrace)) | None => false,
        Some(_) => true,
    }
}

/// Does the brace pair opened at `lbrace` span more than one source line?
/// A literal or declaration written across lines keeps the block layout;
/// one written on a line stays on a line. Either way the choice is stable
/// under re-formatting.
fn spans_lines(tokens: &[Token], lbrace: usize, src: &str) -> bool {
    let line_of = |off: u32| -> usize {
        src[..(off as usize).min(src.len())]
            .bytes()
            .filter(|b| *b == b'\n')
            .count()
    };
    let open_line = line_of(tokens[lbrace].span.start);
    let mut lvl = 0i32;
    for t in &tokens[lbrace + 1..] {
        match &t.kind {
            TokenKind::P(Punct::LBrace) => lvl += 1,
            TokenKind::P(Punct::RBrace) => {
                if lvl == 0 {
                    return line_of(t.span.start) > open_line;
                }
                lvl -= 1;
            }
            _ => {}
        }
    }
    false
}

/// Does the `]` at `close` end an attribute (`#[...]`)?
fn is_attr_close(tokens: &[Token], close: usize) -> bool {
    let mut lvl = 0i32;
    let mut j = close;
    while j > 0 {
        j -= 1;
        match &tokens[j].kind {
            TokenKind::P(Punct::RBracket) => lvl += 1,
            TokenKind::P(Punct::LBracket) => {
                if lvl == 0 {
                    return j > 0 && matches!(tokens[j - 1].kind, TokenKind::P(Punct::Hash));
                }
                lvl -= 1;
            }
            _ => {}
        }
    }
    false
}

/// Is the comma at `comma` the terminator of a match arm (an `=>` at the
/// same nesting level since the previous arm boundary)?
fn arm_comma(tokens: &[Token], comma: usize) -> bool {
    let mut lvl = 0i32;
    let mut j = comma;
    while j > 0 {
        j -= 1;
        match &tokens[j].kind {
            TokenKind::P(Punct::RBrace)
            | TokenKind::P(Punct::RParen)
            | TokenKind::P(Punct::RBracket) => lvl += 1,
            TokenKind::P(Punct::LBrace)
            | TokenKind::P(Punct::LParen)
            | TokenKind::P(Punct::LBracket) => {
                lvl -= 1;
                if lvl < 0 {
                    return false;
                }
            }
            TokenKind::P(Punct::FatArrow) if lvl == 0 => return true,
            TokenKind::P(Punct::Semi) if lvl == 0 => return false,
            TokenKind::P(Punct::Comma) if lvl == 0 => return false,
            _ => {}
        }
    }
    false
}

/// Does the token end an expression (so a following `&` is a binary
/// bitwise-and, not a reference)? Keywords that introduce a following
/// expression do not end one (`return &x` is a reference).
fn ends_expr(k: &TokenKind) -> bool {
    match k {
        TokenKind::Ident(_) => true,
        TokenKind::Kw(_) => false,
        TokenKind::Int { .. }
        | TokenKind::Float { .. }
        | TokenKind::Str(_)
        | TokenKind::ByteStr(_)
        | TokenKind::Char(_)
        | TokenKind::Bool(_) => true,
        TokenKind::P(Punct::RParen | Punct::RBracket | Punct::RBrace | Punct::Question) => true,
        _ => false,
    }
}

/// Does a `[` hug against the previous token? `a[0]`, `Cap[stdio]`,
/// `impl[T]`, `v[1][2]` — yes; after a keyword that introduces an
/// expression (`return [1, 2]`) — no.
fn bracket_hugs(prev: Option<&TokenKind>) -> bool {
    match prev {
        Some(TokenKind::Ident(_)) => true,
        Some(TokenKind::Kw(name)) => !matches!(
            *name,
            "return" | "let" | "if" | "while" | "match" | "else" | "for" | "loop" | "in"
        ),
        Some(TokenKind::P(Punct::RParen))
        | Some(TokenKind::P(Punct::RBracket))
        | Some(TokenKind::P(Punct::RBrace)) => true,
        _ => false,
    }
}

/// Format `src`: whitespace canonicalisation, plus whatever `opts` allows.
pub fn format_source_with(src: &str, opts: FormatOptions) -> Formatted {
    let (toks, diags) = lex(src);
    let mut out = String::new();
    let mut indent = 0usize;
    let mut prev: Option<&Token> = None;
    let mut prev2_kind: Option<&TokenKind> = None;
    let mut at_line_start = true;
    // Paren/bracket nesting; brace nesting rides the stack below.
    let mut depth: i32 = 0;
    let mut braces: Vec<BraceKind> = Vec::new();

    let push_indent = |out: &mut String, at_line_start: &mut bool, indent: usize| {
        if *at_line_start {
            out.push_str(&"    ".repeat(indent));
            *at_line_start = false;
        }
    };

    // Comments live in the gaps between token spans (the lexer skips
    // them); `prev_end` walks those gaps so each comment is re-emitted
    // where it stood. `after_trailing_comment` forces the next token onto
    // a fresh line, since a trailing comment eats the rest of its own.
    let mut prev_end = 0usize;
    let mut after_trailing_comment = false;
    // The spelling of the last emitted token, for the glue check below.
    let mut prev_text = String::new();
    for i in 0..toks.len() {
        let tok = &toks[i];
        let gap_end = (tok.span.start as usize).min(src.len()).max(prev_end);
        let gap = &src[prev_end.min(src.len())..gap_end];
        prev_end = (tok.span.end as usize).max(prev_end);
        let mut rest = gap;
        let mut newline_before = false;
        while let Some(at) = rest.find("//") {
            let before = &rest[..at];
            let newlines = before.matches('\n').count();
            newline_before = newline_before || newlines > 0;
            let line_end = rest[at..].find('\n').map(|i| at + i).unwrap_or(rest.len());
            let text = rest[at..line_end].trim_end();
            if prev.is_some() && !at_line_start && !newline_before {
                // Trailing comment on the previous token's line.
                out.push(' ');
                out.push_str(text);
                after_trailing_comment = true;
            } else {
                if !at_line_start {
                    out.push('\n');
                    at_line_start = true;
                }
                if newlines >= 2 && !out.is_empty() {
                    out.push('\n');
                }
                push_indent(&mut out, &mut at_line_start, indent);
                out.push_str(text);
                out.push('\n');
                at_line_start = true;
                after_trailing_comment = false;
            }
            newline_before = false;
            rest = &rest[line_end..];
        }
        let Some(text) = spell(tok, opts) else {
            continue;
        };
        let p = match &tok.kind {
            TokenKind::P(p) => Some(*p),
            _ => None,
        };
        let next_p: Option<Punct> = match toks.get(i + 1).map(|t| &t.kind) {
            Some(TokenKind::P(q)) => Some(*q),
            _ => None,
        };
        let prev_is_lbrace = matches!(prev.map(|t| &t.kind), Some(TokenKind::P(Punct::LBrace)));
        // How the brace this token opens (or closes) renders, when it is one.
        let brace_here: Option<BraceKind> = match p {
            Some(Punct::LBrace) => {
                let mut b = classify_brace(&toks, i);
                if b == BraceKind::Literal && spans_lines(&toks, i, src) {
                    b = BraceKind::Block;
                }
                Some(b)
            }
            Some(Punct::RBrace) => braces.last().copied(),
            _ => None,
        };

        // A block's closing brace returns to the enclosing level before
        // printing; a literal's stays on the line, before a space.
        if p == Some(Punct::RBrace) && brace_here != Some(BraceKind::Literal) && !prev_is_lbrace {
            if !at_line_start {
                out.push('\n');
                at_line_start = true;
            }
            indent = indent.saturating_sub(1);
        }
        if after_trailing_comment {
            if !at_line_start {
                out.push('\n');
                at_line_start = true;
            }
            after_trailing_comment = false;
        }
        push_indent(&mut out, &mut at_line_start, indent);

        let need_space = match prev {
            None => false,
            Some(prev_tok) => {
                if p == Some(Punct::RBrace) && prev_is_lbrace {
                    false
                } else if p == Some(Punct::RBrace) && brace_here == Some(BraceKind::Literal) {
                    true
                } else if p == Some(Punct::LParen)
                    && matches!(
                        prev_tok.kind,
                        TokenKind::Ident(_)
                            | TokenKind::Kw(_)
                            | TokenKind::HashIdent(_)
                            | TokenKind::P(Punct::RParen)
                            | TokenKind::P(Punct::RBracket)
                            | TokenKind::P(Punct::RBrace)
                    )
                {
                    false
                } else if (p == Some(Punct::Bang) && matches!(prev_tok.kind, TokenKind::Ident(_)))
                    || (p == Some(Punct::LBracket) && bracket_hugs(Some(&prev_tok.kind)))
                {
                    // Macro `println!(`, `a[0]`, `Cap[stdio]`: hug left.
                    false
                } else {
                    let prev_p = match &prev_tok.kind {
                        TokenKind::P(a) => Some(*a),
                        _ => None,
                    };
                    if prev_p == Some(Punct::Amp) {
                        // Binary `a & b` spaces after the `&`; a reference
                        // (`&Cap[stdio]`) hugs.
                        matches!(prev2_kind, Some(k) if ends_expr(k))
                    } else {
                        match (prev_p, p) {
                            (Some(a), Some(b)) => !(tight_right(a) || tight_left(b)),
                            (Some(a), None) => !tight_right(a),
                            (None, Some(b)) => !tight_left(b) && !is_close(b),
                            (None, None) => true,
                        }
                    }
                }
            }
        };
        // Two tokens written with no space must not re-lex as a different
        // token: `!` then `=>` printed as `!=>` is `!=` `>` (D-127 found by
        // the generated token-preservation check, D-128 T0.5).
        let glue = !need_space && prev.is_some() && glues(&prev_text, &text);
        if (need_space || glue) && !at_line_start && !out.ends_with('\n') && !out.ends_with(' ') {
            out.push(' ');
        }
        out.push_str(&text);
        prev_text = text.clone();

        match p {
            Some(Punct::LParen) | Some(Punct::LBracket) => depth += 1,
            Some(Punct::RParen) | Some(Punct::RBracket) => depth = depth.saturating_sub(1),
            _ => {}
        }
        match p {
            Some(Punct::RBracket) => {
                // An attribute's `]` ends its line at statement level: the
                // item it decorates starts a fresh one (`#[test]` then
                // `pub fn ...`), never glued (`#[test] pub fn ...`).
                if depth == 0
                    && is_attr_close(&toks, i)
                    && matches!(
                        toks.get(i + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                            | Some(TokenKind::Kw(_))
                            | Some(TokenKind::HashIdent(_))
                            | Some(TokenKind::P(Punct::Hash))
                    )
                {
                    out.push('\n');
                    at_line_start = true;
                }
            }
            Some(Punct::Semi) => {
                // A `;` ends the statement line — except inside parens or
                // brackets (`[u64; 4]`), where it stays inline. Never on a
                // line of its own after a literal's `}`.
                let keep_inline = depth > 0
                    || matches!(
                        next_p,
                        Some(Punct::RBracket) | Some(Punct::RParen) | Some(Punct::Semi)
                    );
                if !keep_inline {
                    out.push('\n');
                    at_line_start = true;
                }
            }
            Some(Punct::LBrace) => {
                let brace = brace_here.unwrap_or(BraceKind::Block);
                braces.push(brace);
                match brace {
                    BraceKind::Literal => {
                        if has_content(&toks, i) {
                            out.push(' ');
                        }
                    }
                    _ => {
                        if has_content(&toks, i) {
                            out.push('\n');
                            at_line_start = true;
                            indent += 1;
                        }
                    }
                }
            }
            Some(Punct::RBrace) => {
                braces.pop();
                // A top-level `}` ends its item's line, and inside a body a
                // block statement ends its own: whatever follows starts a
                // new line — unless it continues the expression (`;`, `,`,
                // `.`, an operator, `else`), which the token kinds below
                // exclude by not being there.
                let next_kind = toks.get(i + 1).map(|t| &t.kind);
                let statement_start = matches!(
                    next_kind,
                    Some(TokenKind::Ident(_))
                        | Some(TokenKind::HashIdent(_))
                        | Some(TokenKind::Kw("let"))
                        | Some(TokenKind::Kw("return"))
                        | Some(TokenKind::Kw("while"))
                        | Some(TokenKind::Kw("if"))
                        | Some(TokenKind::Kw("match"))
                        | Some(TokenKind::Kw("for"))
                        | Some(TokenKind::Kw("loop"))
                        | Some(TokenKind::Kw("pub"))
                        | Some(TokenKind::Kw("fn"))
                        | Some(TokenKind::Kw("impl"))
                        | Some(TokenKind::Kw("struct"))
                        | Some(TokenKind::Kw("enum"))
                        | Some(TokenKind::Kw("trait"))
                        | Some(TokenKind::Kw("mod"))
                        | Some(TokenKind::Kw("use"))
                        | Some(TokenKind::Kw("const"))
                        | Some(TokenKind::Kw("static"))
                        | Some(TokenKind::Kw("type"))
                        | Some(TokenKind::Kw("unsafe"))
                );
                // An attribute after a closing brace decorates the NEXT
                // item (`} #[example(...)] pub fn ...` in `std::ser`):
                // it starts a line of its own at this level, never glued
                // to the previous item's `}`.
                let attr_start = matches!(next_kind, Some(TokenKind::P(Punct::Hash)))
                    && matches!(
                        toks.get(i + 2).map(|t| &t.kind),
                        Some(TokenKind::P(Punct::LBracket))
                    );
                let has_next = matches!(next_kind, Some(k) if !matches!(k, TokenKind::Eof));
                if has_next && (braces.is_empty() || statement_start || attr_start) {
                    out.push('\n');
                    at_line_start = true;
                }
            }
            Some(Punct::Comma)
                if braces.last() == Some(&BraceKind::Match) && arm_comma(&toks, i) =>
            {
                out.push('\n');
                at_line_start = true;
            }
            // Enum variants one per line. Commas inside a variant payload
            // (`First(u64, u64)`, `Arr[u8, 4]`) sit at depth > 0 or under a
            // nested literal brace, so they never reach this arm.
            Some(Punct::Comma) if braces.last() == Some(&BraceKind::Enum) && depth == 0 => {
                out.push('\n');
                at_line_start = true;
            }
            _ => {}
        }
        prev2_kind = prev.map(|t| &t.kind);
        prev = Some(tok);
    }
    // Collapse runs of blank lines: at most one blank line between items.
    while out.contains("\n\n\n") {
        out = out.replace("\n\n\n", "\n\n");
    }
    while out.ends_with('\n') {
        out.pop();
    }
    if !out.is_empty() {
        out.push('\n');
    }
    Formatted {
        text: out,
        diagnostics: diags.len(),
    }
}

/// `true` when `src` is already canonical.
pub fn is_canonical(src: &str) -> bool {
    format_source(src).text == src
}

/// `true` when `src` is already canonical under `opts`.
pub fn is_canonical_with(src: &str, opts: FormatOptions) -> bool {
    format_source_with(src, opts).text == src
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_function_is_formatted_with_four_spaces_and_no_trailing_space() {
        let out = format_source("fn f(x:u32)->u32{x+1}").text;
        assert!(out.contains("fn f(x: u32) -> u32 {"), "{out}");
        assert!(!out.contains('\t'));
        for line in out.lines() {
            assert_eq!(line, line.trim_end(), "trailing whitespace in `{line}`");
        }
    }

    #[test]
    fn formatting_is_idempotent() {
        let once = format_source("fn f(x:u32)->u32{ x+1 }").text;
        let twice = format_source(&once).text;
        assert_eq!(once, twice);
        assert!(is_canonical(&once));
    }

    #[test]
    fn formatting_does_not_change_the_tokens() {
        let src = "fn f(x: u32) -> u32 { x + 1 }";
        let (a, _) = lex(src);
        let formatted = format_source("fn f( x :u32 )->u32{x+1}").text;
        let (b, _) = lex(&formatted);
        assert_eq!(a.len(), b.len());
        for (x, y) in a.iter().zip(b.iter()) {
            assert_eq!(
                std::mem::discriminant(&x.kind),
                std::mem::discriminant(&y.kind)
            );
        }
    }

    #[test]
    fn blocks_are_indented() {
        let out = format_source("fn f(x: u32) -> u32 { let y = x; y }").text;
        assert!(out.contains("    let y = x;"), "{out}");
        assert!(out.ends_with("}\n"));
    }

    #[test]
    fn more_than_one_blank_line_does_not_survive() {
        let out = format_source("fn f(x: u32) -> u32 {\n\n\n    x\n}").text;
        assert!(!out.contains("\n\n"));
    }

    #[test]
    fn sizes_are_opt_in_and_leave_plain_numbers_alone_by_default() {
        let out = format_source("fn f() { 1000 + 1048576 }\n").text;
        assert!(out.contains("1000 + 1048576"), "{out}");
    }

    #[test]
    fn sizes_write_the_suffix_that_denotes_the_same_value() {
        let opts = FormatOptions { sizes: true };
        let out = format_source_with(
            "fn f() { 1000 + 1048576 + 1024 + 4096 + 2000000 + 1073741824 + 2500000.0 }\n",
            opts,
        )
        .text;
        assert!(
            out.contains("1K + 1Mi + 1Ki + 4Ki + 2M + 1Gi + 2.5M"),
            "{out}"
        );
        // Idempotent, and the suffixed spelling is itself canonical.
        let twice = format_source_with(&out, opts).text;
        assert_eq!(twice, out);
        assert!(is_canonical_with(&out, opts));
    }

    #[test]
    fn comments_survive_formatting() {
        let src = "//! Module doc.\n\n/// Adds one.\npub fn inc(x: u64) -> u64 {\n    // inner\n    x+1 // trailing\n}\n";
        let out = format_source(src).text;
        assert!(out.contains("//! Module doc."), "{out}");
        assert!(out.contains("/// Adds one."), "{out}");
        assert!(out.contains("// inner"), "{out}");
        assert!(out.contains("x + 1 // trailing"), "{out}");
        assert_eq!(format_source(&out).text, out, "idempotent with comments");
    }

    #[test]
    fn sizes_keep_what_a_suffix_cannot_say() {
        let opts = FormatOptions { sizes: true };
        // No inexact quotients, no type-suffix combinations, no hex bit
        // patterns, and a float stays a float.
        let out =
            format_source_with("fn f() { 1500 + 3000u64 + 0x1000 + 1000.0 + 5 }\n", opts).text;
        assert!(out.contains("1500 + 3000u64 + 0x1000 + 1.0K + 5"), "{out}");
    }

    /// The decoded value of every token: literals compare by value (so a
    /// `--sizes` respelling is equal), everything else by full payload —
    /// a raw string that comes back escaped has a *different* spelling but
    /// the same payload only if its characters survived intact.
    fn token_values(src: &str) -> Vec<String> {
        let (toks, _) = lex(src);
        toks.iter()
            .map(|t| match &t.kind {
                TokenKind::Int { value, .. } => format!("i{value}"),
                TokenKind::Float { value, .. } => format!("f{}", value.to_bits()),
                TokenKind::Eof => "eof".to_string(),
                other => format!("{other:?}"),
            })
            .collect()
    }

    const REAL_CODE: &str = "pub struct Point { x: u64, y: u64 }\n        pub enum Shape { Dot, Circle(u64), Rect { w: u64, h: u64 } }\n        impl[T] Default for Option[T] { fn default() -> Self eff() { None } }\n        pub fn f(cap: &Cap[stdio], a: u64, b: u64) -> u64 eff() cost(time <= 8, work <= 8, mem = 0) {\n        \x20   let p = Point { x: 1u64, y: 2u64 };\n        \x20   let q = make(cap, Point { x: a & b, y: a | b });\n        \x20   let t = a[0] + v[1][2];\n        \x20   while i < n { i = i + 1u64; }\n        \x20   if a < b && !(a == b) { p.x + q.y } else { t }\n        }\n";

    #[test]
    fn real_code_spacing_survives_formatting() {
        let out = format_source(REAL_CODE).text;
        for needle in [
            "&Cap[stdio]",
            "impl[T] Default for Option[T]",
            "Point { x: 1u64, y: 2u64 };",
            "x: a & b, y: a | b",
            "a[0] + v[1][2]",
            "while i < n {",
            "a < b && !(a == b)",
            "} else {",
        ] {
            assert!(out.contains(needle), "missing `{needle}` in:\n{out}");
        }
        assert_eq!(token_values(&out), token_values(REAL_CODE), "{out}");
        assert_eq!(format_source(&out).text, out, "idempotent");
    }

    #[test]
    fn match_arms_break_and_no_semicolon_strands() {
        let src = r#"pub fn c(a: u64, b: u64) -> u64 eff() cost(time <= 8, work <= 8, mem = 0) {
    match a.cmp(&b) { Ordering::Less => 1, Ordering::Equal => { let z = 2; z }, Ordering::Greater => 3, }
}
"#;
        let out = format_source(src).text;
        assert!(out.contains("Ordering::Less => 1,\n"), "{out}");
        assert!(out.contains("Ordering::Greater => 3,"), "{out}");
        assert_eq!(token_values(&out), token_values(src), "{out}");
        assert_eq!(format_source(&out).text, out, "idempotent");
        // A struct literal's `;` closes its statement on the same line.
        let out2 = format_source(REAL_CODE).text;
        for line in out2.lines() {
            assert_ne!(line.trim(), ";", "stranded semicolon in:\n{out2}");
        }
    }

    #[test]
    fn raw_string_examples_keep_their_text() {
        let src = r##"#[example(r#"pub fn inc(x: u64) -> u64 { let s = "hi"; x + 1 }
"#)]
pub fn inc(x: u64) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { x + 1 }
"##;
        let out = format_source(src).text;
        assert!(out.contains("r#\""), "raw form lost:\n{out}");
        assert_eq!(token_values(&out), token_values(src), "{out}");
        assert_eq!(format_source(&out).text, out, "idempotent");
    }

    #[test]
    fn byte_and_char_literals_round_trip() {
        let src = "pub fn f() -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { let a = b\"x\\n\\x41\"; let b = 'x'; let c = '\\n'; let d = '\\''; let e = '\"'; a }\n";
        let out = format_source(src).text;
        assert!(out.contains("b\"x\\nA\""), "{out}");
        assert!(out.contains("'\\n'"), "{out}");
        assert!(out.contains("'\\''"), "{out}");
        assert!(out.contains("'\"'"), "{out}");
        assert_eq!(token_values(&out), token_values(src), "{out}");
        assert_eq!(format_source(&out).text, out, "idempotent");
    }

    #[test]
    fn sizes_keep_values_and_comments_on_real_code() {
        let opts = FormatOptions { sizes: true };
        let src = "// budget note\npub fn f() -> u64 eff() cost(time <= 1000, work <= 1048576, mem = 0) {\n    // inner\n    1000 + 1500 + 2000000 // trailing\n}\n";
        let out = format_source_with(src, opts).text;
        assert!(out.contains("// budget note"), "{out}");
        assert!(out.contains("// inner"), "{out}");
        assert!(out.contains("// trailing"), "{out}");
        assert!(out.contains("time <= 1K"), "{out}");
        assert!(out.contains("1K + 1500 + 2M"), "{out}");
        assert_eq!(token_values(&out), token_values(src), "{out}");
        assert_eq!(format_source_with(&out, opts).text, out, "idempotent");
    }

    #[test]
    fn items_break_after_attributes_and_brace_blocks() {
        let src = r#"#[test]
pub fn a() -> bool eff() cost(time <= 4, work <= 4, mem = 0) { true }
pub mod m {
    pub struct Fixed { pub at: u64 }
    impl Fixed {
    fn one(&self) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { 1 }
    fn two(&self) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { 2 }
    }
}
"#;
        let out = format_source(src).text;
        assert!(out.contains("#[test]\npub fn a()"), "{out}");
        assert!(out.contains("pub struct Fixed { pub at: u64 }"), "{out}");
        assert!(!out.contains("] pub"), "attribute glued to item:\n{out}");
        assert!(!out.contains("} fn two"), "item glued after block:\n{out}");
        assert!(!out.contains("} impl"), "item glued after block:\n{out}");
        assert_eq!(token_values(&out), token_values(src), "{out}");
        assert_eq!(format_source(&out).text, out, "idempotent");
    }

    #[test]
    fn enum_variants_break_one_per_line() {
        // `std::ser::JsonError` before this kind existed: nine variants
        // crammed onto one line at the wrong visual level, payload commas
        // indistinguishable from variant separators.
        let src = r#"pub mod m {
    pub enum JsonError { BufferFull, InvalidValue, DepthLimit }
    pub enum Pair { First(u64, u64), Second { x: u64, y: u64 } }
}
"#;
        let out = format_source(src).text;
        assert!(
            out.contains("pub enum JsonError {\n        BufferFull,\n        InvalidValue,\n        DepthLimit\n    }"),
            "{out}"
        );
        // Payload commas do not break; a struct-variant stays a literal.
        assert!(out.contains("First(u64, u64),\n"), "{out}");
        assert!(out.contains("Second { x: u64, y: u64 }"), "{out}");
        assert_eq!(token_values(&out), token_values(src), "{out}");
        assert_eq!(format_source(&out).text, out, "idempotent");
    }

    #[test]
    fn attribute_after_closing_brace_starts_own_line() {
        // `} #[example(...)]` glued the next item's attribute to the
        // previous item's closing brace (`std::ser` inside `pub mod`).
        let src = r##"pub mod m {
    pub fn f(x: u64) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) {
        x
    } #[example(r"pub fn main() -> i64 { 0 }")]
    pub fn g(x: u64) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) {
        x
    }
}
"##;
        let out = format_source(src).text;
        assert!(!out.contains("} #["), "attribute glued after brace:\n{out}");
        assert!(out.contains("    }\n    #[example("), "{out}");
        assert_eq!(token_values(&out), token_values(src), "{out}");
        assert_eq!(format_source(&out).text, out, "idempotent");
    }
}
