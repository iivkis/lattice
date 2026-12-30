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

/// Punctuation that never has a space after it.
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
            | Punct::Lt
            | Punct::Gt
    ) || p == Punct::LParen
}

/// The suffixed spelling of an integer token, when one denotes exactly its
/// value (`--sizes`): the largest unit — binary byte units first, then the
/// decimal powers of 1000 — that divides the value with a quotient below
/// 1000. A non-integer quotient is never written (`1500` stays `1500`), an
/// already-typed or hexadecimal literal is left alone (a scale suffix cannot
/// combine with a type suffix, and a hex literal is a bit pattern, not a size).
fn scaled_int(value: i128, suffix: &Option<String>, text: &str) -> Option<String> {
    if suffix.is_some() || value <= 0 || text.starts_with("0x") || text.starts_with("0X") {
        return None;
    }
    const UNITS: &[(i128, &str)] = &[
        (1 << 30, "GiB"),
        (1_000_000_000, "G"),
        (1 << 20, "MiB"),
        (1_000_000, "M"),
        (1 << 10, "KiB"),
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
        TokenKind::Str(s) => format!("{s:?}"),
        TokenKind::ByteStr(b) => format!("b{:?}", String::from_utf8_lossy(b)),
        TokenKind::Char(c) => format!("{c:?}").replace('"', "'"),
        TokenKind::HashLit(h) => format!("#{h}"),
        TokenKind::HashIdent(h) => format!("#{h}"),
        TokenKind::P(p) => p.as_str().to_string(),
    })
}

/// Format `src` with the default options (whitespace only).
pub fn format_source(src: &str) -> Formatted {
    format_source_with(src, FormatOptions::default())
}

/// Format `src`: whitespace canonicalisation, plus whatever `opts` allows.
pub fn format_source_with(src: &str, opts: FormatOptions) -> Formatted {
    let (toks, diags) = lex(src);
    let mut out = String::new();
    let mut indent = 0usize;
    let mut prev: Option<&Token> = None;
    let mut at_line_start = true;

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
    for tok in &toks {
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
        // A closing brace returns to the enclosing level before printing.
        if p == Some(Punct::RBrace) {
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
            Some(prev_tok)
                if p == Some(Punct::LParen)
                    && matches!(prev_tok.kind, TokenKind::Ident(_) | TokenKind::HashIdent(_)) =>
            {
                false
            }
            None => false,
            Some(prev_tok) => {
                let prev_p = match &prev_tok.kind {
                    TokenKind::P(p) => Some(*p),
                    _ => None,
                };
                match (prev_p, p) {
                    // `(` hugs the callee or the type: `f(`, `Vec[T](`.
                    (Some(a), Some(Punct::LParen)) => {
                        !matches!(
                            prev_tok.kind,
                            TokenKind::Ident(_) | TokenKind::Kw(_) | TokenKind::HashIdent(_)
                        ) || tight_right(a)
                    }
                    (Some(a), Some(b)) => !(tight_right(a) || tight_left(b)),
                    (Some(a), None) => !tight_right(a),
                    (None, Some(b)) => !tight_left(b) && !is_close(b),
                    (None, None) => true,
                }
            }
        };
        if need_space && !at_line_start && !out.ends_with('\n') && !out.ends_with(' ') {
            out.push(' ');
        }
        out.push_str(&text);

        if p == Some(Punct::Semi) {
            out.push('\n');
            at_line_start = true;
        } else if p == Some(Punct::LBrace) {
            out.push('\n');
            at_line_start = true;
            indent += 1;
        } else if p == Some(Punct::RBrace) {
            out.push('\n');
            at_line_start = true;
        } else if p == Some(Punct::Semi) {
            // already handled above
        } else if p == Some(Punct::Comma) {
            // Commas keep the line, unless the line is already long; the rule is
            // fixed at 100 columns so two runs agree.
            if out.len() - out.rfind('\n').map(|i| i + 1).unwrap_or(0) > 100 {
                out.push('\n');
                at_line_start = true;
            }
        }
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
            out.contains("1K + 1MiB + 1KiB + 4KiB + 2M + 1GiB + 2.5M"),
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
}
