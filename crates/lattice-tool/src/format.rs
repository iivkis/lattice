//! `lat fmt` — canonical formatting (§13).
//!
//! Formatting works on the **token stream**, not on the AST, so it can never
//! change meaning: it decides only where whitespace goes. The rules are fixed and
//! documented, which is what makes `format(format(x)) == format(x)` a property
//! rather than a hope.

use lattice_ast::tok::{Punct, Token, TokenKind};
use lattice_parser::lex;

/// The canonical form of a source file.
pub struct Formatted {
    pub text: String,
    /// Diagnostics the lexer produced (formatting still emits a maximal prefix).
    pub diagnostics: usize,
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

fn spell(tok: &Token) -> Option<String> {
    Some(match &tok.kind {
        TokenKind::Eof => return None,
        TokenKind::Ident(s) => s.clone(),
        TokenKind::Kw(s) => (*s).to_string(),
        TokenKind::Lifetime(s) => format!("'{s}"),
        TokenKind::Int { text, .. } => text.clone(),
        TokenKind::Float { text, .. } => text.clone(),
        TokenKind::Bool(b) => b.to_string(),
        TokenKind::Str(s) => format!("{s:?}"),
        TokenKind::ByteStr(b) => format!("b{:?}", String::from_utf8_lossy(b)),
        TokenKind::Char(c) => format!("{c:?}").replace('"', "'"),
        TokenKind::HashLit(h) => format!("#{h}"),
        TokenKind::HashIdent(h) => format!("#{h}"),
        TokenKind::P(p) => p.as_str().to_string(),
    })
}

/// Format `src`.
pub fn format_source(src: &str) -> Formatted {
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

    for tok in &toks {
        let Some(text) = spell(tok) else { continue };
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
}
