//! Builtin formatting forms (SPEC §3.4, §12.2): `format!`, `print!`,
//! `println!`, `eprint!`, `eprintln!`.
//!
//! These are not user macros. This module performs the compile-time part the
//! specification places at the literal: the first argument must be a string
//! literal, its placeholders are parsed, and the placeholder count must equal
//! the argument count. Violations are `E1002/FMT_SPEC` (malformed literal or
//! non-literal first argument) and `E1002/FMT_ARITY` (count mismatch), both at
//! the literal's span.
//!
//! Lowering of a valid call to a `String` assembly over `core::fmt::Display`
//! and `Debug` is not implemented yet (D-35): `lattice-expand` reports a
//! recognised, validated call as `E1003/BUILTIN_UNLOWERED` instead of guessing.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::span::Span;
use lattice_ast::surface::TokenTree;
use lattice_ast::tok::{Punct, Token, TokenKind};

/// The five builtin invocation forms of §3.4.
pub const BUILTIN_FORMS: &[&str] = &["format", "print", "println", "eprint", "eprintln"];

/// Whether `name` is one of the builtin forms (declaring a user macro or
/// syntax with such a name is `E1004/SHADOW_BUILTIN`).
pub fn is_builtin(name: &str) -> bool {
    BUILTIN_FORMS.contains(&name)
}

/// One piece of a format literal: a literal run, or a hole with its mode.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Segment {
    /// Literal text, with `{{`/`}}` already unescaped.
    Text(String),
    /// `{}` — rendered through `core::fmt::Display` (§12.2).
    Display,
    /// `{:?}` — rendered through `core::fmt::Debug` (§12.2).
    Debug,
}

/// Split a format literal into literal runs and holes, or say why it is
/// malformed.
///
/// `{}` and `{:?}` are placeholders; `{{` and `}}` are literal braces. Any
/// other brace content, a lone `{` or `}`, or an unterminated placeholder is
/// rejected (§3.4). Adjacent literal runs never occur: text between two holes is
/// one `Text` segment, and text before or after a hole is one `Text` segment
/// (possibly empty, in which case it is dropped).
pub fn segments(fmt: &str) -> Result<Vec<Segment>, String> {
    let mut out: Vec<Segment> = Vec::new();
    let mut run = String::new();
    let flush = |run: &mut String, out: &mut Vec<Segment>| {
        if !run.is_empty() {
            out.push(Segment::Text(std::mem::take(run)));
        }
    };
    let mut chars = fmt.chars().peekable();
    while let Some(c) = chars.next() {
        match c {
            '{' => {
                if chars.peek() == Some(&'{') {
                    chars.next();
                    run.push('{');
                    continue;
                }
                let mut inner = String::new();
                loop {
                    match chars.next() {
                        Some('}') => break,
                        Some(ch) => inner.push(ch),
                        None => return Err("unterminated placeholder `{`".into()),
                    }
                }
                if inner.is_empty() || inner == ":?" {
                    flush(&mut run, &mut out);
                    out.push(if inner.is_empty() {
                        Segment::Display
                    } else {
                        Segment::Debug
                    });
                } else {
                    return Err(format!(
                        "unsupported placeholder `{{{inner}}}` (only `{{}}` and `{{:?}}`)"
                    ));
                }
            }
            '}' => {
                if chars.peek() == Some(&'}') {
                    chars.next();
                    run.push('}');
                } else {
                    return Err("lone `}` (write `}}` for a literal brace)".into());
                }
            }
            _ => run.push(c),
        }
    }
    flush(&mut run, &mut out);
    Ok(out)
}

/// The placeholder count of a format literal, or the reason it is malformed.
///
/// This is `segments(..)` counted: the parser needs the number at the literal,
/// the lowering needs the pieces themselves, and both must agree on what a
/// placeholder is.
pub fn placeholder_count(fmt: &str) -> Result<usize, String> {
    Ok(segments(fmt)?
        .into_iter()
        .filter(|segment| !matches!(segment, Segment::Text(_)))
        .count())
}

/// The literal and the argument token trees of a validated builtin call.
///
/// The parser has already rejected every malformed shape (§3.4), so `None`
/// here means the call reached lowering in a form the checker never accepted —
/// the caller reports it rather than guessing at an interpretation. `name` is
/// only used to decide the newline forms.
pub fn call_parts(
    name: &str,
    tokens: &[TokenTree],
) -> Option<(String, Vec<Vec<TokenTree>>)> {
    let newline_form = matches!(name, "println" | "eprintln");
    if tokens.is_empty() {
        // `println!()`/`eprintln!()` print the newline alone.
        return newline_form.then(|| (String::new(), Vec::new()));
    }
    let (TokenTree::Leaf(first), rest) = tokens.split_first()? else {
        return None;
    };
    let TokenKind::Str(text) = &first.kind else {
        return None;
    };
    if rest.is_empty() {
        return Some((text.clone(), Vec::new()));
    }
    let (TokenTree::Leaf(comma), after) = rest.split_first()? else {
        return None;
    };
    if !matches!(comma.kind, TokenKind::P(Punct::Comma)) {
        return None;
    }
    let args = split_args(after).ok()?;
    Some((text.clone(), args))
}

/// Split the argument token trees at top-level commas. A trailing comma is
/// allowed; an empty argument between commas is not.
pub fn split_args(rest: &[TokenTree]) -> Result<Vec<Vec<TokenTree>>, Span> {
    let mut args: Vec<Vec<TokenTree>> = vec![Vec::new()];
    for (index, tt) in rest.iter().enumerate() {
        let is_comma = matches!(
            tt,
            TokenTree::Leaf(t) if matches!(t.kind, TokenKind::P(Punct::Comma))
        );
        if is_comma {
            let previous_was_comma = index > 0
                && matches!(
                    &rest[index - 1],
                    TokenTree::Leaf(Token {
                        kind: TokenKind::P(Punct::Comma),
                        ..
                    })
                );
            if index == 0 || previous_was_comma {
                return Err(tt.span());
            }
            args.push(Vec::new());
        } else {
            if matches!(
                tt,
                TokenTree::Leaf(Token {
                    kind: TokenKind::P(Punct::Semi),
                    ..
                })
            ) {
                return Err(tt.span());
            }
            args.last_mut().unwrap().push(tt.clone());
        }
    }
    if args.last().is_some_and(|a| a.is_empty()) {
        args.pop();
    }
    if let Some(bad) = args.iter().position(|a| a.is_empty()) {
        // An empty slot between commas, or a leading comma.
        let span = rest.get(bad).map(|t| t.span()).unwrap_or_default();
        return Err(span);
    }
    Ok(args)
}

/// Validate one builtin call. `name` is the form, `tokens` its delimited
/// contents, `span` the call site.
pub fn check_call(name: &str, tokens: &[TokenTree], span: Span) -> Vec<Diagnostic> {
    check_call_with_context(name, tokens, span, false, false)
}

/// Context-aware variant used by the parser. Format arguments are parsed with
/// the same contract and struct-literal context as the surrounding expression.
pub fn check_call_with_context(
    name: &str,
    tokens: &[TokenTree],
    span: Span,
    in_contract: bool,
    no_struct_lit: bool,
) -> Vec<Diagnostic> {
    let mut out = Vec::new();
    let newline_form = matches!(name, "println" | "eprintln");
    if tokens.is_empty() {
        // `println!()` / `eprintln!()` print the newline alone; the other
        // forms require their literal.
        if !newline_form {
            out.push(
                Diagnostic::new(
                    ErrorCode::Parse,
                    span,
                    format!("`{name}!` requires a format string literal as its first argument (SPEC §3.4)"),
                )
                .with_subcode("FMT_SPEC"),
            );
        }
        return out;
    }
    let (lit, rest) = match tokens.split_first() {
        Some((TokenTree::Leaf(t), rest)) => {
            match &t.kind {
                TokenKind::Str(s) => ((s.clone(), t.span), rest),
                _ => {
                    out.push(
                    Diagnostic::new(
                        ErrorCode::Parse,
                        t.span,
                        format!("`{name}!` requires a string literal as its first argument (SPEC §3.4)"),
                    )
                    .with_subcode("FMT_SPEC"),
                );
                    return out;
                }
            }
        }
        _ => {
            out.push(
                Diagnostic::new(
                    ErrorCode::Parse,
                    span,
                    format!(
                        "`{name}!` requires a string literal as its first argument (SPEC §3.4)"
                    ),
                )
                .with_subcode("FMT_SPEC"),
            );
            return out;
        }
    };
    let (text, lit_span) = lit;
    let placeholders = match placeholder_count(&text) {
        Ok(n) => n,
        Err(why) => {
            out.push(
                Diagnostic::new(
                    ErrorCode::Parse,
                    lit_span,
                    format!("malformed format string in `{name}!`: {why} (SPEC §3.4)"),
                )
                .with_subcode("FMT_SPEC"),
            );
            return out;
        }
    };
    // After the literal: either nothing, or `,` followed by the arguments.
    let args = if rest.is_empty() {
        Vec::new()
    } else {
        match rest.split_first() {
            Some((TokenTree::Leaf(t), after)) if matches!(t.kind, TokenKind::P(Punct::Comma)) => {
                match split_args(after) {
                    Ok(a) => a,
                    Err(sp) => {
                        out.push(
                            Diagnostic::new(
                                ErrorCode::Parse,
                                sp,
                                format!("empty argument in `{name}!` (SPEC §3.4)"),
                            )
                            .with_subcode("FMT_SPEC"),
                        );
                        return out;
                    }
                }
            }
            _ => {
                let sp = rest.first().map_or(lit_span, |t| t.span());
                out.push(
                    Diagnostic::new(
                        ErrorCode::Parse,
                        sp,
                        format!("expected `,` after the format string in `{name}!` (SPEC §3.4)"),
                    )
                    .with_subcode("FMT_SPEC"),
                );
                return out;
            }
        }
    };
    if let Some(sp) = args
        .iter()
        .find_map(|arg| crate::parser::validate_expr_tokens(arg, in_contract, no_struct_lit))
    {
        out.push(
            Diagnostic::new(
                ErrorCode::Parse,
                sp,
                format!(
                    "invalid expression or missing `,` between arguments in `{name}!` (SPEC §3.4)"
                ),
            )
            .with_subcode("FMT_SPEC"),
        );
        return out;
    }
    if args.len() != placeholders {
        out.push(
            Diagnostic::new(
                ErrorCode::Parse,
                lit_span,
                format!(
                    "`{name}!` format string has {placeholders} placeholder(s) but {} argument(s) were given (SPEC §3.4)",
                    args.len()
                ),
            )
            .with_subcode("FMT_ARITY"),
        );
    }
    out
}

#[cfg(test)]
mod tests {
    use super::placeholder_count;

    #[test]
    fn placeholders_and_escaped_braces() {
        assert_eq!(placeholder_count("a {} b {:?}"), Ok(2));
        assert_eq!(placeholder_count("{{x}} {}"), Ok(1));
        assert_eq!(placeholder_count("no holes"), Ok(0));
    }

    #[test]
    fn malformed_strings_are_rejected() {
        assert!(placeholder_count("{x}").is_err());
        assert!(placeholder_count("{:x}").is_err());
        assert!(placeholder_count("lone } brace").is_err());
        assert!(placeholder_count("open {").is_err());
    }
}
