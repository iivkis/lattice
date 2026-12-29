//! `lat format --derived` / `--contracts`: the parts of a function that the
//! pipeline already knows, written into the source (`docs/TYPES.md` §3 D/E,
//! `DEVIATIONS.md` D-118).
//!
//! Two rules decide everything here, and both are rejections rather than
//! guesses:
//!
//! * **A body becomes `derived;` only when the contract *defines* the result**
//!   and the body is that term, character for character after whitespace
//!   normalisation. That is the same boundary `derived;` itself has
//!   (`lattice-expand/src/lower.rs::derived_body`, `DEVIATIONS.md` D-73): one
//!   `ensures ret == e`, and no second definition. A contract that merely
//!   *constrains* the result (`ret >= x`) is not a body, so nothing is replaced.
//! * **A missing clause is written as `true`, never as something stronger.** The
//!   absence of `requires`/`ensures` means exactly "no obligation"; writing
//!   `true` makes that visible and changes nothing, which is why the rewritten
//!   program must have the same SSMF and pass the same `lat check`. Anything
//!   derived from the body's obligations would be a new claim (`docs/TYPES.md`
//!   §3 D tier 2/3), and it is not this mode.
//!
//! The rewrite is a pure function of `(source, options)`: no file system, no
//! expansion, no solver. `lat format --check --derived --contracts` therefore
//! answers "would this file change" without touching anything, and running it
//! twice answers "no" the second time.

use lattice_ast::span::Span;
use lattice_ast::surface::{BinOp, Block, ExprKind, FnDecl, ItemKind};
use lattice_ast::tok::Token;

/// Which rewrites to apply.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Options {
    /// Replace a body that *is* the term its contract defines with `derived;`.
    pub derived: bool,
    /// Write `requires true` / `ensures true` where the clause is absent.
    pub contracts: bool,
}

impl Options {
    pub fn any(self) -> bool {
        self.derived || self.contracts
    }
}

/// What a change is, so the report says *why* the line moved.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ChangeKind {
    /// A body was replaced by `derived;`.
    Derived,
    /// A `requires true` line was inserted.
    Requires,
    /// An `ensures true` line was inserted.
    Ensures,
}

impl ChangeKind {
    pub fn name(self) -> &'static str {
        match self {
            ChangeKind::Derived => "derived",
            ChangeKind::Requires => "requires",
            ChangeKind::Ensures => "ensures",
        }
    }
}

/// One edit, reported by `--check` and applied by `--write`.
#[derive(Clone, Debug)]
pub struct Change {
    pub kind: ChangeKind,
    /// 1-based line the edit happens on, in the *original* file.
    pub line: u32,
    /// The function being changed.
    pub function: String,
    /// Human-readable reason, naming the clause the change follows from.
    pub why: String,
}

/// The result of a rewrite: the new text and what changed.
pub struct Outcome {
    pub text: String,
    pub changes: Vec<Change>,
    /// Functions the mode looked at and deliberately left alone, with the
    /// reason. Reported so "we did not touch it" is a statement, not a silence.
    pub skipped: Vec<String>,
    /// Set when the file does not parse: nothing is rewritten then, because a
    /// formatter may not edit what it cannot read.
    pub refused: Option<String>,
}

struct Edit {
    start: u32,
    end: u32,
    replacement: String,
    changes: Vec<Change>,
}

/// Rewrite `src` according to `opts`.
pub fn rewrite(src: &str, opts: Options) -> Outcome {
    let parsed = lattice_parser::parse_program(0, src);
    if let Some(d) = parsed.diagnostics.first() {
        return Outcome {
            text: src.to_string(),
            changes: Vec::new(),
            skipped: Vec::new(),
            refused: Some(format!(
                "line {}: {}",
                line_of(src, d.span.start),
                d.message
            )),
        };
    }
    let (tokens, _) = lattice_parser::lex(src);
    let mut edits: Vec<Edit> = Vec::new();
    let mut skipped: Vec<String> = Vec::new();
    for item in &parsed.program.items {
        let ItemKind::Fn(decl) = &item.kind else {
            continue;
        };
        plan_fn(src, &tokens, decl, opts, &mut edits, &mut skipped);
    }
    edits.sort_by_key(|e| e.start);
    let mut text = src.to_string();
    for edit in edits.iter().rev() {
        let (a, b) = (edit.start as usize, edit.end as usize);
        text.replace_range(a..b, &edit.replacement);
    }
    Outcome {
        text,
        changes: edits.into_iter().flat_map(|e| e.changes).collect(),
        skipped,
        refused: None,
    }
}

fn plan_fn(
    src: &str,
    tokens: &[Token],
    decl: &FnDecl,
    opts: Options,
    edits: &mut Vec<Edit>,
    skipped: &mut Vec<String>,
) {
    let name = decl.name.name.clone();
    // `derived;` is decided first: it replaces the body, and a body that is
    // replaced needs no clause of its own.
    if opts.derived && !decl.derived {
        match derivable(src, tokens, decl) {
            Ok(()) => {
                let body: &Block = &decl.body;
                // Cut at the block's closing brace, not at `body.span.end`: the
                // parser's spans run to the start of the next item, so a slice by
                // span would swallow the blank line and the next `fn` with it.
                let start = body.span.start as usize;
                let region = &src[start..(body.span.end as usize).min(src.len())];
                let Some(close) = region.rfind('}') else {
                    skipped.push(format!("{name}: body has no closing brace to replace"));
                    return;
                };
                edits.push(Edit {
                    start: start as u32,
                    end: (start + close + 1) as u32,
                    replacement: "derived;".to_string(),
                    changes: vec![Change {
                        kind: ChangeKind::Derived,
                        line: line_of(src, body.span.start),
                        function: name.clone(),
                        why: "the body is the term `ensures ret == e` defines, so the \
                              contract already supplies it"
                            .to_string(),
                    }],
                });
            }
            Err(why) => skipped.push(format!("{name}: body kept, {why}")),
        }
    }
    if !opts.contracts {
        return;
    }
    let mut lines: Vec<&'static str> = Vec::new();
    if decl.clauses.requires.is_empty() {
        lines.push("requires true");
    }
    if decl.clauses.ensures.is_empty() {
        // A `derived;` function is defined by `ensures ret == e`; an empty
        // `ensures true` would say nothing and is still a clause, so it is added
        // only where it cannot confuse the definition (it never can: `true` is
        // not a definition), and the order stays requires-then-ensures.
        lines.push("ensures true");
    }
    if lines.is_empty() {
        return;
    }
    let Some(at) = clause_anchor(
        src,
        decl,
        lines.len() == 1 && lines[0].starts_with("ensures"),
    ) else {
        skipped.push(format!(
            "{name}: clause anchor not found, contracts left as written"
        ));
        return;
    };
    let indent = format!("{}  ", leading_ws(src, decl.span.start));
    let mut replacement = String::new();
    for l in &lines {
        replacement.push_str(&indent);
        replacement.push_str(l);
        replacement.push('\n');
    }
    let mut changes = Vec::new();
    for l in &lines {
        let (kind, why) = if l.starts_with("requires") {
            (
                ChangeKind::Requires,
                "no `requires` clause is written; its absence already means `true`, and \
                 the contract is now visible",
            )
        } else {
            (
                ChangeKind::Ensures,
                "no `ensures` clause is written; its absence already means `true`, and \
                 the contract is now visible",
            )
        };
        changes.push(Change {
            kind,
            line: line_of(src, at),
            function: name.clone(),
            why: why.to_string(),
        });
    }
    edits.push(Edit {
        start: at,
        end: at,
        replacement,
        changes,
    });
}

/// `Ok(())` when this function's body is exactly the term its contract defines.
fn derivable(src: &str, tokens: &[Token], decl: &FnDecl) -> Result<(), String> {
    if decl.is_async || decl.is_unsafe || decl.is_stream || decl.chor.is_some() {
        return Err("the declaration is not a plain `fn`".to_string());
    }
    if !decl.state.is_empty() {
        return Err("`stream fn` state is not a body".to_string());
    }
    let mut defined: Option<&lattice_ast::surface::Expr> = None;
    for clause in &decl.clauses.ensures {
        let ExprKind::Binary {
            op: BinOp::Eq,
            lhs,
            rhs,
        } = &clause.kind
        else {
            continue;
        };
        if !is_ret(lhs) {
            continue;
        }
        if defined.is_some() {
            return Err("more than one `ensures ret == e` defines the result".to_string());
        }
        defined = Some(rhs);
    }
    let Some(term) = defined else {
        return Err("no `ensures ret == e` defines the result".to_string());
    };
    let Block { stmts, tail, .. } = &decl.body;
    if !stmts.is_empty() {
        return Err("the body has statements, so it is not one term".to_string());
    }
    let Some(tail) = tail else {
        return Err("the body has no tail expression".to_string());
    };
    let a = spellings(src, tokens, tail.span);
    let b = spellings(src, tokens, term.span);
    if a != b {
        return Err(format!(
            "the body is `{}`, the contract defines `{}`",
            a.join(" "),
            b.join(" ")
        ));
    }
    Ok(())
}

fn is_ret(expr: &lattice_ast::surface::Expr) -> bool {
    match &expr.kind {
        ExprKind::Path { path, args } => {
            args.is_empty() && path.segments.len() == 1 && path.segments[0].name == "ret"
        }
        _ => false,
    }
}

/// The byte offset before which the missing clauses are inserted: the start of
/// the first clause line that is not a `requires`/`ensures` — `eff`, `cost`,
/// `where`, the body, or `derived;`.
fn clause_anchor(src: &str, decl: &FnDecl, ensure_only: bool) -> Option<u32> {
    let start = decl.span.start as usize;
    let end = (decl.body.span.start as usize).max(start).min(src.len());
    let mut line_start = start;
    for (i, ch) in src[start..end].char_indices() {
        if ch == '\n' {
            let line_end = start + i;
            let line = src[line_start..line_end].trim_start();
            if starts_clause(line, ensure_only) {
                return Some(line_start as u32);
            }
            line_start = line_end + 1;
        }
    }
    // A one-line header: everything is on the `fn` line.
    let line = src[line_start..end].trim_start();
    if starts_clause(line, ensure_only) {
        return Some(line_start as u32);
    }
    None
}

/// Where a missing clause goes: before the first clause line that must follow
/// it. `requires` precedes `ensures`, so inserting `requires true` starts the
/// clause region, while `ensures true` goes before `eff`/`cost`/the body.
fn starts_clause(line: &str, ensure_only: bool) -> bool {
    let keys: &[&str] = if ensure_only {
        &["ensures", "eff", "cost", "where", "derived;", "{"]
    } else {
        &[
            "requires", "ensures", "eff", "cost", "where", "derived;", "{",
        ]
    };
    keys.iter().any(|k| line.starts_with(k))
}

fn leading_ws(src: &str, at: u32) -> String {
    let at = at as usize;
    let start = src[..at].rfind('\n').map(|i| i + 1).unwrap_or(0);
    src[start..at]
        .chars()
        .take_while(|c| *c == ' ' || *c == '\t')
        .collect()
}

/// The spellings of the tokens that start inside `span`, with the clause
/// punctuation that can only ever *follow* an expression removed from the end.
///
/// The comparison is deliberately done on tokens and not on AST nodes: the
/// parser's expression spans reach the end of the enclosing clause line, so a
/// slice of the text would compare `x + x` against `x + x }`. Tokens have a
/// second property here that matters more than convenience — a formatter that
/// drops a body must be *conservative*, and comparing spellings is the strictest
/// cheap test: `x + x` and `(x + x)` differ, so nothing is folded on a hunch.
fn spellings(src: &str, tokens: &[Token], span: Span) -> Vec<String> {
    let mut out: Vec<String> = tokens
        .iter()
        .filter(|t| t.span.start >= span.start && t.span.start < span.end)
        .map(|t| {
            src[(t.span.start as usize).min(src.len())..(t.span.end as usize).min(src.len())]
                .to_string()
        })
        .collect();
    while let Some(last) = out.last() {
        match last.as_str() {
            "}" | ";" | "eff" | "cost" | "where" | "requires" | "ensures" | "derived" => {
                out.pop();
            }
            _ => break,
        }
    }
    out
}

fn line_of(src: &str, at: u32) -> u32 {
    let at = (at as usize).min(src.len());
    1 + src[..at].matches('\n').count() as u32
}

/// `--check`/`--write` output for one file, shared by the CLI and the tests.
pub fn report(path: &str, outcome: &Outcome, include_skips: bool) -> String {
    let mut out = String::new();
    if let Some(why) = &outcome.refused {
        out.push_str(&format!("{path}: not rewritten — {why}\n"));
        return out;
    }
    for c in &outcome.changes {
        out.push_str(&format!(
            "{path}:{}: {} `{}` — {}\n",
            c.line,
            c.kind.name(),
            c.function,
            c.why
        ));
    }
    if include_skips {
        for s in &outcome.skipped {
            out.push_str(&format!("{path}: skip — {s}\n"));
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const DERIVED: Options = Options {
        derived: true,
        contracts: false,
    };
    const CONTRACTS: Options = Options {
        derived: false,
        contracts: true,
    };
    const BOTH: Options = Options {
        derived: true,
        contracts: true,
    };

    const DOUBLED: &str = "pub fn doubled(x: u64) -> ret: u64\n  requires x <= 1000u64\n  ensures ret == x + x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x + x\n}\n";

    #[test]
    fn a_body_that_is_the_term_the_contract_defines_becomes_derived() {
        let out = rewrite(DOUBLED, DERIVED);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 1);
        assert_eq!(out.changes[0].kind, ChangeKind::Derived);
        assert!(
            out.text.ends_with("mem = 0)\nderived;\n"),
            "the body block is gone and `derived;` stands where it was: {:?}",
            out.text
        );
        // Everything else is byte-identical: the rewrite is a splice, not a
        // reprint.
        assert!(out.text.starts_with("pub fn doubled(x: u64) -> ret: u64\n  requires x <= 1000u64\n  ensures ret == x + x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n"), "{}", out.text);
    }

    #[test]
    fn a_contract_that_only_constrains_the_result_keeps_the_body() {
        let src = "pub fn at_least(x: u64) -> ret: u64\n  requires x <= 1000u64\n  ensures ret >= x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n";
        let out = rewrite(src, DERIVED);
        assert!(out.changes.is_empty());
        assert_eq!(out.text, src);
        assert!(
            out.skipped
                .iter()
                .any(|s| s.contains("no `ensures ret == e`")),
            "{:?}",
            out.skipped
        );
    }

    #[test]
    fn a_different_body_is_not_folded_into_the_contract() {
        let src = "pub fn twice(x: u64) -> ret: u64\n  requires x <= 1000u64\n  ensures ret == x + x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x * 2u64\n}\n";
        let out = rewrite(src, DERIVED);
        assert!(out.changes.is_empty());
        assert_eq!(out.text, src);
        assert!(
            out.skipped.iter().any(|s| s.contains("the body is")),
            "{:?}",
            out.skipped
        );
    }

    #[test]
    fn two_defining_clauses_are_ambiguous_and_change_nothing() {
        let src = "pub fn twice(x: u64) -> ret: u64\n  requires x <= 1000u64\n  ensures ret == x + x\n  ensures ret == 2u64 * x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x + x\n}\n";
        let out = rewrite(src, DERIVED);
        assert!(out.changes.is_empty());
        assert!(
            out.skipped.iter().any(|s| s.contains("more than one")),
            "{:?}",
            out.skipped
        );
    }

    #[test]
    fn a_missing_clause_is_written_as_true_and_never_stronger() {
        let src = "pub fn id_u64(v: u64) -> u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  v\n}\n";
        let out = rewrite(src, CONTRACTS);
        assert_eq!(out.changes.len(), 2, "{:?}", out.changes);
        assert!(
            out.text
                .contains("  requires true\n  ensures true\n  eff()"),
            "{}",
            out.text
        );
    }

    #[test]
    fn requires_goes_before_ensures_when_only_ensures_is_written() {
        let src = "pub fn at_least(x: u64) -> ret: u64\n  ensures ret >= x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n";
        let out = rewrite(src, CONTRACTS);
        assert_eq!(out.text, "pub fn at_least(x: u64) -> ret: u64\n  requires true\n  ensures ret >= x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n", "{}", out.text);
    }

    #[test]
    fn both_modes_together_are_idempotent() {
        let once = rewrite(DOUBLED, BOTH);
        assert!(once.text.contains("derived;"), "{}", once.text);
        let twice = rewrite(&once.text, BOTH);
        assert!(twice.changes.is_empty(), "{:?}", twice.changes);
        assert_eq!(twice.text, once.text);
    }

    #[test]
    fn a_file_that_does_not_parse_is_not_touched() {
        let src = "pub fn broken( -> u64 { 1 }\n";
        let out = rewrite(src, BOTH);
        assert!(out.changes.is_empty());
        assert_eq!(out.text, src);
        assert!(out.refused.is_some());
    }
}
