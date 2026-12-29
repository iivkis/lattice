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
    /// Report the type normal form (`docs/TYPES.md` §3 B): composite type text
    /// over the token budget, and the same composite type written twice in one
    /// module. Reporting only — naming a type is a rewrite with its own proof
    /// obligation, and it is not this mode yet.
    pub types: bool,
}

impl Options {
    pub fn any(self) -> bool {
        self.derived || self.contracts || self.types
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

/// One finding of the type normal form check.
#[derive(Clone, Debug)]
pub struct TypeFinding {
    pub line: u32,
    pub kind: TypeFindingKind,
    /// The type as written, whitespace normalised.
    pub text: String,
    /// Tokens in the type expression.
    pub tokens: usize,
    /// How many times this exact type is written in the file.
    pub repeats: usize,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TypeFindingKind {
    /// Longer than the budget: it needs a name.
    Bloat,
    /// The same composite type is written more than once: one fact, one place.
    Repeat,
}

/// The budget on type text, in tokens (`docs/TYPES.md` §3 B).
pub const TYPE_BUDGET: usize = 24;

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
    /// Type normal form findings (`--types`).
    pub types: Vec<TypeFinding>,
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
            types: Vec::new(),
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
    let types = if opts.types {
        type_findings(src, &tokens, &parsed.program.items)
    } else {
        Vec::new()
    };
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
        types,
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

/// The type normal form check: every type in a signature or a field is either
/// atomic or a name, so the two ways of failing are "too long to read" and
/// "written more than once".
fn type_findings(
    src: &str,
    tokens: &[Token],
    items: &[lattice_ast::surface::Item],
) -> Vec<TypeFinding> {
    use lattice_ast::surface::{ItemKind, Type};
    let mut seen: Vec<(String, u32, usize)> = Vec::new();
    let push = |src: &str, tokens: &[Token], ty: &Type, seen: &mut Vec<(String, u32, usize)>| {
        let spellings = type_spellings(src, tokens, ty.span);
        let n = spellings.len();
        // `docs/TYPES.md` §3 B: a signature is atomic or a name. The atomic
        // forms are exactly the ones the language gives a literal notation for,
        // so they are never "a wall" and never a finding.
        let atomic = matches!(
            spellings.first().map(|s| s.as_str()),
            Some("&") | Some("[") | Some("Arr") | Some("Vec") | Some("String") | Some("&str")
        );
        if n < 4 || atomic {
            return;
        }
        let text = spellings.join(" ");
        match seen.iter_mut().find(|(t, _, _)| *t == text) {
            Some(entry) => entry.2 += 1,
            None => seen.push((text, line_of(src, ty.span.start), 1)),
        }
    };
    for item in items {
        match &item.kind {
            ItemKind::Fn(f) => {
                for p in &f.params {
                    if let Some(t) = p.ty() {
                        push(src, tokens, t, &mut seen);
                    }
                }
                if let Some(r) = &f.ret {
                    for c in &r.components {
                        push(src, tokens, &c.ty, &mut seen);
                    }
                }
            }
            ItemKind::Struct(st) => {
                for field in &st.fields {
                    push(src, tokens, &field.ty, &mut seen);
                }
            }
            ItemKind::Enum(en) => {
                for variant in &en.variants {
                    for t in &variant.payload {
                        push(src, tokens, t, &mut seen);
                    }
                }
            }
            ItemKind::Trait(tr) => {
                if let Some(eff) = &tr.clauses.eff {
                    let _ = eff;
                }
                for it in &tr.items {
                    if let lattice_ast::surface::TraitItem::Fn(f) = it {
                        for p in &f.params {
                            if let Some(t) = p.ty() {
                                push(src, tokens, t, &mut seen);
                            }
                        }
                        if let Some(r) = &f.ret {
                            for c in &r.components {
                                push(src, tokens, &c.ty, &mut seen);
                            }
                        }
                    }
                }
            }
            ItemKind::Impl(im) => {
                for it in &im.items {
                    if let lattice_ast::surface::ImplItem::Fn(f) = it {
                        for p in &f.params {
                            if let Some(t) = p.ty() {
                                push(src, tokens, t, &mut seen);
                            }
                        }
                        if let Some(r) = &f.ret {
                            for c in &r.components {
                                push(src, tokens, &c.ty, &mut seen);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    for (text, line, repeats) in seen {
        let n = text.split_whitespace().count();
        if n > TYPE_BUDGET {
            out.push(TypeFinding {
                line,
                kind: TypeFindingKind::Bloat,
                text,
                tokens: n,
                repeats,
            });
        } else if repeats > 1 {
            out.push(TypeFinding {
                line,
                kind: TypeFindingKind::Repeat,
                text,
                tokens: n,
                repeats,
            });
        }
    }
    out
}

/// The spellings of a *type*: the tokens from the type's start up to the first
/// separator at bracket depth zero.
///
/// The parser's type spans run past the type (into the following `,`, `)` or
/// clause), so a plain slice of the span reports `&mut Self ,` as the type —
/// which is why the walk stops at the first depth-zero `,`/`)`/`>` instead. A
/// `)` or `,` *inside* brackets belongs to the type (tuple, `Arr[T, n]`), so the
/// depth is tracked rather than the spelling.
fn type_spellings(src: &str, tokens: &[Token], span: Span) -> Vec<String> {
    let mut out = Vec::new();
    let mut depth: i32 = 0;
    for t in tokens
        .iter()
        .filter(|t| t.span.start >= span.start && t.span.start < span.end)
    {
        let text = src
            [(t.span.start as usize).min(src.len())..(t.span.end as usize).min(src.len())]
            .to_string();
        match text.as_str() {
            "[" | "(" => depth += 1,
            "]" | ")" => {
                if depth == 0 {
                    break;
                }
                depth -= 1;
            }
            "," if depth == 0 => break,
            "requires" | "ensures" | "eff" | "cost" | "where" | "{" | "derived" if depth == 0 => {
                break
            }
            _ => {}
        }
        out.push(text);
    }
    out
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
    for f in &outcome.types {
        let what = match f.kind {
            TypeFindingKind::Bloat => format!("type is {} tokens (budget {TYPE_BUDGET})", f.tokens),
            TypeFindingKind::Repeat => format!("type is written {} times in this file", f.repeats),
        };
        out.push_str(&format!(
            "{path}:{}: type `{}` — {what}; name it with a `type` alias (docs/TYPES.md §3 B)\n",
            f.line, f.text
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
        types: false,
    };
    const CONTRACTS: Options = Options {
        derived: false,
        contracts: true,
        types: false,
    };
    const BOTH: Options = Options {
        derived: true,
        contracts: true,
        types: false,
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
    fn the_type_normal_form_reports_repeats_and_bloat_but_not_atomic_types() {
        let src = "pub struct S {\n  a: Result[(), Self::Error],\n  b: Result[(), Self::Error],\n  c: &[u8],\n  d: &[u8],\n}\n";
        let out = rewrite(
            src,
            Options {
                types: true,
                ..Options::default()
            },
        );
        let repeats: Vec<&TypeFinding> = out
            .types
            .iter()
            .filter(|f| f.kind == TypeFindingKind::Repeat)
            .collect();
        assert_eq!(repeats.len(), 1, "{:?}", out.types);
        assert_eq!(repeats[0].text, "Result [ ( ) , Self :: Error ]");
        assert_eq!(repeats[0].repeats, 2);
        // `&[u8]` is atomic in `docs/TYPES.md` §3 B: no finding for it.
        assert!(
            !out.types.iter().any(|f| f.text.contains("u8")),
            "{:?}",
            out.types
        );
    }

    #[test]
    fn a_type_over_the_budget_is_reported_as_bloat() {
        let src = "pub struct S {\n  a: (u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64, u64),\n}\n";
        let out = rewrite(
            src,
            Options {
                types: true,
                ..Options::default()
            },
        );
        assert!(
            out.types.iter().any(|f| f.kind == TypeFindingKind::Bloat),
            "{:?}",
            out.types
        );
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
