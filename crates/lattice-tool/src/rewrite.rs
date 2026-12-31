//! `lat format --derived` / `--contracts`: the parts of a function that the
//! pipeline already knows, written into the source (`docs/design/TYPES.md` §3 D/E,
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
//! * **A proof fragment that is trivial by syntax alone is not written.**
//!   A clause or loop invariant whose expression is literally `true` — or
//!   trivially so: `p -> true`, `true && true`, `!false`, a reflexive
//!   `x <= x`, `forall(..) => true` — says nothing its absence does not, so
//!   `--contracts` removes it; inside a clause that stays, the trivial
//!   parts are dropped the same way (`true && p` becomes `p`). (`assert`
//!   statements are body, not contract surface: even a trivially true one
//!   lowers to a Core op, so dropping it would change the SSMF — they stay.)
//!   Only forms decidable from the syntax qualify — no solver, no type
//!   inference — so anything whose triviality needs an actual proof stays
//!   exactly as written. What remains in the code is what changes the
//!   program; the rest is not written. Dropping changes nothing, which is
//!   why the rewritten program must have the same SSMF and pass the same
//!   `lat check`. (Until 2026-12-30 this mode wrote missing clauses as
//!   `true`; the author ruled the lines noise — absence is the canonical
//!   spelling of `true`.)
//!
//! The rewrite is a pure function of `(source, options)`: no file system, no
//! expansion, no solver. `lat format --check --derived --contracts` therefore
//! answers "would this file change" without touching anything, and running it
//! twice answers "no" the second time.

use lattice_ast::span::Span;
use lattice_ast::surface::{
    BinOp, Block, Builtin, Expr, ExprKind, FnDecl, ItemKind, Lit, Stmt, UnOp,
};
use lattice_ast::tok::{Punct, Token, TokenKind};
use lattice_expand::typeform::Kind;

/// Which rewrites to apply.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Options {
    /// Replace a body that *is* the term its contract defines with `derived;`.
    pub derived: bool,
    /// Drop the parts of contracts that are trivially true by syntax
    /// (`requires true`, `x -> true`, `true && p`, …): their absence
    /// already means `true`.
    pub contracts: bool,
    /// Report the type normal form (`docs/design/TYPES.md` §3 B): composite type text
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
    /// A `requires true` clause was dropped.
    Requires,
    /// An `ensures true` clause was dropped.
    Ensures,
    /// An `inv true` / `inv(true)` clause was dropped.
    Inv,
    /// A repeated composite type was named once and its uses replaced.
    Alias,
    /// Numeric literals were rewritten with scale suffixes (`--sizes`); the
    /// change is recorded by the caller, which owns the token formatter pass.
    Sizes,
}

impl ChangeKind {
    pub fn name(self) -> &'static str {
        match self {
            ChangeKind::Derived => "derived",
            ChangeKind::Requires => "requires",
            ChangeKind::Ensures => "ensures",
            ChangeKind::Inv => "inv",
            ChangeKind::Alias => "alias",
            ChangeKind::Sizes => "sizes",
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
    pub kind: lattice_expand::typeform::Kind,
    /// The type as written, whitespace normalised.
    pub text: String,
    /// Tokens in the type expression.
    pub tokens: usize,
    /// How many times this exact type is written in the file.
    pub repeats: usize,
    /// Type parameters the spelling mentions: the declaration takes them as its
    /// own parameters, and each occurrence is replaced by `Name[P, Q]`.
    pub params: Vec<String>,
    /// Why naming this type at module scope would not resolve, when it would
    /// not (`Self`). `None` means "aliasable".
    pub blocked: Option<String>,
    /// The byte ranges of every occurrence, in source order.
    spans: Vec<Span>,
}

/// The budget on type text, in tokens (`docs/design/TYPES.md` §3 B). It is the same
/// number `lat check` uses when no manifest raises it.
pub const TYPE_BUDGET: usize = lattice_expand::typeform::TYPE_BUDGET;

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
    if opts.types {
        plan_aliases(src, &types, &parsed.program.items, &mut edits);
    }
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
    let mut body_replaced = false;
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
                body_replaced = true;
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
    plan_contract_trims(src, tokens, decl, body_replaced, edits, skipped);
}

/// `--contracts`: what stays in the source is what changes the program.
/// A clause or loop invariant whose expression is trivially true
/// by syntax alone (`triviality`) is dropped whole — its absence already
/// means `true`; inside an expression that stays, the trivial parts are
/// dropped the same way (`true && p` → `p`). Anything stronger, or trivial
/// only with a solver's help, is left exactly as written.
fn plan_contract_trims(
    src: &str,
    tokens: &[Token],
    decl: &FnDecl,
    body_replaced: bool,
    edits: &mut Vec<Edit>,
    skipped: &mut Vec<String>,
) {
    let name = &decl.name.name;
    for (kind, kw, exprs) in [
        (ChangeKind::Requires, "requires", &decl.clauses.requires),
        (ChangeKind::Ensures, "ensures", &decl.clauses.ensures),
    ] {
        for expr in exprs {
            if triviality(expr, src, tokens) == Some(true) {
                match true_clause_removal(src, tokens, kw, expr) {
                    Some((a, b)) => edits.push(Edit {
                        start: a,
                        end: b,
                        replacement: String::new(),
                        changes: vec![Change {
                            kind,
                            line: line_of(src, a),
                            function: name.clone(),
                            why: format!(
                                "the `{kw}` clause is trivially true, which is what its \
                                 absence already means, so it is dropped, not weakened"
                            ),
                        }],
                    }),
                    None => skipped.push(format!(
                        "{name}: trivial `{kw}` clause left as written (clause span not recognised)"
                    )),
                }
            } else {
                let text = simplified_text(expr, src, tokens);
                let orig = tight_slice(src, tokens, expr);
                if text != orig {
                    edits.push(Edit {
                        start: expr.span.start,
                        end: expr_end(tokens, expr),
                        replacement: text,
                        changes: vec![Change {
                            kind,
                            line: line_of(src, expr.span.start),
                            function: name.clone(),
                            why: format!(
                                "the `{kw}` clause had a part that is trivially true or \
                                 false and changes nothing; it is dropped"
                            ),
                        }],
                    });
                }
            }
        }
    }
    // A `stream fn` header's `inv <expr>` — the parser reads it and does not
    // retain it on `FnDecl`, so its trivial form is found on the token stream
    // before the clauses proper. (Only the literal form is reachable there:
    // the expression was discarded, token adjacency is all that remains.)
    if decl.is_stream {
        if let Some((a, b)) = stream_inv_true_removal(src, tokens, decl) {
            edits.push(Edit {
                start: a,
                end: b,
                replacement: String::new(),
                changes: vec![Change {
                    kind: ChangeKind::Inv,
                    line: line_of(src, a),
                    function: name.clone(),
                    why: "`inv true` says what having no `inv` already means, so \
                          the line is dropped, not weakened"
                        .to_string(),
                }],
            });
        }
    }
    // Loop invariants and `assert`s live in the body; a body replaced by
    // `derived;` above takes them with it, and the two edits would overlap.
    if !body_replaced {
        let mut invs = Vec::new();
        collect_trivia_block(&decl.body, &mut invs);
        for inv in &invs {
            if triviality(inv, src, tokens) == Some(true) {
                match loop_inv_removal(src, tokens, inv) {
                    Some((a, b)) => edits.push(Edit {
                        start: a,
                        end: b,
                        replacement: String::new(),
                        changes: vec![Change {
                            kind: ChangeKind::Inv,
                            line: line_of(src, a),
                            function: name.clone(),
                            why: "`inv(...)` is trivially true, which is what having \
                                  no `inv` already means, so it is dropped, not weakened"
                                .to_string(),
                        }],
                    }),
                    None => skipped.push(format!(
                        "{name}: trivial `inv(...)` left as written (clause span not recognised)"
                    )),
                }
            } else {
                let text = simplified_text(inv, src, tokens);
                let orig = tight_slice(src, tokens, inv);
                if text != orig {
                    edits.push(Edit {
                        start: inv.span.start,
                        end: expr_end(tokens, inv),
                        replacement: text,
                        changes: vec![Change {
                            kind: ChangeKind::Inv,
                            line: line_of(src, inv.span.start),
                            function: name.clone(),
                            why: "`inv(...)` had a part that is trivially true or \
                                  false and changes nothing; it is dropped"
                                .to_string(),
                        }],
                    });
                }
            }
        }
    }
}

/// Whether `expr` is trivially true (`Some(true)`) or trivially false
/// (`Some(false)`) **by syntax alone** — the boundary of what `--contracts`
/// may drop. Decidable without a solver or types: the boolean literals and
/// their combinations (`true && true`, `p || true`, `!false`, `p -> true`),
/// reflexive comparisons of token-identical sides (`x <= x`), and a
/// `forall` whose body is trivially true. Anything else — including
/// `exists(..) => true`, which needs a witness — is `None`: it stays.
fn triviality(expr: &Expr, src: &str, tokens: &[Token]) -> Option<bool> {
    match &expr.kind {
        ExprKind::Lit(Lit::Bool(b)) => Some(*b),
        ExprKind::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => match (triviality(lhs, src, tokens), triviality(rhs, src, tokens)) {
            (Some(false), _) | (_, Some(false)) => Some(false),
            (Some(true), Some(true)) => Some(true),
            _ => None,
        },
        ExprKind::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => match (triviality(lhs, src, tokens), triviality(rhs, src, tokens)) {
            (Some(true), _) | (_, Some(true)) => Some(true),
            (Some(false), Some(false)) => Some(false),
            _ => None,
        },
        ExprKind::Implies {
            lhs,
            rhs,
            iff: false,
        } => match (triviality(lhs, src, tokens), triviality(rhs, src, tokens)) {
            (_, Some(true)) => Some(true),
            (Some(true), Some(false)) => Some(false),
            (Some(false), _) => Some(true),
            _ => None,
        },
        ExprKind::Implies {
            lhs,
            rhs,
            iff: true,
        } => match (triviality(lhs, src, tokens), triviality(rhs, src, tokens)) {
            (Some(a), Some(b)) => Some(a == b),
            _ => None,
        },
        ExprKind::Unary {
            op: UnOp::Not,
            expr,
        } => triviality(expr, src, tokens).map(|b| !b),
        ExprKind::Quantified {
            forall: true, body, ..
        } => (triviality(body, src, tokens) == Some(true)).then_some(true),
        ExprKind::Quantified {
            forall: false,
            body,
            ..
        } => (triviality(body, src, tokens) == Some(false)).then_some(false),
        ExprKind::Binary { op, lhs, rhs }
            if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Le | BinOp::Ge)
                && same_spelling(src, tokens, lhs, rhs) =>
        {
            Some(matches!(op, BinOp::Eq | BinOp::Le | BinOp::Ge))
        }
        _ => None,
    }
}

/// The same tokens on both sides (`x <= x`): the comparison is reflexive,
/// whatever `x` is.
fn same_spelling(src: &str, tokens: &[Token], lhs: &Expr, rhs: &Expr) -> bool {
    let a = trimmed_spellings(src, tokens, lhs.span);
    !a.is_empty() && a == trimmed_spellings(src, tokens, rhs.span)
}

/// `spellings` with trailing operator tokens dropped. The parser's spans
/// run past the operand to the following operator (`x <=` for the `x` in
/// `x <= x`); an operand never legitimately ends with an operator, so the
/// overshoot is exactly what is trimmed.
fn trimmed_spellings(src: &str, tokens: &[Token], span: Span) -> Vec<String> {
    let mut v = spellings(src, tokens, span);
    while matches!(
        v.last().map(|s| s.as_str()),
        Some(
            "==" | "="
                | "!="
                | "<="
                | ">="
                | "<"
                | ">"
                | "&&"
                | "||"
                | "+"
                | "-"
                | "*"
                | "/"
                | "%"
                | "&"
                | "|"
                | "^"
                | "!"
                | "<<"
                | ">>"
                | "->"
                | "<->"
                | "in"
        )
    ) {
        v.pop();
    }
    v
}

/// Is this token an operator a complete operand cannot end with?
fn is_trailing_op(tok: &Token) -> bool {
    match &tok.kind {
        TokenKind::P(p) => matches!(
            p,
            Punct::Plus
                | Punct::Minus
                | Punct::Star
                | Punct::Slash
                | Punct::Percent
                | Punct::EqEq
                | Punct::NotEq
                | Punct::Lt
                | Punct::Le
                | Punct::Gt
                | Punct::Ge
                | Punct::AndAnd
                | Punct::OrOr
                | Punct::Bang
                | Punct::Amp
                | Punct::Pipe
                | Punct::Caret
                | Punct::Shl
                | Punct::Shr
                | Punct::Eq
                | Punct::FatArrow
                | Punct::Arrow
                | Punct::LArrow
                | Punct::Semi
                | Punct::Comma
        ),
        TokenKind::Ident(s) => {
            s == "in"
                || matches!(
                    s.as_str(),
                    "requires"
                        | "ensures"
                        | "eff"
                        | "cost"
                        | "where"
                        | "meas"
                        | "inv"
                        | "init"
                        | "by"
                        | "state"
                        | "with"
                )
        }
        _ => false,
    }
}

/// The end of `span` without the parser's overshoot into the following
/// operator or clause keyword: the end of the last token inside the span
/// that cannot be trailing junk. A fallback for expression kinds whose end
/// `expr_end` does not compute structurally.
fn token_tight_end(tokens: &[Token], span: Span) -> u32 {
    let mut end = span.start;
    for t in tokens {
        if t.span.start >= span.start && t.span.start < span.end && !is_trailing_op(t) {
            end = t.span.end;
        }
    }
    end
}

/// The end of what `expr` actually spells, computed from the inside out.
/// The parser's spans run one token past the expression (to the following
/// operator, or to the next clause's keyword), so a span end is never
/// trusted for an edit range: the end is the end of the last constituent.
fn expr_end(tokens: &[Token], expr: &Expr) -> u32 {
    match &expr.kind {
        ExprKind::Lit(_) => tokens
            .iter()
            .find(|t| t.span.start == expr.span.start)
            .map(|t| t.span.end)
            .unwrap_or(expr.span.start),
        ExprKind::Path { path, args } => {
            let seg_end = path
                .segments
                .last()
                .map(|s| s.span.end)
                .unwrap_or(expr.span.start);
            if args.is_empty() {
                seg_end
            } else {
                token_tight_end(tokens, expr.span).max(seg_end)
            }
        }
        ExprKind::Binary { rhs, .. } | ExprKind::Implies { rhs, .. } => expr_end(tokens, rhs),
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Cast { expr: inner, .. }
        | ExprKind::Propagate(inner)
        | ExprKind::Await(inner) => expr_end(tokens, inner),
        ExprKind::Call { callee, args } => args
            .last()
            .map(|a| expr_end(tokens, a))
            .unwrap_or_else(|| expr_end(tokens, callee)),
        ExprKind::MethodCall {
            recv,
            name,
            call_args,
            ..
        } => call_args
            .last()
            .map(|a| expr_end(tokens, a))
            .unwrap_or_else(|| name.span.end.max(expr_end(tokens, recv))),
        ExprKind::Field { name, .. } => name.span.end,
        ExprKind::Array { elems } | ExprKind::Tuple(elems) => elems
            .last()
            .map(|e| expr_end(tokens, e))
            .unwrap_or(expr.span.start),
        ExprKind::StructLit { fields, base, .. } => base
            .as_ref()
            .map(|b| expr_end(tokens, b))
            .or_else(|| fields.last().map(|f| expr_end(tokens, &f.value)))
            .unwrap_or(expr.span.start),
        ExprKind::Quantified { body, .. } => expr_end(tokens, body),
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => block_end(tokens, b),
        ExprKind::If {
            then_block,
            else_block,
            ..
        } => else_block
            .as_ref()
            .map(|e| expr_end(tokens, e))
            .unwrap_or_else(|| block_end(tokens, then_block)),
        ExprKind::Closure { body, .. } => expr_end(tokens, body),
        ExprKind::TryElse { handler, .. } => block_end(tokens, handler),
        ExprKind::Builtin(b) => match b {
            Builtin::Alloc { args } | Builtin::TryAlloc { args } => args
                .last()
                .map(|a| expr_end(tokens, a))
                .unwrap_or(expr.span.start),
            Builtin::Send { value, within, .. } => within
                .as_ref()
                .map(|w| expr_end(tokens, w))
                .unwrap_or_else(|| expr_end(tokens, value)),
        },
        _ => token_tight_end(tokens, expr.span),
    }
}

/// The end of a block: its closing brace, found by depth from the opening
/// one (the block span itself runs past it).
fn block_end(tokens: &[Token], block: &Block) -> u32 {
    let mut depth = 0i32;
    for t in tokens {
        if t.span.start < block.span.start {
            continue;
        }
        if let TokenKind::P(p) = &t.kind {
            match p {
                Punct::LBrace => depth += 1,
                Punct::RBrace => {
                    depth -= 1;
                    if depth == 0 {
                        return t.span.end;
                    }
                }
                _ => {}
            }
        }
    }
    block.span.end
}

/// The operand's own source text: from its start to its tight end.
fn tight_slice(src: &str, tokens: &[Token], expr: &Expr) -> String {
    src[expr.span.start as usize..expr_end(tokens, expr) as usize].to_string()
}

/// `expr` with its trivial parts dropped, as source text: `true && p` →
/// `p`, `p || false` → `p`, `true -> p` → `p`, `p -> false` → `!(p)`,
/// `!!p` → `p`, and the literal `true`/`false` for a wholly trivial
/// expression. Unchanged subexpressions keep their original text; a
/// changed binary operand is parenthesised so precedence cannot shift.
fn simplified_text(expr: &Expr, src: &str, tokens: &[Token]) -> String {
    match triviality(expr, src, tokens) {
        Some(true) => return "true".to_string(),
        Some(false) => return "false".to_string(),
        None => {}
    }
    let slice = |e: &Expr| tight_slice(src, tokens, e);
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            if triviality(lhs, src, tokens) == Some(true) {
                return simplified_text(rhs, src, tokens);
            }
            if triviality(rhs, src, tokens) == Some(true) {
                return simplified_text(lhs, src, tokens);
            }
            let (lt, lc) = simplified_changed(lhs, src, tokens);
            let (rt, rc) = simplified_changed(rhs, src, tokens);
            if lc || rc {
                format!("{} && {}", operand(lhs, lt, lc), operand(rhs, rt, rc))
            } else {
                slice(expr)
            }
        }
        ExprKind::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => {
            if triviality(lhs, src, tokens) == Some(false) {
                return simplified_text(rhs, src, tokens);
            }
            if triviality(rhs, src, tokens) == Some(false) {
                return simplified_text(lhs, src, tokens);
            }
            let (lt, lc) = simplified_changed(lhs, src, tokens);
            let (rt, rc) = simplified_changed(rhs, src, tokens);
            if lc || rc {
                format!("{} || {}", operand(lhs, lt, lc), operand(rhs, rt, rc))
            } else {
                slice(expr)
            }
        }
        ExprKind::Implies {
            lhs,
            rhs,
            iff: false,
        } => {
            if triviality(lhs, src, tokens) == Some(true) {
                return simplified_text(rhs, src, tokens);
            }
            if triviality(rhs, src, tokens) == Some(false) {
                return format!("!({})", simplified_text(lhs, src, tokens));
            }
            let (lt, lc) = simplified_changed(lhs, src, tokens);
            let (rt, rc) = simplified_changed(rhs, src, tokens);
            if lc || rc {
                format!("{} -> {}", operand(lhs, lt, lc), operand(rhs, rt, rc))
            } else {
                slice(expr)
            }
        }
        ExprKind::Implies {
            lhs,
            rhs,
            iff: true,
        } => {
            if triviality(lhs, src, tokens) == Some(true) {
                return simplified_text(rhs, src, tokens);
            }
            if triviality(rhs, src, tokens) == Some(true) {
                return simplified_text(lhs, src, tokens);
            }
            if triviality(lhs, src, tokens) == Some(false) {
                return format!("!({})", simplified_text(rhs, src, tokens));
            }
            if triviality(rhs, src, tokens) == Some(false) {
                return format!("!({})", simplified_text(lhs, src, tokens));
            }
            let (lt, lc) = simplified_changed(lhs, src, tokens);
            let (rt, rc) = simplified_changed(rhs, src, tokens);
            if lc || rc {
                format!("{} <-> {}", operand(lhs, lt, lc), operand(rhs, rt, rc))
            } else {
                slice(expr)
            }
        }
        ExprKind::Unary {
            op: UnOp::Not,
            expr: inner,
        } => {
            if let ExprKind::Unary {
                op: UnOp::Not,
                expr: p,
            } = &inner.kind
            {
                return simplified_text(p, src, tokens);
            }
            let (et, ec) = simplified_changed(inner, src, tokens);
            if ec {
                format!("!{}", operand(inner, et, ec))
            } else {
                slice(expr)
            }
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr: inner,
        } => {
            let (et, ec) = simplified_changed(inner, src, tokens);
            if ec {
                format!("-{}", operand(inner, et, ec))
            } else {
                slice(expr)
            }
        }
        ExprKind::Binary { op, lhs, rhs } => {
            let (lt, lc) = simplified_changed(lhs, src, tokens);
            let (rt, rc) = simplified_changed(rhs, src, tokens);
            if lc || rc {
                format!(
                    "{} {} {}",
                    operand(lhs, lt, lc),
                    binop_str(op),
                    operand(rhs, rt, rc)
                )
            } else {
                slice(expr)
            }
        }
        ExprKind::Quantified { body, .. } => {
            let (bt, bc) = simplified_changed(body, src, tokens);
            if bc {
                let prefix = src[expr.span.start as usize..body.span.start as usize].trim_end();
                format!("{prefix} {bt}")
            } else {
                slice(expr)
            }
        }
        _ => slice(expr),
    }
}

fn simplified_changed(expr: &Expr, src: &str, tokens: &[Token]) -> (String, bool) {
    let text = simplified_text(expr, src, tokens);
    let changed = text != tight_slice(src, tokens, expr);
    (text, changed)
}

/// A rebuilt operand that was itself a compound expression keeps its own
/// grouping: `(a && b) || c`, never `a && b || c`.
fn operand(child: &Expr, text: String, changed: bool) -> String {
    if changed
        && matches!(
            child.kind,
            ExprKind::Binary { .. } | ExprKind::Implies { .. } | ExprKind::Quantified { .. }
        )
    {
        format!("({text})")
    } else {
        text
    }
}

fn binop_str(op: &BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::BitAnd => "&",
        BinOp::BitOr => "|",
        BinOp::BitXor => "^",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::In => "in",
    }
}

/// The byte range to delete for a `requires true` / `ensures true` clause:
/// from the keyword to the end of `true`, expanded to the whole line when the
/// clause is alone on it.
fn true_clause_removal(src: &str, tokens: &[Token], kw: &str, expr: &Expr) -> Option<(u32, u32)> {
    let upto = src.get(..expr.span.start as usize)?.trim_end();
    let kw_start = upto.len().checked_sub(kw.len())?;
    if !upto.ends_with(kw) || !ident_boundary_before(src, kw_start) {
        return None;
    }
    removal_range(src, kw_start, expr_end(tokens, expr) as usize)
}

/// The byte range to delete for a loop `inv(true)`: the keyword, the
/// parentheses and the literal, validated against the source text.
fn loop_inv_removal(src: &str, tokens: &[Token], expr: &Expr) -> Option<(u32, u32)> {
    let expr_end = expr_end(tokens, expr) as usize;
    let after = src.get(expr_end..)?;
    let lead = after.len() - after.trim_start().len();
    if !after[lead..].starts_with(')') {
        return None;
    }
    let end = expr_end + lead + 1;
    let upto = src.get(..expr.span.start as usize)?.trim_end();
    let upto = upto.strip_suffix('(')?.trim_end();
    let kw_start = upto.len().checked_sub(3)?;
    if !upto.ends_with("inv") || !ident_boundary_before(src, kw_start) {
        return None;
    }
    removal_range(src, kw_start, end)
}

/// Does `kw_start` sit at a word boundary (the byte before it is not an
/// identifier character, so the keyword is not the tail of a longer name)?
fn ident_boundary_before(src: &str, kw_start: usize) -> bool {
    match src[..kw_start].chars().next_back() {
        None => true,
        Some(c) => c != '_' && !c.is_alphanumeric(),
    }
}

/// Expand `[start, end)` to the whole line (newline included) when nothing
/// else is on it; otherwise delete the span plus one adjacent space, so a
/// one-line header `fn f() requires true ensures …` keeps single spacing.
fn removal_range(src: &str, start: usize, end: usize) -> Option<(u32, u32)> {
    let line_start = src[..start].rfind('\n').map(|i| i + 1).unwrap_or(0);
    let line_end = src[end..]
        .find('\n')
        .map(|i| end + i + 1)
        .unwrap_or(src.len());
    if src[line_start..start].trim().is_empty() && src[end..line_end].trim().is_empty() {
        return Some((line_start as u32, line_end as u32));
    }
    let (mut a, mut b) = (start, end);
    if src[b..].starts_with(' ') {
        b += 1;
    } else if a > 0 && src[..a].ends_with(' ') {
        a -= 1;
    }
    Some((a as u32, b as u32))
}

/// A stream header's literal `inv true`, as a deletion range. The tokens must
/// sit after the parameters and return type and before the body, adjacent
/// except for whitespace — in that region `inv` followed directly by `true`
/// can only be the header clause (a parameter, clause expression or call
/// never spells that pair).
fn stream_inv_true_removal(src: &str, tokens: &[Token], decl: &FnDecl) -> Option<(u32, u32)> {
    let from = decl
        .ret
        .as_ref()
        .map(|r| r.span.end)
        .or_else(|| decl.params.last().map(|p| p.span.end))
        .unwrap_or(decl.span.start);
    let to = decl.body.span.start;
    for pair in tokens.windows(2) {
        let (a, b) = (&pair[0], &pair[1]);
        if a.span.start < from || b.span.end > to {
            continue;
        }
        let is_inv = matches!(&a.kind, TokenKind::Ident(s) if s == "inv");
        if is_inv && matches!(b.kind, TokenKind::Bool(true)) {
            if !src[a.span.end as usize..b.span.start as usize]
                .trim()
                .is_empty()
            {
                continue;
            }
            return removal_range(src, a.span.start as usize, b.span.end as usize);
        }
    }
    None
}

/// Every loop/fold `inv` expression in `block`, collected over the whole
/// body (an invariant can hide in any nested block, lane or closure) for
/// `--contracts` to judge. Proof terms hold no loops and are not walked.
/// `assert` statements are deliberately not collected: they are body, not
/// contract surface, and even a trivially true one lowers to a Core `assert`
/// op — dropping it would change the SSMF and the canonical hash, which
/// this mode promises to preserve.
fn collect_trivia_block(block: &Block, invs: &mut Vec<Expr>) {
    for stmt in &block.stmts {
        collect_trivia_stmt(stmt, invs);
    }
    if let Some(tail) = &block.tail {
        collect_trivia_expr(tail, invs);
    }
}

fn collect_trivia_stmt(stmt: &Stmt, invs: &mut Vec<Expr>) {
    match stmt {
        Stmt::Let { value, .. } | Stmt::Assign { value, .. } | Stmt::AssignPlace { value, .. } => {
            collect_trivia_expr(value, invs)
        }
        Stmt::Assert { cond, .. } => collect_trivia_expr(cond, invs),
        Stmt::Return { values, .. } | Stmt::Break { values, .. } => {
            for v in values {
                collect_trivia_expr(v, invs);
            }
        }
        Stmt::Next { assigns, .. } => {
            for a in assigns {
                collect_trivia_expr(&a.value, invs);
            }
        }
        Stmt::Done { value, .. } | Stmt::Yield { value, .. } | Stmt::Stop { value, .. } => {
            collect_trivia_expr(value, invs)
        }
        Stmt::Expr(e) | Stmt::Value(e) => collect_trivia_expr(e, invs),
        Stmt::Continue { .. } | Stmt::SendTag { .. } => {}
    }
}

fn collect_trivia_expr(expr: &Expr, invs: &mut Vec<Expr>) {
    match &expr.kind {
        ExprKind::Lit(_) | ExprKind::Path { .. } | ExprKind::SurfaceCall { .. } => {}
        ExprKind::Array { elems } | ExprKind::Tuple(elems) => {
            for e in elems {
                collect_trivia_expr(e, invs);
            }
        }
        ExprKind::Block(b) | ExprKind::UnsafeBlock(b) => collect_trivia_block(b, invs),
        ExprKind::If {
            cond,
            then_block,
            else_block,
        } => {
            collect_trivia_expr(cond, invs);
            collect_trivia_block(then_block, invs);
            if let Some(e) = else_block {
                collect_trivia_expr(e, invs);
            }
        }
        ExprKind::Match { scrutinee, arms } => {
            collect_trivia_expr(scrutinee, invs);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_trivia_expr(g, invs);
                }
                collect_trivia_block(&arm.body, invs);
            }
        }
        ExprKind::For {
            lo,
            hi,
            state,
            inv,
            body,
            ..
        } => {
            collect_trivia_expr(lo, invs);
            collect_trivia_expr(hi, invs);
            for s in state {
                collect_trivia_expr(&s.value, invs);
            }
            if let Some(e) = inv {
                invs.push((**e).clone());
            }
            collect_trivia_block(body, invs);
        }
        ExprKind::While {
            cond,
            state,
            meas,
            inv,
            body,
            else_block,
            ..
        } => {
            collect_trivia_expr(cond, invs);
            for s in state {
                collect_trivia_expr(&s.value, invs);
            }
            if let Some((m, _)) = meas {
                collect_trivia_expr(m, invs);
            }
            if let Some(e) = inv {
                invs.push((**e).clone());
            }
            collect_trivia_block(body, invs);
            if let Some(b) = else_block {
                collect_trivia_block(b, invs);
            }
        }
        ExprKind::Fold {
            state,
            meas,
            inv,
            body,
            ..
        } => {
            for s in state {
                collect_trivia_expr(&s.value, invs);
            }
            if let Some((m, _)) = meas {
                collect_trivia_expr(m, invs);
            }
            if let Some(e) = inv {
                invs.push((**e).clone());
            }
            collect_trivia_block(body, invs);
        }
        ExprKind::Par { lanes, .. } => {
            for lane in lanes {
                collect_trivia_expr(&lane.value, invs);
            }
        }
        ExprKind::Closure { body, .. } => collect_trivia_expr(body, invs),
        ExprKind::StructLit { fields, base, .. } => {
            for f in fields {
                collect_trivia_expr(&f.value, invs);
            }
            if let Some(b) = base {
                collect_trivia_expr(b, invs);
            }
        }
        ExprKind::Unary { expr, .. }
        | ExprKind::Cast { expr, .. }
        | ExprKind::Propagate(expr)
        | ExprKind::Await(expr) => collect_trivia_expr(expr, invs),
        ExprKind::Binary { lhs, rhs, .. } | ExprKind::Implies { lhs, rhs, .. } => {
            collect_trivia_expr(lhs, invs);
            collect_trivia_expr(rhs, invs);
        }
        ExprKind::TryElse { expr, handler, .. } => {
            collect_trivia_expr(expr, invs);
            collect_trivia_block(handler, invs);
        }
        ExprKind::Call { callee, args } => {
            collect_trivia_expr(callee, invs);
            for a in args {
                collect_trivia_expr(a, invs);
            }
        }
        ExprKind::MethodCall {
            recv, call_args, ..
        } => {
            collect_trivia_expr(recv, invs);
            for a in call_args {
                collect_trivia_expr(a, invs);
            }
        }
        ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => {
            collect_trivia_expr(recv, invs)
        }
        ExprKind::Index {
            recv,
            index,
            range_end,
            ..
        } => {
            collect_trivia_expr(recv, invs);
            collect_trivia_expr(index, invs);
            if let Some(Some(e)) = range_end {
                collect_trivia_expr(e, invs);
            }
        }
        ExprKind::Quantified { body, .. } => collect_trivia_expr(body, invs),
        ExprKind::Builtin(b) => match b {
            Builtin::Alloc { args } | Builtin::TryAlloc { args } => {
                for a in args {
                    collect_trivia_expr(a, invs);
                }
            }
            Builtin::Send { value, within, .. } => {
                collect_trivia_expr(value, invs);
                if let Some(w) = within {
                    collect_trivia_expr(w, invs);
                }
            }
        },
    }
}

/// `Ok(())` when this function's body is exactly the term its contract defines.
fn derivable(src: &str, tokens: &[Token], decl: &FnDecl) -> Result<(), String> {
    if decl.is_unsafe || decl.is_stream || decl.chor.is_some() {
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

/// `docs/design/TYPES.md` §3 B: the forms the language spells without a name.
/// `Cap`/`Ptr`/`Region`/`LockLevel`/`CellTicket`/`Escrow`/`Mmio` are the handle
/// types the type table itself treats as leaves (`TypeTable::owns`), and
/// `Fin`/`Nat` are scalars of §5 — none of them is a wall however often it is
/// written.
/// The `E7014` findings of one file, with byte spans a rewrite can use.
///
/// The judgement is `lattice_expand::typeform` — the same code `lat check`
/// rejects with — and this function only refines each occurrence's AST span to
/// the exact token range: the parser's type spans run to the start of the next
/// item, so an edit placed at `ty.span` would cut a clause in half.
fn type_findings(
    src: &str,
    tokens: &[Token],
    items: &[lattice_ast::surface::Item],
) -> Vec<TypeFinding> {
    use lattice_expand::typeform;
    let mut out = Vec::new();
    for finding in typeform::findings(items, TYPE_BUDGET) {
        let spans: Vec<Span> = finding
            .spans
            .iter()
            .filter_map(|span| {
                let parts = type_parts(src, tokens, *span);
                let first = parts.first()?.1;
                let last = parts.last()?.1;
                Some(Span::new(first.start, last.end))
            })
            .collect();
        let Some(first) = spans.first().copied() else {
            continue;
        };
        if spans.len() != finding.spans.len() {
            // A span the token stream cannot bound is a span this mode may not
            // edit; reporting it as a finding it will not rewrite would be a
            // promise it cannot keep.
            continue;
        }
        out.push(TypeFinding {
            line: line_of(src, first.start),
            kind: finding.kind,
            text: finding.text.clone(),
            tokens: finding.tokens,
            repeats: finding.repeats,
            params: finding.params.clone(),
            blocked: finding.blocked.map(|s| s.to_string()),
            spans,
        });
    }
    out
}

/// Name every repeated, aliasable composite type once and replace its uses.
///
/// Only types that resolve at module scope are rewritten: a type mentioning
/// `Self` or a generic parameter of its item is reported and left alone, because
/// a module-level `type` has no binding for either — naming it would not compile,
/// and a rewrite that does not compile is not a rewrite.
fn plan_aliases(
    src: &str,
    findings: &[TypeFinding],
    items: &[lattice_ast::surface::Item],
    edits: &mut Vec<Edit>,
) {
    use lattice_ast::surface::ItemKind;
    // A name is taken if it *resolves* in this module, not only if the module
    // declares it: an import brings a name into scope too, and an alias that
    // shadows one would silently change what the rest of the file means.
    let mut taken: Vec<String> = items
        .iter()
        .filter_map(|i| match &i.kind {
            ItemKind::Fn(f) => Some(f.name.name.clone()),
            ItemKind::Struct(s) => Some(s.name.name.clone()),
            ItemKind::Enum(e) => Some(e.name.name.clone()),
            ItemKind::Trait(t) => Some(t.name.name.clone()),
            ItemKind::TypeAlias(a) => Some(a.name.name.clone()),
            ItemKind::Mod(m) => Some(m.name.name.clone()),
            ItemKind::Use(u) => Some(
                u.alias
                    .clone()
                    .or_else(|| u.group.last().cloned())
                    .or_else(|| {
                        u.path
                            .as_ref()
                            .and_then(|p| p.segments.last().cloned())
                            .map(|s| lattice_ast::surface::Ident {
                                name: s.name,
                                span: s.span,
                            })
                    })
                    .map(|i| i.name),
            )
            .flatten(),
            _ => None,
        })
        .collect();
    let mut declarations: Vec<String> = Vec::new();
    for finding in findings {
        if finding.kind != Kind::Repeat || finding.blocked.is_some() {
            continue;
        }
        // Already canonical: `typeform` stores the spelling the whole mode
        // speaks (`Result[(), FmtErr]`), so the declaration is that text.
        let spelled = finding.text.clone();
        let name = lattice_expand::typeform::name_for(&spelled, &taken, &finding.params);
        taken.push(name.clone());
        let params = if finding.params.is_empty() {
            String::new()
        } else {
            format!("[{}]", finding.params.join(", "))
        };
        declarations.push(format!("pub type {name}{params} = {spelled};"));
        // The use is the name applied to the same parameters, in the order the
        // declaration takes them.
        let use_as = if finding.params.is_empty() {
            name.clone()
        } else {
            format!("{name}[{}]", finding.params.join(", "))
        };
        for span in &finding.spans {
            edits.push(Edit {
                start: span.start,
                end: span.end,
                replacement: use_as.clone(),
                changes: vec![Change {
                    kind: ChangeKind::Alias,
                    line: line_of(src, span.start),
                    function: name.clone(),
                    why: format!(
                        "`{spelled}` is written {} times in this module; it is named once",
                        finding.repeats
                    ),
                }],
            });
        }
    }
    if declarations.is_empty() {
        return;
    }
    let declarations = declarations.join("\n");
    // A new anchor per declaration keeps the report readable and the pass
    // idempotent: the anchor is the same spot on every run, and the second run
    // finds nothing to name.
    let at = alias_anchor(src) as u32;
    edits.push(Edit {
        start: at,
        end: at,
        replacement: format!("{declarations}\n\n"),
        changes: vec![Change {
            kind: ChangeKind::Alias,
            line: line_of(src, at),
            function: format!("{} declaration(s)", declarations.lines().count()),
            why: "the named types follow `docs/design/TYPES.md` §3 B: a signature is atomic or a name"
                .to_string(),
        }],
    });
}

/// The text with only one naming applied: the `index`-th finding that is
/// aliasable, counting in report order. `None` when that finding is not a
/// candidate.
///
/// The caller uses this to say *which* name broke the program: a whole-file
/// refusal is one diagnostic, and a finding explained by another finding's
/// diagnostic is not explained at all.
pub fn alias_only(src: &str, index: usize) -> Option<String> {
    let parsed = lattice_parser::parse_program(0, src);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let (tokens, _) = lattice_parser::lex(src);
    let findings = type_findings(src, &tokens, &parsed.program.items);
    let aliasable: Vec<usize> = findings
        .iter()
        .enumerate()
        .filter(|(_, f)| f.kind == Kind::Repeat && f.blocked.is_none())
        .map(|(i, _)| i)
        .collect();
    let one = findings.into_iter().nth(*aliasable.get(index)?)?;
    let mut edits = Vec::new();
    plan_aliases(src, &[one], &parsed.program.items, &mut edits);
    edits.sort_by_key(|e| e.start);
    let mut text = src.to_string();
    for edit in edits.iter().rev() {
        text.replace_range(edit.start as usize..edit.end as usize, &edit.replacement);
    }
    Some(text)
}

/// Where a `type` declaration goes: after the file's leading `//!` docs and
/// `use`/`mod` lines, so the alias is defined before its first use in reading
/// order.
fn alias_anchor(src: &str) -> usize {
    let mut at = 0usize;
    let mut offset = 0usize;
    for line in src.split_inclusive('\n') {
        let t = line.trim_start();
        if t.starts_with("//!")
            || t.starts_with("use ")
            || t.starts_with("mod ")
            || t.trim().is_empty()
        {
            at = offset + line.len();
        } else {
            break;
        }
        offset += line.len();
    }
    at
}

/// The spellings of a *type*: the tokens from the type's start up to the first
/// separator at bracket depth zero.
///
/// The parser's type spans run past the type (into the following `,`, `)` or
/// clause), so a plain slice of the span reports `&mut Self ,` as the type —
/// which is why the walk stops at the first depth-zero `,`/`)`/`>` instead. A
/// `)` or `,` *inside* brackets belongs to the type (tuple, `Arr[T, n]`), so the
/// depth is tracked rather than the spelling.
fn type_parts(src: &str, tokens: &[Token], span: Span) -> Vec<(String, Span)> {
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
        out.push((text, t.span));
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
            Kind::Bloat => format!("type is {} tokens (budget {TYPE_BUDGET})", f.tokens),
            Kind::Repeat => format!("type is written {} times in this file", f.repeats),
        };
        let tail = match &f.blocked {
            Some(why) => format!("not aliasable: {why}"),
            None => "name it with a `type` alias (docs/design/TYPES.md §3 B)".to_string(),
        };
        out.push_str(&format!(
            "{path}:{}: type `{}` — {what}; {tail}\n",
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
    fn a_written_true_clause_is_dropped_and_absence_is_not_written() {
        // `requires true` / `ensures true` say what absence already means, so
        // `--contracts` drops the lines; a function with no clauses gets none.
        let src = "pub fn id_u64(v: u64) -> u64\n  requires true\n  ensures true\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  v\n}\n\npub fn bare(v: u64) -> u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  v\n}\n";
        let out = rewrite(src, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 2, "{:?}", out.changes);
        assert_eq!(out.changes[0].kind, ChangeKind::Requires);
        assert_eq!(out.changes[1].kind, ChangeKind::Ensures);
        assert!(
            out.text.contains("pub fn id_u64(v: u64) -> u64\n  eff()"),
            "{}",
            out.text
        );
        assert!(!out.text.contains("requires true"), "{}", out.text);
        assert!(!out.text.contains("ensures true"), "{}", out.text);
    }

    #[test]
    fn trivial_parts_inside_a_kept_clause_are_dropped() {
        // `true &&` changes nothing, so the kept clause loses it; the part
        // that does change the meaning (`x <= 1000u64`) stays verbatim.
        let src = "pub fn at_least(x: u64) -> ret: u64\n  requires true && x <= 1000u64\n  ensures ret >= x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n";
        let out = rewrite(src, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 1, "{:?}", out.changes);
        assert_eq!(out.changes[0].kind, ChangeKind::Requires);
        assert!(
            out.text.contains("  requires x <= 1000u64\n"),
            "{}",
            out.text
        );
        assert!(!out.text.contains("true &&"), "{}", out.text);
    }

    #[test]
    fn a_clause_trivially_true_without_being_literal_true_is_dropped() {
        // Each of these is decided by syntax alone: an implication to `true`,
        // a negation of `false`, a reflexive comparison, a vacuous `forall`.
        let src = "pub fn f(x: u64) -> ret: u64\n  requires !false\n  ensures ret >= x -> true\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n\npub fn g(x: u64) -> u64\n  requires x <= x\n  requires forall(a: Nat) => true\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n";
        let out = rewrite(src, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 4, "{:?}", out.changes);
        assert!(!out.text.contains("!false"), "{}", out.text);
        assert!(!out.text.contains("-> true"), "{}", out.text);
        assert!(!out.text.contains("x <= x"), "{}", out.text);
        assert!(!out.text.contains("forall(a: Nat) => true"), "{}", out.text);
        assert!(
            out.text.contains("pub fn f(x: u64) -> ret: u64\n  eff()"),
            "{}",
            out.text
        );
    }

    #[test]
    fn trivial_parts_inside_quantifiers_and_implications_are_dropped() {
        let src = "pub fn f(x: u64) -> ret: u64\n  requires forall(a: Nat) => true && a <= 1000\n  ensures ret >= x -> false\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x\n}\n";
        let out = rewrite(src, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 2, "{:?}", out.changes);
        assert!(
            out.text.contains("requires forall(a: Nat) => a <= 1000\n"),
            "{}",
            out.text
        );
        assert!(out.text.contains("ensures !(ret >= x)\n"), "{}", out.text);
    }

    #[test]
    fn a_trivial_assert_stays_because_it_is_body_not_contract() {
        // Boundary (measured): `assert true;` lowers to a Core `assert` op,
        // so dropping it changes the SSMF and the canonical hash — the two
        // things this mode promises to preserve. Clauses and invariants are
        // contract surface and trim freely; statements are body and stay.
        let src = "pub fn f(x: u64) -> u64\n  eff() cost(time <= 9, work <= 9, mem = 0)\n{\n  assert true;\n  assert x <= x;\n  x\n}\n";
        let out = rewrite(src, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert!(out.changes.is_empty(), "{:?}", out.changes);
        assert_eq!(out.text, src);
    }

    #[test]
    fn a_loop_inv_with_a_trivial_part_is_simplified() {
        let src = "pub fn first(xs: &Arr[u64, 4]) -> u64\n  eff() cost(time <= 9, work <= 9, mem = 0)\n{\n  fold (lo = 0)\n    meas(4 - lo, HALF) inv(true && lo <= 4) init by lia\n  {\n    done xs[0];\n  }\n}\n";
        let out = rewrite(src, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 1, "{:?}", out.changes);
        assert_eq!(out.changes[0].kind, ChangeKind::Inv);
        assert!(
            out.text.contains("inv(lo <= 4) init by lia"),
            "{}",
            out.text
        );
    }

    #[test]
    fn a_true_clause_on_a_one_line_header_is_dropped() {
        let src = "pub fn f(x: u64) -> ret: u64 requires true ensures ret >= x eff() cost(time <= 1, work <= 1, mem = 0) { x }\n";
        let out = rewrite(src, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 1, "{:?}", out.changes);
        assert!(
            out.text.contains("-> ret: u64 ensures ret >= x eff()"),
            "{}",
            out.text
        );
    }

    #[test]
    fn a_stream_inv_true_and_a_loop_inv_true_are_dropped() {
        let stream = "pub stream fn step(n: u64) -> u64\n  state()\n  inv true\n  eff() cost(time <= 500000, work <= 500000, mem <= 131072)\n{\n  yield n;\n}\n";
        let out = rewrite(stream, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 1, "{:?}", out.changes);
        assert_eq!(out.changes[0].kind, ChangeKind::Inv);
        assert!(out.text.contains("  state()\n  eff()"), "{}", out.text);

        let fold = "pub fn first(xs: &Arr[u64, 4]) -> u64\n  eff() cost(time <= 9, work <= 9, mem = 0)\n{\n  fold (lo = 0)\n    meas(4 - lo, HALF) inv(true) init by lia\n  {\n    done xs[0];\n  }\n}\n";
        let out = rewrite(fold, CONTRACTS);
        assert!(out.refused.is_none(), "{:?}", out.refused);
        assert_eq!(out.changes.len(), 1, "{:?}", out.changes);
        assert_eq!(out.changes[0].kind, ChangeKind::Inv);
        assert!(
            out.text.contains("meas(4 - lo, HALF) init by lia"),
            "{}",
            out.text
        );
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
            .filter(|f| f.kind == Kind::Repeat)
            .collect();
        assert_eq!(repeats.len(), 1, "{:?}", out.types);
        assert_eq!(repeats[0].text, "Result[(), Self::Error]");
        assert_eq!(repeats[0].repeats, 2);
        // `&[u8]` is atomic in `docs/design/TYPES.md` §3 B: no finding for it.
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
            out.types.iter().any(|f| f.kind == Kind::Bloat),
            "{:?}",
            out.types
        );
    }

    #[test]
    fn a_repeated_type_is_named_once_and_its_uses_are_the_name() {
        let src = "pub struct S {\n  a: Result[(), FmtErr],\n  b: Result[(), FmtErr],\n}\n";
        let out = rewrite(
            src,
            Options {
                types: true,
                ..Options::default()
            },
        );
        assert_eq!(out.changes.len(), 3, "{:?}", out.changes);
        assert_eq!(
            out.text,
            "pub type ResultFmtErr = Result[(), FmtErr];\n\npub struct S {\n  a: ResultFmtErr,\n  b: ResultFmtErr,\n}\n",
            "{}",
            out.text
        );
        // The name is mechanical and the pass is idempotent.
        let twice = rewrite(
            &out.text,
            Options {
                types: true,
                ..Options::default()
            },
        );
        assert!(twice.changes.is_empty(), "{:?}", twice.changes);
        assert_eq!(twice.text, out.text);
    }

    #[test]
    fn a_type_that_mentions_self_is_reported_but_not_named() {
        // A module-level `type` has no binding for `Self`, so naming this one
        // would not compile; the finding says so instead (`docs/design/TYPES.md` §3 C).
        let src =
            "pub struct S {\n  a: Result[(), Self::Error],\n  b: Result[(), Self::Error],\n}\n";
        let out = rewrite(
            src,
            Options {
                types: true,
                ..Options::default()
            },
        );
        assert!(out.changes.is_empty(), "{:?}", out.changes);
        assert_eq!(out.text, src);
        assert_eq!(out.types.len(), 1, "{:?}", out.types);
        assert!(
            out.types[0]
                .blocked
                .as_deref()
                .is_some_and(|b| b.contains("`Self`")),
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
