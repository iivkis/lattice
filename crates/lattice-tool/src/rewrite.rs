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
    /// A repeated composite type was named once and its uses replaced.
    Alias,
}

impl ChangeKind {
    pub fn name(self) -> &'static str {
        match self {
            ChangeKind::Derived => "derived",
            ChangeKind::Requires => "requires",
            ChangeKind::Ensures => "ensures",
            ChangeKind::Alias => "alias",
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
    /// Why naming this type at module scope would not resolve, when it would
    /// not (`Self`, a generic parameter). `None` means "aliasable".
    pub blocked: Option<String>,
    /// The byte ranges of every occurrence, in source order.
    spans: Vec<Span>,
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

/// `docs/TYPES.md` §3 B: the forms the language spells without a name.
/// `Cap`/`Ptr`/`Region`/`LockLevel`/`CellTicket`/`Escrow`/`Mmio` are the handle
/// types the type table itself treats as leaves (`TypeTable::owns`), and
/// `Fin`/`Nat` are scalars of §5 — none of them is a wall however often it is
/// written.
fn is_atomic_type(parts: &[(String, Span)]) -> bool {
    let mut i = 0;
    while matches!(
        parts.get(i).map(|(s, _)| s.as_str()),
        Some("&") | Some("own") | Some("mut")
    ) {
        i += 1;
    }
    matches!(
        parts.get(i).map(|(s, _)| s.as_str()),
        Some("[")
            | Some("Arr")
            | Some("Vec")
            | Some("String")
            | Some("&str")
            | Some("Fin")
            | Some("Nat")
            | Some("Cap")
            | Some("Ptr")
            | Some("Region")
            | Some("LockLevel")
            | Some("CellTicket")
            | Some("Escrow")
            | Some("Mmio")
    )
}

/// The type normal form check: every type in a signature or a field is either
/// atomic or a name, so the two ways of failing are "too long to read" and
/// "written more than once".
fn type_findings(
    src: &str,
    tokens: &[Token],
    items: &[lattice_ast::surface::Item],
) -> Vec<TypeFinding> {
    use lattice_ast::surface::{GenericParam, ImplItem, ItemKind, TraitItem, Type};
    /// One spelling, accumulated over the whole file.
    struct Seen {
        text: String,
        tokens: usize,
        line: u32,
        spans: Vec<Span>,
        blocked: Option<String>,
    }
    let mut seen: Vec<Seen> = Vec::new();
    fn record(
        src: &str,
        tokens: &[Token],
        ty: &Type,
        generics: &std::collections::BTreeSet<String>,
        seen: &mut Vec<Seen>,
    ) {
        let parts = type_parts(src, tokens, ty.span);
        let n = parts.len();
        // `docs/TYPES.md` §3 B: a signature is atomic or a name. The atomic
        // forms are exactly the ones the language gives a literal notation for,
        // so they are never "a wall" and never a finding; a borrow or an `own`
        // in front of one does not make it a wall either.
        if n < 4 || is_atomic_type(&parts) {
            return;
        }
        // Canonical spelling, not the spaced token run: the report, the alias
        // declaration and the replacement all have to say the same thing.
        let text = render_from_text(
            &parts
                .iter()
                .map(|(s, _)| s.as_str())
                .collect::<Vec<_>>()
                .join(" "),
        );
        let span = Span::new(
            parts.first().map(|(_, s)| s.start).unwrap_or(ty.span.start),
            parts.last().map(|(_, s)| s.end).unwrap_or(ty.span.end),
        );
        let blocked = if parts.iter().any(|(s, _)| s == "Self") {
            Some("mentions `Self`, which a module-level `type` has no binding for".to_string())
        } else if parts.iter().any(|(s, _)| generics.contains(s)) {
            Some("mentions a generic parameter of its item".to_string())
        } else {
            None
        };
        match seen.iter_mut().find(|entry| entry.text == text) {
            Some(entry) => entry.spans.push(span),
            None => seen.push(Seen {
                text,
                tokens: n,
                line: line_of(src, span.start),
                spans: vec![span],
                blocked,
            }),
        }
    }
    let names = |g: &lattice_ast::surface::Generics| {
        g.params
            .iter()
            .map(|p| match p {
                GenericParam::Type(id, _) | GenericParam::Const(id, _) => id.name.clone(),
                GenericParam::Lifetime(l, _) => format!("'{l}"),
            })
            .collect::<std::collections::BTreeSet<String>>()
    };
    for item in items {
        match &item.kind {
            ItemKind::Fn(f) => {
                let g = names(&f.generics);
                for p in &f.params {
                    if let Some(t) = p.ty() {
                        record(src, tokens, t, &g, &mut seen);
                    }
                }
                if let Some(r) = &f.ret {
                    for c in &r.components {
                        record(src, tokens, &c.ty, &g, &mut seen);
                    }
                }
            }
            ItemKind::Struct(st) => {
                let g = names(&st.generics);
                for field in &st.fields {
                    record(src, tokens, &field.ty, &g, &mut seen);
                }
            }
            ItemKind::Enum(en) => {
                let g = names(&en.generics);
                for variant in &en.variants {
                    for t in &variant.payload {
                        record(src, tokens, t, &g, &mut seen);
                    }
                }
            }
            ItemKind::Trait(tr) => {
                let g = names(&tr.generics);
                for it in &tr.items {
                    if let TraitItem::Fn(f) = it {
                        for p in &f.params {
                            if let Some(t) = p.ty() {
                                record(src, tokens, t, &g, &mut seen);
                            }
                        }
                        if let Some(r) = &f.ret {
                            for c in &r.components {
                                record(src, tokens, &c.ty, &g, &mut seen);
                            }
                        }
                    }
                }
            }
            ItemKind::Impl(im) => {
                let g = names(&im.generics);
                for it in &im.items {
                    if let ImplItem::Fn(f) = it {
                        for p in &f.params {
                            if let Some(t) = p.ty() {
                                record(src, tokens, t, &g, &mut seen);
                            }
                        }
                        if let Some(r) = &f.ret {
                            for c in &r.components {
                                record(src, tokens, &c.ty, &g, &mut seen);
                            }
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    for Seen {
        text,
        tokens,
        line,
        spans,
        blocked,
    } in seen
    {
        // The count is the token run's length, not the word count of the
        // canonical spelling: `Option[u64]` is four tokens and one word
        // (`docs/TYPES.md` §3 B counts tokens).
        let kind = if tokens > TYPE_BUDGET {
            Some(TypeFindingKind::Bloat)
        } else if spans.len() > 1 {
            Some(TypeFindingKind::Repeat)
        } else {
            None
        };
        if let Some(kind) = kind {
            out.push(TypeFinding {
                line,
                kind,
                text,
                tokens,
                repeats: spans.len(),
                blocked,
                spans,
            });
        }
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
        if finding.kind != TypeFindingKind::Repeat || finding.blocked.is_some() {
            continue;
        }
        // Already canonical: `type_findings` stores the spelling the whole
        // mode speaks (`Result[(), FmtErr]`), so the declaration is that text.
        let spelled = finding.text.clone();
        let name = unique_name(&spelled, &taken);
        taken.push(name.clone());
        declarations.push(format!("pub type {name} = {spelled};"));
        for span in &finding.spans {
            edits.push(Edit {
                start: span.start,
                end: span.end,
                replacement: name.clone(),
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
            why: "the named types follow `docs/TYPES.md` §3 B: a signature is atomic or a name"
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
        .filter(|(_, f)| f.kind == TypeFindingKind::Repeat && f.blocked.is_none())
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

/// A mechanical alias name: the constructor followed by its arguments, so
/// `Option[u64]` becomes `OptionU64` and `Result[(), FmtErr]` becomes
/// `ResultFmtErr` (`docs/TYPES.md` §3 C: the name is derived from the type, never
/// chosen). A nested argument contributes only its head, and a name that is
/// still too long falls back to `<Constructor><n>`; a collision is resolved the
/// same way. Both fallbacks keep the rule mechanical.
fn unique_name(spelled: &str, taken: &[String]) -> String {
    let head_len = spelled
        .find(|c: char| !(c.is_alphanumeric() || c == '_'))
        .unwrap_or(spelled.len());
    let (head, rest) = spelled.split_at(head_len);
    let mut parts = vec![head.to_string()];
    let inner = rest.strip_prefix('[').and_then(|r| r.strip_suffix(']'));
    if let Some(inner) = inner {
        let mut depth = 0i32;
        let mut arg = String::new();
        let mut args: Vec<String> = Vec::new();
        for c in inner.chars() {
            match c {
                '[' | '(' => depth += 1,
                ']' | ')' => depth -= 1,
                ',' if depth == 0 => {
                    args.push(std::mem::take(&mut arg));
                    continue;
                }
                _ => {}
            }
            arg.push(c);
        }
        args.push(arg);
        for a in args {
            let a = a.trim();
            if a.is_empty() || a == "()" {
                continue;
            }
            let head_end = a
                .find(|c: char| !(c.is_alphanumeric() || c == '_' || c == ':'))
                .unwrap_or(a.len());
            let mut word = a[..head_end].to_string();
            if let Some(last) = word.rsplit("::").next() {
                word = last.to_string();
            }
            let mut chars = word.chars();
            if let Some(first) = chars.next() {
                parts.push(format!("{}{}", first.to_uppercase(), chars.as_str()));
            }
        }
    }
    let base: String = parts.concat();
    let base = if base.len() <= 32 {
        base
    } else {
        head.to_string()
    };
    if !taken.contains(&base) {
        return base;
    }
    for n in 2.. {
        let candidate = format!("{base}{n}");
        if !taken.contains(&candidate) {
            return candidate;
        }
    }
    unreachable!("the ordinal loop always returns")
}

fn render_from_text(text: &str) -> String {
    let mut out = String::new();
    let mut prev: Option<&str> = None;
    for s in text.split(' ') {
        let word = s.chars().all(|c| c.is_alphanumeric() || c == '_');
        let prev_word = prev.map(|p| p.chars().all(|c| c.is_alphanumeric() || c == '_'));
        if (prev_word == Some(true) && word) || (prev == Some(",") && word) {
            out.push(' ');
        }
        out.push_str(s);
        prev = Some(s);
    }
    out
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
            TypeFindingKind::Bloat => format!("type is {} tokens (budget {TYPE_BUDGET})", f.tokens),
            TypeFindingKind::Repeat => format!("type is written {} times in this file", f.repeats),
        };
        let tail = match &f.blocked {
            Some(why) => format!("not aliasable: {why}"),
            None => "name it with a `type` alias (docs/TYPES.md §3 B)".to_string(),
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
        assert_eq!(repeats[0].text, "Result[(), Self::Error]");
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
        // would not compile; the finding says so instead (`docs/TYPES.md` §3 C).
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
