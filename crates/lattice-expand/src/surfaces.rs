//! Sandboxed `surface` declarations: pattern rules and grammar productions
//! under one checked contract (SPEC §3.4).
//!
//! A surface is a *front-end convenience*: expansion is bounded (depth 64,
//! token and node budgets, optional per-declaration `bound`), hygienic for
//! introduced binders, and may not touch the filesystem, environment or
//! network. An unexpanded invocation that reaches lowering is rejected
//! (`E1004/UNEXPANDED`), never guessed at.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    Item, ItemKind, SurfaceBindMode, SurfaceBinding, SurfaceContext, SurfaceDecl, SyntaxAlt,
    SyntaxAtom, SyntaxRule, TokenTree,
};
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

/// The surface table of a crate: one mechanism (§3.4) — every `surface`
/// block is a `SurfaceRuleSet` of pattern rules plus grammar productions,
/// with its context, binding modes and token bound.
#[derive(Clone, Debug, Default)]
pub struct SurfaceTable {
    pub tokens: BTreeMap<String, SurfaceRuleSet>,
}

/// Total size of a surface grammar, for the expansion budget.
pub const MAX_GRAMMAR_ATOMS: usize = 256;

/// One surface definition: token patterns first, productions second.
#[derive(Clone, Debug, Default)]
pub struct SurfaceRuleSet {
    pub name: String,
    pub rules: Vec<(TokenTree, TokenTree)>,
    /// Productions in declaration order; the first is the entry point.
    pub productions: Vec<SyntaxRule>,
    pub context: SurfaceContext,
    pub bindings: Vec<SurfaceBinding>,
    pub bound_tokens: Option<usize>,
    pub span: Span,
}

impl SurfaceTable {
    pub fn collect(items: &[Item]) -> (SurfaceTable, Vec<Diagnostic>) {
        let mut t = SurfaceTable::default();
        let mut out = Vec::new();
        for item in items {
            if let ItemKind::Surface(m) = &item.kind {
                match surface_rules(m) {
                    Ok(rs) => {
                        if t.tokens.insert(m.name.name.clone(), rs).is_some() {
                            out.push(duplicate(&m.name.name, m.span));
                        }
                    }
                    Err(d) => out.push(d),
                }
            }
        }
        (t, out)
    }

    pub fn is_surface(&self, name: &str) -> bool {
        self.tokens.contains_key(name)
    }

    /// Expand one invocation to the token stream of its body (any context).
    pub fn expand_tokens(
        &self,
        name: &str,
        args: &[TokenTree],
        depth: usize,
        span: Span,
    ) -> Result<Vec<TokenTree>, Diagnostic> {
        self.expand_tokens_in(name, args, depth, span, SurfaceContext::Any)
    }

    /// Expand one invocation expected in `expected` context (`Item` at item
    /// level, `Expr` in expression position). A surface declared for the
    /// other context is refused here, never silently expanded.
    pub fn expand_tokens_in(
        &self,
        name: &str,
        args: &[TokenTree],
        depth: usize,
        span: Span,
        expected: SurfaceContext,
    ) -> Result<Vec<TokenTree>, Diagnostic> {
        if depth >= MAX_DEPTH {
            return Err(Diagnostic::new(
                ErrorCode::Macro,
                span,
                format!("surface expansion exceeded depth {MAX_DEPTH}"),
            )
            .with_subcode("MACRO_DEPTH"));
        }
        let set = self.tokens.get(name).ok_or_else(|| undefined(name, span))?;
        if expected != SurfaceContext::Any
            && set.context != SurfaceContext::Any
            && set.context != expected
        {
            let (want, got) = match (expected, set.context) {
                (SurfaceContext::Item, SurfaceContext::Expr) => ("item", "expression"),
                (SurfaceContext::Expr, SurfaceContext::Item) => ("expression", "item"),
                _ => ("item", "expression"),
            };
            return Err(Diagnostic::new(
                ErrorCode::Macro,
                span,
                format!("surface `{name}!` is declared for {got} context, not {want} context"),
            )
            .with_subcode("MACRO_CONTEXT"));
        }
        let token_limit = set.bound_tokens.unwrap_or(MAX_TOKENS).min(MAX_TOKENS);
        for (lhs, rhs) in &set.rules {
            if let Some(binds) = match_tt(lhs, args) {
                // Hygiene: mark the identifiers the *template* introduces before
                // the caller's fragments are spliced in, so a macro can never
                // capture a name at the invocation site.
                let marked = hygienic(std::slice::from_ref(rhs), depth);
                let out = flatten(substitute(&marked[0], &binds));
                if count_tokens(&out) > token_limit {
                    return Err(Diagnostic::new(
                        ErrorCode::Macro,
                        span,
                        format!("expansion of `{name}!` exceeds {token_limit} tokens"),
                    )
                    .with_subcode("MACRO_BUDGET"));
                }
                return Ok(out);
            }
        }
        // Grammar productions (§3.4): the first production is the entry
        // point; matching is ordered backtracking trial over the whole
        // grammar, and an alternative expands through its template (or
        // the concatenation of its captures when it has none). The
        // expansion already is a token stream — it goes through the same
        // hygiene and token budget as a pattern rule.
        if !set.productions.is_empty() {
            let entry = &set.productions[0].name.name;
            let mut gram = Grammar::new(&set.productions, depth);
            if let Some(out) = gram.match_entry(entry, args, span) {
                let out = flatten(out);
                if count_tokens(&out) > token_limit {
                    return Err(Diagnostic::new(
                        ErrorCode::Macro,
                        span,
                        format!("expansion of `{name}!` exceeds {token_limit} tokens"),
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
                ItemKind::SurfaceInvoke {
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
        let expanded = match self.expand_tokens_in(name, tokens, depth, span, SurfaceContext::Item)
        {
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
                ItemKind::SurfaceInvoke {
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
        format!("surface `{name}!` is defined twice"),
    )
    .with_subcode("DUPLICATE")
}

fn undefined(name: &str, span: Span) -> Diagnostic {
    Diagnostic::new(ErrorCode::Macro, span, format!("unknown surface `{name}!`"))
        .with_subcode("UNKNOWN_MACRO")
}

fn surface_rules(m: &SurfaceDecl) -> Result<SurfaceRuleSet, Diagnostic> {
    if m.pattern_rules.is_empty() && m.productions.is_empty() {
        return Err(Diagnostic::new(
            ErrorCode::Macro,
            m.span,
            format!("surface `{0}!` has no rules", m.name.name),
        )
        .with_subcode("MACRO_NO_RULE"));
    }
    validate_grammar(&m.productions, &m.name.name, m.span)?;
    validate_bindings(m)?;
    if let Some(limit) = m.bound_tokens {
        if limit > MAX_TOKENS {
            return Err(err_at(
                m.span,
                format!(
                    "surface `{}`!: bound tokens {limit} exceeds the {MAX_TOKENS} budget",
                    m.name.name
                ),
            ));
        }
    }
    Ok(SurfaceRuleSet {
        name: m.name.name.clone(),
        rules: m
            .pattern_rules
            .iter()
            .map(|r| (r.lhs.clone(), r.rhs.clone()))
            .collect(),
        productions: m.productions.clone(),
        context: m.context,
        bindings: m.bindings.clone(),
        bound_tokens: m.bound_tokens,
        span: m.span,
    })
}

/// `bind` clause validation (§3.4): every bound name must be a named
/// capture of this surface (production `$name:sort` or pattern
/// `$name:kind`), no name may bind twice, and `def`/`export` require an
/// `ident` capture — only an identifier can define or export an item.
fn validate_bindings(m: &SurfaceDecl) -> Result<(), Diagnostic> {
    let mut captures: BTreeMap<String, String> = BTreeMap::new();
    fn named_kind(atom: &SyntaxAtom) -> String {
        match atom {
            SyntaxAtom::Ident(id) => {
                if is_builtin_fragment(id.name.as_str()) {
                    id.name.clone()
                } else {
                    format!("nonterminal:{}", id.name)
                }
            }
            SyntaxAtom::Group { .. } => "group".to_string(),
            SyntaxAtom::Named { atom, .. } => named_kind(atom),
            SyntaxAtom::Str(_) => "literal".to_string(),
        }
    }
    fn collect_named(atoms: &[SyntaxAtom], out: &mut BTreeMap<String, String>) {
        for a in atoms {
            match a {
                SyntaxAtom::Named { name, atom } => {
                    out.entry(name.name.clone())
                        .or_insert_with(|| named_kind(atom));
                    collect_named(std::slice::from_ref(atom.as_ref()), out);
                }
                SyntaxAtom::Group { alts, .. } => {
                    for alt in alts {
                        collect_named(alt, out);
                    }
                }
                _ => {}
            }
        }
    }
    for prod in &m.productions {
        for alt in &prod.alts {
            collect_named(&alt.atoms, &mut captures);
        }
    }
    fn collect_pattern(tt: &TokenTree, out: &mut BTreeMap<String, String>) {
        let inner = match tt {
            TokenTree::Delimited { inner, .. } => inner,
            TokenTree::Leaf(_) => return,
        };
        let mut i = 0;
        while i < inner.len() {
            let is_dollar = matches!(
                &inner[i],
                TokenTree::Leaf(Token {
                    kind: TokenKind::P(Punct::Dollar),
                    ..
                })
            );
            if is_dollar {
                if let (
                    Some(TokenTree::Leaf(Token {
                        kind: TokenKind::Ident(name),
                        ..
                    })),
                    Some(TokenTree::Leaf(Token {
                        kind: TokenKind::P(Punct::Colon),
                        ..
                    })),
                    Some(TokenTree::Leaf(Token {
                        kind: TokenKind::Ident(kind),
                        ..
                    })),
                ) = (inner.get(i + 1), inner.get(i + 2), inner.get(i + 3))
                {
                    out.entry(name.clone()).or_insert_with(|| kind.clone());
                }
            }
            if let TokenTree::Delimited { .. } = &inner[i] {
                collect_pattern(&inner[i], out);
            }
            i += 1;
        }
    }
    for r in &m.pattern_rules {
        collect_pattern(&r.lhs, &mut captures);
    }
    let mut seen: BTreeMap<String, ()> = BTreeMap::new();
    for b in &m.bindings {
        let n = b.name.name.as_str();
        if seen.insert(n.to_string(), ()).is_some() {
            return Err(err_at(
                b.span,
                format!("surface `{}`!: capture `${n}` is bound twice", m.name.name),
            ));
        }
        let Some(kind) = captures.get(n) else {
            return Err(err_at(
                b.span,
                format!(
                    "surface `{}`!: bind `${n}` names no capture of this surface",
                    m.name.name
                ),
            ));
        };
        if matches!(b.mode, SurfaceBindMode::Def | SurfaceBindMode::Export) && kind != "ident" {
            return Err(err_at(
                b.span,
                format!(
                    "surface `{}`!: bind `${n}` as {:?} requires an `ident` capture, found `{kind}`",
                    m.name.name, b.mode
                ),
            ));
        }
    }
    Ok(())
}

/// Declaration-time grammar checks (§3.4, `E1003/MACRO_GRAMMAR`): every
/// nonterminal must be declared or a builtin fragment category, no
/// production may repeat, delimiter literals must balance within each
/// alternative (a group's alternatives must all leave the same residual
/// delimiter stack), named captures must be unique and visible, template
/// holes must resolve, every production must be reachable from the entry
/// and productive, and the grammar must fit the input-size budget.
/// Matching itself is ordered backtracking trial (§3.4, no strict LL(1)).
fn validate_grammar(
    productions: &[SyntaxRule],
    surface_name: &str,
    span: Span,
) -> Result<(), Diagnostic> {
    let mut declared: BTreeMap<&str, &SyntaxRule> = BTreeMap::new();
    let mut atoms_total = 0usize;
    for p in productions {
        if declared.insert(p.name.name.as_str(), p).is_some() {
            return Err(err_at(
                p.span,
                format!(
                    "surface `{surface_name}!`: production `{}` is declared twice",
                    p.name.name
                ),
            ));
        }
        for alt in &p.alts {
            atoms_total += count_atoms(&alt.atoms);
        }
    }
    if atoms_total > MAX_GRAMMAR_ATOMS {
        return Err(err_at(
            span,
            format!(
                "surface `{surface_name}!`: grammar has {atoms_total} atoms, over the {MAX_GRAMMAR_ATOMS} budget"
            ),
        ));
    }
    fn check_idents(
        atoms: &[SyntaxAtom],
        declared: &BTreeMap<&str, &SyntaxRule>,
        surface_name: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        for a in atoms {
            match a {
                SyntaxAtom::Ident(id) => {
                    let n = id.name.as_str();
                    if !declared.contains_key(n) && !is_builtin_fragment(n) {
                        return Err(err_at(
                            span,
                            format!(
                                "surface `{surface_name}!`: unknown nonterminal or fragment `{n}`"
                            ),
                        ));
                    }
                }
                SyntaxAtom::Group { alts, .. } => {
                    for alt in alts {
                        check_idents(alt, declared, surface_name, span)?;
                    }
                }
                SyntaxAtom::Named { atom, .. } => {
                    check_idents(
                        std::slice::from_ref(atom.as_ref()),
                        declared,
                        surface_name,
                        span,
                    )?;
                }
                SyntaxAtom::Str(_) => {}
            }
        }
        Ok(())
    }
    fn walk_delims(
        atoms: &[SyntaxAtom],
        stack: &mut Vec<char>,
        surface_name: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        for a in atoms {
            match a {
                SyntaxAtom::Str(s) => match s.as_str() {
                    "{" | "(" | "[" => stack.push(s.chars().next().unwrap()),
                    "}" | ")" | "]" => {
                        let want = match s.as_str() {
                            "}" => '{',
                            ")" => '(',
                            _ => '[',
                        };
                        if stack.pop() != Some(want) {
                            return Err(err_at(
                                span,
                                format!(
                                    "surface `{surface_name}!`: unmatched delimiter literal `{s}`"
                                ),
                            ));
                        }
                    }
                    _ => {}
                },
                SyntaxAtom::Group { alts, .. } => {
                    // Every alternative must leave the same residual stack.
                    let mut residual: Option<Vec<char>> = None;
                    for alt in alts {
                        let mut trial = stack.clone();
                        walk_delims(alt, &mut trial, surface_name, span)?;
                        match &residual {
                            None => residual = Some(trial),
                            Some(r) if *r == trial => {}
                            Some(_) => {
                                return Err(err_at(
                                    span,
                                    format!(
                                        "surface `{surface_name}!`: group alternatives leave different delimiter stacks"
                                    ),
                                ));
                            }
                        }
                    }
                    if let Some(r) = residual {
                        *stack = r;
                    }
                }
                SyntaxAtom::Named { atom, .. } => {
                    walk_delims(
                        std::slice::from_ref(atom.as_ref()),
                        stack,
                        surface_name,
                        span,
                    )?;
                }
                SyntaxAtom::Ident(_) => {}
            }
        }
        Ok(())
    }
    fn check_named(
        atoms: &[SyntaxAtom],
        top_level: bool,
        seen: &mut BTreeMap<String, ()>,
        surface_name: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        for a in atoms {
            match a {
                SyntaxAtom::Named { name, atom } => {
                    if !top_level {
                        return Err(err_at(
                            span,
                            format!(
                                "surface `{surface_name}!`: named capture `${}` is nested inside a group and would not be visible in the template; name the group instead",
                                name.name
                            ),
                        ));
                    }
                    if matches!(atom.as_ref(), SyntaxAtom::Str(_)) {
                        return Err(err_at(
                            span,
                            format!(
                                "surface `{surface_name}!`: named capture `${}` cannot bind a literal",
                                name.name
                            ),
                        ));
                    }
                    if seen.insert(name.name.clone(), ()).is_some() {
                        return Err(err_at(
                            span,
                            format!(
                                "surface `{surface_name}!`: capture `${}` is named twice in one alternative",
                                name.name
                            ),
                        ));
                    }
                    check_named(
                        std::slice::from_ref(atom.as_ref()),
                        false,
                        seen,
                        surface_name,
                        span,
                    )?;
                }
                SyntaxAtom::Group { alts, .. } => {
                    for alt in alts {
                        check_named(alt, false, seen, surface_name, span)?;
                    }
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn capture_count(atoms: &[SyntaxAtom]) -> usize {
        atoms
            .iter()
            .map(|a| match a {
                SyntaxAtom::Str(_) => 0,
                SyntaxAtom::Ident(_) => 1,
                SyntaxAtom::Named { .. } => 1,
                SyntaxAtom::Group { alts, .. } => {
                    if seq_captures(alts.iter().flatten()) {
                        1
                    } else {
                        0
                    }
                }
            })
            .sum()
    }
    fn validate_template(
        template: &TokenTree,
        caps: usize,
        named: &BTreeMap<String, ()>,
        surface_name: &str,
        span: Span,
    ) -> Result<(), Diagnostic> {
        fn is_dollar(tt: &TokenTree) -> bool {
            matches!(
                tt,
                TokenTree::Leaf(Token {
                    kind: TokenKind::P(Punct::Dollar),
                    ..
                })
            )
        }
        fn walk(
            ts: &[TokenTree],
            caps: usize,
            named: &BTreeMap<String, ()>,
            surface_name: &str,
            span: Span,
        ) -> Result<(), Diagnostic> {
            let mut i = 0;
            while i < ts.len() {
                if is_dollar(&ts[i]) {
                    match ts.get(i + 1) {
                        Some(TokenTree::Leaf(Token {
                            kind: TokenKind::Int { text, .. },
                            ..
                        })) => {
                            let n: usize = text.parse().unwrap_or(0);
                            if n < 1 || n > caps {
                                return Err(err_at(
                                    span,
                                    format!(
                                        "surface `{surface_name}!`: template hole `${n}` is out of range (this alternative captures {caps})"
                                    ),
                                ));
                            }
                            i += 2;
                            continue;
                        }
                        Some(TokenTree::Leaf(Token {
                            kind: TokenKind::Ident(name),
                            ..
                        })) => {
                            if !named.contains_key(name.as_str()) {
                                return Err(err_at(
                                    span,
                                    format!(
                                        "surface `{surface_name}!`: template hole `${name}` names no capture of this alternative"
                                    ),
                                ));
                            }
                            i += 2;
                            continue;
                        }
                        _ => {
                            return Err(err_at(
                                span,
                                format!(
                                    "surface `{surface_name}!`: template `$` must be followed by a hole number or a capture name"
                                ),
                            ));
                        }
                    }
                }
                if let TokenTree::Delimited { inner, .. } = &ts[i] {
                    walk(inner, caps, named, surface_name, span)?;
                }
                i += 1;
            }
            Ok(())
        }
        match template {
            TokenTree::Delimited { inner, .. } => walk(inner, caps, named, surface_name, span),
            TokenTree::Leaf(_) => walk(
                std::slice::from_ref(template),
                caps,
                named,
                surface_name,
                span,
            ),
        }
    }
    for p in productions {
        for alt in &p.alts {
            check_idents(&alt.atoms, &declared, surface_name, p.span)?;
            let mut stack: Vec<char> = Vec::new();
            walk_delims(&alt.atoms, &mut stack, surface_name, p.span)?;
            if let Some(c) = stack.last() {
                return Err(err_at(
                    p.span,
                    format!("surface `{surface_name}!`: unclosed delimiter literal `{c}`"),
                ));
            }
            let mut named: BTreeMap<String, ()> = BTreeMap::new();
            check_named(&alt.atoms, true, &mut named, surface_name, p.span)?;
            if let Some(t) = &alt.template {
                validate_template(t, capture_count(&alt.atoms), &named, surface_name, p.span)?;
            }
        }
    }
    if let Some(entry) = productions.first() {
        // Reachability: every production must be reachable from the entry.
        fn visit(
            atoms: &[SyntaxAtom],
            declared: &BTreeMap<&str, &SyntaxRule>,
            reachable: &mut std::collections::BTreeSet<String>,
            stack: &mut Vec<String>,
        ) {
            for a in atoms {
                match a {
                    SyntaxAtom::Ident(id) => {
                        let n = id.name.clone();
                        if declared.contains_key(n.as_str()) && reachable.insert(n.clone()) {
                            stack.push(n);
                        }
                    }
                    SyntaxAtom::Group { alts, .. } => {
                        for alt in alts {
                            visit(alt, declared, reachable, stack);
                        }
                    }
                    SyntaxAtom::Named { atom, .. } => {
                        visit(
                            std::slice::from_ref(atom.as_ref()),
                            declared,
                            reachable,
                            stack,
                        );
                    }
                    SyntaxAtom::Str(_) => {}
                }
            }
        }
        let mut reachable: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        let mut stack: Vec<String> = vec![entry.name.name.clone()];
        reachable.insert(entry.name.name.clone());
        while let Some(n) = stack.pop() {
            if let Some(rule) = declared.get(n.as_str()) {
                for alt in &rule.alts {
                    visit(&alt.atoms, &declared, &mut reachable, &mut stack);
                }
            }
        }
        for p in productions {
            if !reachable.contains(&p.name.name) {
                return Err(err_at(
                    p.span,
                    format!(
                        "surface `{surface_name}!`: production `{}` is unreachable from entry `{}`",
                        p.name.name, entry.name.name
                    ),
                ));
            }
        }
        // Productivity: fixpoint over productions that can derive some
        // terminal/fragment input. An unproductive production would make
        // every invocation through it fail forever — a grammar ghost.
        fn atom_productive(
            a: &SyntaxAtom,
            declared: &BTreeMap<&str, &SyntaxRule>,
            productive: &BTreeMap<String, bool>,
        ) -> bool {
            match a {
                SyntaxAtom::Str(_) => true,
                SyntaxAtom::Ident(id) => {
                    if declared.contains_key(id.name.as_str()) {
                        productive.get(&id.name).copied().unwrap_or(false)
                    } else {
                        true
                    }
                }
                SyntaxAtom::Named { atom, .. } => atom_productive(atom, declared, productive),
                SyntaxAtom::Group { alts, repeat } => match repeat {
                    Some('*') | Some('?') => true,
                    _ => alts
                        .iter()
                        .any(|alt| alt.iter().all(|x| atom_productive(x, declared, productive))),
                },
            }
        }
        let mut productive: BTreeMap<String, bool> = productions
            .iter()
            .map(|p| (p.name.name.clone(), false))
            .collect();
        loop {
            let mut changed = false;
            for p in productions {
                if productive.get(&p.name.name).copied().unwrap_or(false) {
                    continue;
                }
                let ok = p.alts.iter().any(|alt| {
                    alt.atoms
                        .iter()
                        .all(|a| atom_productive(a, &declared, &productive))
                });
                if ok {
                    productive.insert(p.name.name.clone(), true);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        for p in productions {
            if !productive.get(&p.name.name).copied().unwrap_or(false) {
                return Err(err_at(
                    p.span,
                    format!(
                        "surface `{surface_name}!`: production `{}` cannot derive any input (unproductive)",
                        p.name.name
                    ),
                ));
            }
        }
    }
    Ok(())
}

fn err_at(span: Span, msg: String) -> Diagnostic {
    Diagnostic::new(ErrorCode::Macro, span, msg).with_subcode("MACRO_GRAMMAR")
}

fn count_atoms(atoms: &[SyntaxAtom]) -> usize {
    atoms
        .iter()
        .map(|a| match a {
            SyntaxAtom::Group { alts, .. } => {
                1 + alts.iter().map(|g| count_atoms(g)).sum::<usize>()
            }
            SyntaxAtom::Named { atom, .. } => count_atoms(std::slice::from_ref(atom.as_ref())),
            _ => 1,
        })
        .sum()
}

fn is_builtin_fragment(name: &str) -> bool {
    matches!(
        name,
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
            | "int"
            | "float"
            | "str"
            | "char"
            | "lifetime"
    )
}

/// Grammar matcher for production rules (§3.4).
///
/// Matching runs over the **flattened** invocation body: delimited groups
/// become opening/closing punct leaves, so a `"{"`/`"}"` literal penetrates
/// the invocation's groups for free. An atom match yields `(end, capture)`
/// where `capture` is `Some` exactly for capturing atoms — literals yield
/// none, a fragment yields its tokens, a nonterminal yields its expansion
/// (bottom-up), a group yields the concatenation of its inner captures
/// (so template hole numbering `$1..$k` is stable regardless of how many
/// iterations a repetition took). States are `(position, captures)`;
/// equal positions keep the first captures (ordered trial, first match
/// wins — the same priority pattern rules have).
pub struct Grammar<'a> {
    rules: BTreeMap<String, &'a SyntaxRule>,
    steps: usize,
    /// Invocation nesting depth of the enclosing expansion — the hygiene
    /// suffix base for template-introduced binders.
    base_depth: usize,
}

/// Backstop on matcher work per invocation (the state space is already
/// bounded by positions × productions; this guards pathological grammars).
const MAX_GRAMMAR_STEPS: usize = 1_000_000;
/// Nonterminal nesting depth (left recursion dies here, not in a loop).
const MAX_GRAMMAR_DEPTH: usize = 64;

/// One captured fragment: its tokens plus the capture name when the
/// atom was written `$name:(atom)` (positional templates still see the
/// captures in order, named templates look the name up).
#[derive(Clone)]
struct Capture {
    name: Option<String>,
    tokens: Vec<Token>,
}

#[derive(Clone)]
struct MatchState {
    end: usize,
    caps: Vec<Capture>,
}

impl<'a> Grammar<'a> {
    pub fn new(rules: &[SyntaxRule], base_depth: usize) -> Grammar<'_> {
        let mut map = BTreeMap::new();
        for r in rules {
            map.insert(r.name.name.clone(), r);
        }
        Grammar {
            rules: map,
            steps: 0,
            base_depth,
        }
    }

    /// Match the entry production against the whole invocation body.
    pub fn match_entry(
        &mut self,
        entry: &str,
        args: &[TokenTree],
        _span: Span,
    ) -> Option<Vec<TokenTree>> {
        let input = flatten_input(args);
        let alts = self.rules.get(entry)?.alts.clone();
        for alt in &alts {
            let states = self.match_seq(&alt.atoms, &input, 0, 0);
            for st in states {
                if st.end == input.len() {
                    let toks = expand_alt(alt, &st.caps, self.base_depth);
                    return Some(toks.into_iter().map(TokenTree::Leaf).collect());
                }
            }
        }
        None
    }

    fn aborted(&mut self) -> bool {
        self.steps > MAX_GRAMMAR_STEPS
    }

    fn match_seq(
        &mut self,
        atoms: &[SyntaxAtom],
        input: &[Token],
        pos: usize,
        depth: usize,
    ) -> Vec<MatchState> {
        self.steps += 1;
        if self.aborted() || depth > MAX_GRAMMAR_DEPTH {
            return Vec::new();
        }
        let mut states = vec![MatchState {
            end: pos,
            caps: Vec::new(),
        }];
        for atom in atoms {
            let mut next: Vec<MatchState> = Vec::new();
            for st in &states {
                for (end, cap) in self.match_atom(atom, input, st.end, depth) {
                    if next.iter().any(|s| s.end == end) {
                        continue;
                    }
                    let mut caps = st.caps.clone();
                    if let Some(c) = cap {
                        caps.push(c);
                    }
                    next.push(MatchState { end, caps });
                }
            }
            states = next;
            if states.is_empty() {
                break;
            }
        }
        states
    }

    /// All matches of one atom at `pos`: `(end, capture)` pairs in priority
    /// order (first match wins on equal ends).
    fn match_atom(
        &mut self,
        atom: &SyntaxAtom,
        input: &[Token],
        pos: usize,
        depth: usize,
    ) -> Vec<(usize, Option<Capture>)> {
        self.steps += 1;
        if self.aborted() {
            return Vec::new();
        }
        match atom {
            SyntaxAtom::Named { name, atom } => {
                let hole = name.name.clone();
                self.match_atom(atom, input, pos, depth)
                    .into_iter()
                    .map(|(end, cap)| {
                        let tokens = cap
                            .map(|c| c.tokens)
                            .unwrap_or_else(|| input[pos..end].to_vec());
                        (
                            end,
                            Some(Capture {
                                name: Some(hole.clone()),
                                tokens,
                            }),
                        )
                    })
                    .collect()
            }
            SyntaxAtom::Str(lit) => match_literal(lit, input, pos)
                .map(|end| vec![(end, None)])
                .unwrap_or_default(),
            SyntaxAtom::Ident(id) => {
                let name = id.name.as_str();
                if let Some(rule) = self.rules.get(name) {
                    // A declared production shadows a builtin fragment.
                    let alts = rule.alts.clone();
                    let mut out: Vec<(usize, Option<Capture>)> = Vec::new();
                    for alt in &alts {
                        for st in self.match_seq(&alt.atoms, input, pos, depth + 1) {
                            if out.iter().any(|(e, _)| *e == st.end) {
                                continue;
                            }
                            out.push((
                                st.end,
                                Some(Capture {
                                    name: None,
                                    tokens: expand_alt(alt, &st.caps, self.base_depth + depth),
                                }),
                            ));
                        }
                    }
                    out
                } else if is_builtin_fragment(name) {
                    self.match_fragment(name, input, pos)
                        .into_iter()
                        .map(|(end, toks)| {
                            (
                                end,
                                Some(Capture {
                                    name: None,
                                    tokens: toks,
                                }),
                            )
                        })
                        .collect()
                } else {
                    Vec::new()
                }
            }
            SyntaxAtom::Group { alts, repeat } => match repeat {
                None => {
                    let captures = seq_captures(alts.iter().flatten());
                    dedup_ends(alts.iter().flat_map(|alt| {
                        self.match_seq(alt, input, pos, depth)
                            .into_iter()
                            .map(move |st| (st.end, wrap_caps(st.caps, captures)))
                    }))
                }
                Some('?') => {
                    let captures = seq_captures(alts.iter().flatten());
                    let mut out = dedup_ends(alts.iter().flat_map(|alt| {
                        self.match_seq(alt, input, pos, depth)
                            .into_iter()
                            .map(move |st| (st.end, wrap_caps(st.caps, captures)))
                    }));
                    if !out.iter().any(|(e, _)| *e == pos) {
                        out.push((pos, wrap_caps(Vec::new(), captures)));
                    }
                    out
                }
                Some('*') | Some('+') => {
                    let captures = seq_captures(alts.iter().flatten());
                    let min_one = matches!(repeat, Some('+'));
                    // Per-iteration results; more iterations outrank fewer
                    // (greedy), like a backtracking repetition.
                    let mut per_k: Vec<Vec<(usize, Option<Capture>)>> = Vec::new();
                    if !min_one {
                        per_k.push(vec![(pos, wrap_caps(Vec::new(), captures))]);
                    }
                    let mut frontier = vec![MatchState {
                        end: pos,
                        caps: Vec::new(),
                    }];
                    let mut seen_ends: Vec<usize> = vec![pos];
                    loop {
                        if self.aborted() || per_k.len() > input.len() + 1 {
                            break;
                        }
                        let mut next: Vec<MatchState> = Vec::new();
                        for st in &frontier {
                            for alt in alts {
                                for ist in self.match_seq(alt, input, st.end, depth) {
                                    if next.iter().any(|s| s.end == ist.end) {
                                        continue;
                                    }
                                    let mut caps = st.caps.clone();
                                    caps.extend(ist.caps);
                                    next.push(MatchState { end: ist.end, caps });
                                }
                            }
                        }
                        let fresh: Vec<MatchState> = next
                            .iter()
                            .filter(|s| !seen_ends.contains(&s.end))
                            .cloned()
                            .collect();
                        if fresh.is_empty() {
                            break;
                        }
                        for s in &fresh {
                            seen_ends.push(s.end);
                        }
                        per_k.push(
                            fresh
                                .iter()
                                .map(|s| (s.end, wrap_caps(s.caps.clone(), captures)))
                                .collect(),
                        );
                        frontier = fresh;
                    }
                    dedup_ends(per_k.into_iter().rev().flatten())
                }
                Some(_) => Vec::new(),
            },
        }
    }

    /// Builtin fragment categories (§3.4): the same kinds pattern rules
    /// capture, over the flattened stream. `expr` yields every end that
    /// parses (longest first) so following atoms can backtrack.
    fn match_fragment(
        &mut self,
        name: &str,
        input: &[Token],
        pos: usize,
    ) -> Vec<(usize, Vec<Token>)> {
        let one = |pred: fn(&TokenKind) -> bool, input: &[Token], pos: usize| {
            if input.get(pos).is_some_and(|t| pred(&t.kind)) {
                vec![(pos + 1, vec![input[pos].clone()])]
            } else {
                Vec::new()
            }
        };
        match name {
            "ident" => one(|k| matches!(k, TokenKind::Ident(_)), input, pos),
            "int" => one(|k| matches!(k, TokenKind::Int { .. }), input, pos),
            "float" => one(|k| matches!(k, TokenKind::Float { .. }), input, pos),
            "str" => one(|k| matches!(k, TokenKind::Str(_)), input, pos),
            "char" => one(|k| matches!(k, TokenKind::Char(_)), input, pos),
            "lifetime" => one(|k| matches!(k, TokenKind::Lifetime(_)), input, pos),
            "tt" => {
                if pos < input.len() {
                    vec![(pos + 1, vec![input[pos].clone()])]
                } else {
                    Vec::new()
                }
            }
            "lit" | "literal" => one(
                |k| {
                    matches!(
                        k,
                        TokenKind::Int { .. }
                            | TokenKind::Float { .. }
                            | TokenKind::Str(_)
                            | TokenKind::Char(_)
                            | TokenKind::Bool(_)
                    )
                },
                input,
                pos,
            ),
            "pat" => one(
                |k| {
                    matches!(
                        k,
                        TokenKind::Ident(_)
                            | TokenKind::P(Punct::Underscore)
                            | TokenKind::Int { .. }
                            | TokenKind::Float { .. }
                            | TokenKind::Str(_)
                            | TokenKind::Char(_)
                            | TokenKind::Bool(_)
                    )
                },
                input,
                pos,
            ),
            "block" => match balanced_end(input, pos) {
                Some(end)
                    if matches!(
                        input.get(pos).map(|t| &t.kind),
                        Some(TokenKind::P(Punct::LBrace))
                    ) =>
                {
                    vec![(end, input[pos..end].to_vec())]
                }
                _ => Vec::new(),
            },
            "group" => match balanced_end(input, pos) {
                Some(end) => vec![(end, input[pos..end].to_vec())],
                None => Vec::new(),
            },
            "path" => match path_end(input, pos) {
                Some(end) => vec![(end, input[pos..end].to_vec())],
                None => Vec::new(),
            },
            "ty" => match path_end(input, pos) {
                Some(mut end) => {
                    // One trailing `[...]`/`(...)` group (generic args).
                    if let Some(e2) = balanced_end(input, end) {
                        if matches!(
                            input.get(end).map(|t| &t.kind),
                            Some(TokenKind::P(Punct::LBracket | Punct::LParen))
                        ) {
                            end = e2;
                        }
                    }
                    vec![(end, input[pos..end].to_vec())]
                }
                None => Vec::new(),
            },
            "expr" => {
                let mut out = Vec::new();
                let mut end = input.len();
                while end > pos {
                    self.steps += 1;
                    let leaves: Vec<TokenTree> = input[pos..end]
                        .iter()
                        .cloned()
                        .map(TokenTree::Leaf)
                        .collect();
                    if lattice_parser::parse_expr_tokens(&leaves, false, false).is_ok() {
                        out.push((end, input[pos..end].to_vec()));
                    }
                    end -= 1;
                }
                out
            }
            _ => Vec::new(),
        }
    }
}

/// Does this atom sequence (transitively) contain a capturing atom?
fn seq_captures<'x>(atoms: impl Iterator<Item = &'x SyntaxAtom>) -> bool {
    atoms.into_iter().any(|a| match a {
        SyntaxAtom::Ident(_) => true,
        SyntaxAtom::Group { alts, .. } => seq_captures(alts.iter().flatten()),
        SyntaxAtom::Named { atom, .. } => seq_captures(std::slice::from_ref(atom.as_ref()).iter()),
        SyntaxAtom::Str(_) => false,
    })
}

fn wrap_caps(caps: Vec<Capture>, captures: bool) -> Option<Capture> {
    if captures {
        Some(Capture {
            name: None,
            tokens: concat_caps(&caps),
        })
    } else {
        None
    }
}

fn concat_caps(caps: &[Capture]) -> Vec<Token> {
    caps.iter().flat_map(|c| c.tokens.iter().cloned()).collect()
}

fn dedup_ends(
    items: impl Iterator<Item = (usize, Option<Capture>)>,
) -> Vec<(usize, Option<Capture>)> {
    let mut out: Vec<(usize, Option<Capture>)> = Vec::new();
    for it in items {
        if !out.iter().any(|(e, _)| *e == it.0) {
            out.push(it);
        }
    }
    out
}

/// The expansion of one matched alternative: its template with `$1..$k`
/// and/or `$name` holes bound to the captures, or the concatenation of
/// the captures when it has no template. The template is hygiene-marked
/// *before* the captures are spliced in — the same order the pattern
/// path uses — so a caller's identifier landing in a hole is never
/// renamed, while binders the template itself introduces are.
fn expand_alt(alt: &SyntaxAlt, caps: &[Capture], hyg_depth: usize) -> Vec<Token> {
    match &alt.template {
        Some(t) => {
            let marked = hygienic(std::slice::from_ref(t), hyg_depth);
            let inner: &[TokenTree] = match &marked[0] {
                TokenTree::Delimited { inner, .. } => inner,
                TokenTree::Leaf(_) => &marked[0..1],
            };
            let flat = flatten_input(inner);
            splice_holes(&flat, caps)
        }
        None => concat_caps(caps),
    }
}

/// Splice `$n` (positional) and `$name` (named) holes with captures.
fn splice_holes(flat: &[Token], caps: &[Capture]) -> Vec<Token> {
    enum Hole {
        Index(usize),
        Name(String),
    }
    let mut out = Vec::new();
    let mut i = 0;
    while i < flat.len() {
        let hole = match (&flat[i].kind, flat.get(i + 1).map(|t| &t.kind)) {
            (TokenKind::P(Punct::Dollar), Some(TokenKind::Int { text, .. })) => text
                .parse::<usize>()
                .ok()
                .filter(|n| *n >= 1)
                .map(Hole::Index),
            (TokenKind::P(Punct::Dollar), Some(TokenKind::Ident(name))) => {
                Some(Hole::Name(name.clone()))
            }
            _ => None,
        };
        match hole {
            Some(Hole::Index(n)) => {
                if let Some(c) = caps.get(n - 1) {
                    out.extend(c.tokens.iter().cloned());
                }
                i += 2;
            }
            Some(Hole::Name(name)) => {
                if let Some(c) = caps
                    .iter()
                    .find(|c| c.name.as_deref() == Some(name.as_str()))
                {
                    out.extend(c.tokens.iter().cloned());
                }
                i += 2;
            }
            None => {
                out.push(flat[i].clone());
                i += 1;
            }
        }
    }
    out
}

/// Flatten invocation tokens: groups become punct leaves so delimiter
/// literals penetrate them.
fn flatten_input(ts: &[TokenTree]) -> Vec<Token> {
    let mut out = Vec::new();
    flatten_into(ts, &mut out);
    out
}

fn flatten_into(ts: &[TokenTree], out: &mut Vec<Token>) {
    for t in ts {
        match t {
            TokenTree::Leaf(tok) => out.push(tok.clone()),
            TokenTree::Delimited { delim, inner, span } => {
                out.push(Token::new(TokenKind::P(*delim), *span));
                flatten_into(inner, out);
                out.push(Token::new(
                    TokenKind::P(lattice_ast::core::delimiter_close(*delim)),
                    *span,
                ));
            }
        }
    }
}

/// Source spelling of one token (the same text [`render`] would emit):
/// a grammar literal matches an input token by spelling.
fn token_spelling(t: &Token) -> String {
    match &t.kind {
        TokenKind::Ident(n) => n.clone(),
        TokenKind::Kw(k) => (*k).to_string(),
        TokenKind::Lifetime(l) => format!("'{l}"),
        TokenKind::Int { text, .. } | TokenKind::Float { text, .. } => text.clone(),
        TokenKind::Bool(b) => if *b { "true" } else { "false" }.to_string(),
        TokenKind::Str(v) => format!("\"{}\"", v.replace('\\', "\\\\").replace('"', "\\\"")),
        TokenKind::Char(c) => format!("'{c}'"),
        TokenKind::HashLit(h) | TokenKind::HashIdent(h) => format!("#{h}"),
        TokenKind::ByteStr(_) => "b\"\"".to_string(),
        TokenKind::P(p) => p.as_str().to_string(),
        TokenKind::Eof => String::new(),
    }
}

fn match_literal(lit: &str, input: &[Token], pos: usize) -> Option<usize> {
    let tok = input.get(pos)?;
    let ok = match lit {
        "{" => matches!(tok.kind, TokenKind::P(Punct::LBrace)),
        "}" => matches!(tok.kind, TokenKind::P(Punct::RBrace)),
        "(" => matches!(tok.kind, TokenKind::P(Punct::LParen)),
        ")" => matches!(tok.kind, TokenKind::P(Punct::RParen)),
        "[" => matches!(tok.kind, TokenKind::P(Punct::LBracket)),
        "]" => matches!(tok.kind, TokenKind::P(Punct::RBracket)),
        _ => token_spelling(tok) == lit,
    };
    if ok {
        Some(pos + 1)
    } else {
        None
    }
}

/// End of the balanced group starting at `pos` (inclusive open), if any.
fn balanced_end(input: &[Token], pos: usize) -> Option<usize> {
    let open = match input.get(pos).map(|t| &t.kind) {
        Some(TokenKind::P(p @ (Punct::LBrace | Punct::LParen | Punct::LBracket))) => *p,
        _ => return None,
    };
    let mut stack = vec![open];
    let mut i = pos + 1;
    while i < input.len() {
        if let TokenKind::P(p) = &input[i].kind {
            match p {
                Punct::LBrace | Punct::LParen | Punct::LBracket => stack.push(*p),
                Punct::RBrace | Punct::RParen | Punct::RBracket => {
                    let want = match p {
                        Punct::RBrace => Punct::LBrace,
                        Punct::RParen => Punct::LParen,
                        _ => Punct::LBracket,
                    };
                    if stack.pop() != Some(want) {
                        return None;
                    }
                    if stack.is_empty() {
                        return Some(i + 1);
                    }
                }
                _ => {}
            }
        }
        i += 1;
    }
    None
}

/// `Ident (:: Ident)*` prefix end.
fn path_end(input: &[Token], pos: usize) -> Option<usize> {
    let mut i = pos;
    match input.get(i).map(|t| &t.kind) {
        Some(TokenKind::Ident(_)) => i += 1,
        _ => return None,
    }
    loop {
        let step = matches!(
            input.get(i).map(|t| &t.kind),
            Some(TokenKind::P(Punct::ColonColon))
        ) && matches!(input.get(i + 1).map(|t| &t.kind), Some(TokenKind::Ident(_)));
        if step {
            i += 2;
        } else {
            break;
        }
    }
    Some(i)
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
                } else if after_binder && matches!(n.as_str(), "mut" | "ref") && !prev_dot {
                    // `let mut x` / `let ref x`: the mode word is syntax,
                    // not the binder name — the name follows it (D-124).
                    // Keeping `after_binder` set lets the next word rename.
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

    fn rules(src: &str) -> (SurfaceTable, Vec<Diagnostic>) {
        let f = parse_file(src);
        assert!(
            f.diagnostics.is_empty(),
            "{:?}",
            f.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        SurfaceTable::collect(&f.items)
    }

    #[test]
    fn recognises_macro_definitions() {
        let (t, diags) = rules("surface sq { ($x:tt) => { $x }; }");
        assert!(diags.is_empty(), "{diags:?}");
        assert!(t.is_surface("sq"));
    }

    #[test]
    fn unknown_macro_is_rejected() {
        let (t, _) = rules("surface sq { ($x:tt) => { $x }; }");
        let err = t.expand_tokens("nope", &[], 0, Span::dummy()).unwrap_err();
        assert_eq!(err.subcode, Some("UNKNOWN_MACRO"));
        assert_eq!(err.code, ErrorCode::Macro);
    }

    #[test]
    fn depth_limit_is_enforced() {
        let (t, _) = rules("surface sq { ($x:tt) => { $x }; }");
        let err = t
            .expand_tokens("sq", &[], MAX_DEPTH, Span::dummy())
            .unwrap_err();
        assert_eq!(err.subcode, Some("MACRO_DEPTH"));
    }

    #[test]
    fn item_macro_expands_to_parsed_items() {
        let src = r#"
surface idfn { ($name:ident) => { fn $name() -> u32 { 0 } }; }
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
    fn hygiene_keeps_binder_mode_words() {
        // `let mut tmp`: `mut` is syntax and must survive untouched; only
        // `tmp` is the introduced binder (D-124 — before the fix `mut`
        // itself was renamed and every `let mut` template failed to
        // re-parse after expansion).
        let src = "let mut tmp = 1; tmp";
        let (toks, _) = lattice_parser::lex(src);
        let ts: Vec<TokenTree> = toks
            .into_iter()
            .filter(|t| !matches!(t.kind, TokenKind::Eof))
            .map(TokenTree::Leaf)
            .collect();
        let marked = hygienic(&ts, 2);
        let names: Vec<String> = marked
            .iter()
            .filter_map(|t| match t {
                TokenTree::Leaf(Token {
                    kind: TokenKind::Ident(n),
                    ..
                }) => Some(n.clone()),
                _ => None,
            })
            .collect();
        assert!(names.iter().any(|n| n == "mut"), "{names:?}");
        assert!(names.iter().any(|n| n == "tmp__m2"), "{names:?}");
        assert!(!names.iter().any(|n| n == "mut__m2"), "{names:?}");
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
