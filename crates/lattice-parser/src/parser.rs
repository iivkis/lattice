//! Recursive-descent parser for Surface LATTICE (SPEC §3.1).
//!
//! One token of lookahead everywhere except the three deterministic decision
//! points of §3.1:
//!   (a) block items — classified by the following `;` / `}` or by being a
//!       block-like expression;
//!   (b) generic arguments — disambiguated by attempting a type parse and
//!       falling back to a const expression (the symbol-table kind check is
//!       completed by `lattice-expand`);
//!   (c) macro invocations — two-token lookahead (`IDENT "!" Delim`).

use crate::builtin_fmt;
use crate::lexer::lex;
use lattice_ast::core::ATTRIBUTES;

/// Closed derive family (SPEC §2.1, §12.2): validated by `lattice-expand`,
/// so misuse is `E2008`, never the generic `E1002`.
const DERIVE_FAMILY: &[&str] = &["derive", "ser", "dbg", "default"];
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::span::Span;
use lattice_ast::surface::*;
use lattice_ast::tok::{Punct, Token, TokenKind};

pub struct ParseOutput {
    pub program: Program,
    pub diagnostics: Vec<Diagnostic>,
}

pub fn parse_program(file: usize, src: &str) -> ParseOutput {
    parse_with(file, src, None)
}

/// Parse the *declarations* of a program: every function body is skipped at the
/// token level, so a caller that only needs the module's `struct`/`enum` items
/// does not pay for the statements inside them.
///
/// This exists because one caller is on the hot path of every `lat` invocation.
/// The checker registers the standard library's nominal types on every run
/// (`lattice-expand::types::register_standard_types`), and the six files that
/// declare them are mostly code: parsing them whole cost 16 ms of the 28 ms a
/// `lat check` takes, and the suite spawns `lat` thousands of times (measured
/// 2026-12-31). Skipping bodies is exact for that caller — a `struct` or `enum`
/// is an item of a module, never of a block — and the returned `FnDecl`s carry
/// the same signatures, with empty bodies. Nothing else may use this: a caller
/// that wants bodies wants `parse_program`.
pub fn parse_program_declarations(file: usize, src: &str) -> ParseOutput {
    parse_declarations(file, src)
}

fn parse_declarations(_file: usize, src: &str) -> ParseOutput {
    let (toks, mut diagnostics) = lex(src);
    let mut p = Parser {
        toks,
        pos: 0,
        diags: Vec::new(),
        in_contract: false,
        no_struct_lit: false,
        depth: 0,
        fold_depth: 0,
        declarations_only: true,
    };
    let program = p.parse_program();
    diagnostics.extend(p.diags);
    ParseOutput {
        program,
        diagnostics,
    }
}

/// Parse compiler-generated source (SPEC §12.2 derived impls). Every token
/// span is collapsed to `at`, so generated nodes point at the attribute that
/// requested them instead of at unrelated offsets of the generated text.
pub fn parse_program_at(src: &str, at: Span) -> ParseOutput {
    parse_with(0, src, Some(at))
}

fn parse_with(file: usize, src: &str, collapse: Option<Span>) -> ParseOutput {
    let (mut toks, mut diagnostics) = lex(src);
    if let Some(at) = collapse {
        for t in toks.iter_mut() {
            t.span = at;
        }
    }
    let mut p = Parser {
        toks,
        pos: 0,
        diags: Vec::new(),
        in_contract: false,
        no_struct_lit: false,
        depth: 0,
        fold_depth: 0,
        declarations_only: false,
    };
    let program = p.parse_program();
    diagnostics.extend(p.diags);
    for d in diagnostics.iter_mut() {
        d.file = file;
    }
    ParseOutput {
        program,
        diagnostics,
    }
}

struct Parser {
    toks: Vec<Token>,
    pos: usize,
    diags: Vec<Diagnostic>,
    in_contract: bool,
    no_struct_lit: bool,
    depth: usize,
    /// Nonzero inside a `fold` body: `next`/`done` are contextual terminators
    /// there (§2.2, §3.4) and ordinary identifiers everywhere else.
    fold_depth: usize,
    /// Skip every block instead of parsing it (`parse_program_declarations`):
    /// the caller asked for the module's declarations, not for its code.
    declarations_only: bool,
}

/// Validate that a captured token-tree sequence is exactly one expression.
/// Builtin format arguments are ordinary expressions, so using the real
/// expression grammar here avoids treating valid constructs such as `x as
/// u64` or `try x` as missing commas. The returned span identifies the first
/// diagnostic or the first unconsumed token.
pub(crate) fn validate_expr_tokens(
    tokens: &[TokenTree],
    in_contract: bool,
    no_struct_lit: bool,
) -> Option<Span> {
    parse_captured(tokens, in_contract, no_struct_lit)
        .err()
        .map(|e| e.0)
}

/// Parse one captured token-tree sequence as an expression.
///
/// Builtin format arguments are captured as token trees at the invocation site
/// (§3.4) and typed holes are lowered later, in `lattice-expand`. Re-parsing the
/// captured trees with the real expression grammar is what keeps `x as u64`,
/// `try x` and a struct literal in an argument all meaning what they mean
/// anywhere else. `Err` carries the first diagnostic or the first unconsumed
/// token, exactly like `validate_expr_tokens`.
pub fn parse_expr_tokens(
    tokens: &[TokenTree],
    in_contract: bool,
    no_struct_lit: bool,
) -> Result<lattice_ast::surface::Expr, Span> {
    parse_captured(tokens, in_contract, no_struct_lit).map_err(|e| e.0)
}

fn parse_captured(
    tokens: &[TokenTree],
    in_contract: bool,
    no_struct_lit: bool,
) -> Result<lattice_ast::surface::Expr, (Span, Vec<Diagnostic>)> {
    fn flatten(tt: &TokenTree, out: &mut Vec<Token>) {
        match tt {
            TokenTree::Leaf(token) => out.push(token.clone()),
            TokenTree::Delimited { delim, inner, span } => {
                out.push(Token::new(TokenKind::P(*delim), *span));
                for child in inner {
                    flatten(child, out);
                }
                out.push(Token::new(
                    TokenKind::P(lattice_ast::core::delimiter_close(*delim)),
                    *span,
                ));
            }
        }
    }

    let mut toks = Vec::new();
    for tt in tokens {
        flatten(tt, &mut toks);
    }
    let eof_span = tokens.last().map_or_else(Span::dummy, TokenTree::span);
    toks.push(Token::eof(eof_span));
    let mut parser = Parser {
        toks,
        pos: 0,
        diags: Vec::new(),
        in_contract,
        no_struct_lit,
        depth: 0,
        fold_depth: 0,
        declarations_only: false,
    };
    let expr = if in_contract {
        parser.parse_expr_contract()
    } else {
        parser.parse_expr()
    };
    if parser.diags.is_empty() && parser.at_eof() {
        Ok(expr)
    } else {
        let span = parser
            .diags
            .first()
            .map_or_else(|| parser.cur().span, |d| d.span);
        Err((span, parser.diags))
    }
}

const MAX_DEPTH: usize = 512;

impl Parser {
    // ---------------------------------------------------------------- tokens
    fn cur(&self) -> &Token {
        &self.toks[self.pos.min(self.toks.len() - 1)]
    }
    fn nth(&self, n: usize) -> &Token {
        &self.toks[(self.pos + n).min(self.toks.len() - 1)]
    }
    fn at(&self, p: Punct) -> bool {
        self.cur().is_punct(p)
    }
    fn at_kw(&self, k: &str) -> bool {
        self.cur().is_kw(k)
    }
    fn at_soft(&self, s: &str) -> bool {
        self.cur().is_soft(s)
    }
    /// Identifier-or-keyword spelling (statement words such as `return` are
    /// hard keywords; `let`, `assert`, `next`, `done`, `send_tag` are soft
    /// and recognised contextually).
    fn word(&self) -> Option<&str> {
        match &self.cur().kind {
            TokenKind::Ident(s) => Some(s.as_str()),
            TokenKind::Kw(s) => Some(*s),
            _ => None,
        }
    }
    fn at_eof(&self) -> bool {
        matches!(self.cur().kind, TokenKind::Eof)
    }
    fn bump(&mut self) -> Token {
        let t = self.cur().clone();
        if t.unicode_alias && !self.in_contract {
            self.diags.push(
                Diagnostic::new(
                    ErrorCode::Lex,
                    t.span,
                    "Unicode operator aliases are legal only inside contract expressions (§2.1)",
                )
                .with_subcode("UNICODE_ALIAS"),
            );
        }
        if !matches!(t.kind, TokenKind::Eof) {
            self.pos += 1;
        }
        t
    }
    fn eat(&mut self, p: Punct) -> bool {
        if self.at(p) {
            self.bump();
            true
        } else {
            false
        }
    }
    fn eat_kw(&mut self, k: &str) -> bool {
        if self.at_kw(k) {
            self.bump();
            true
        } else {
            false
        }
    }
    fn eat_soft(&mut self, s: &str) -> bool {
        if self.at_soft(s) {
            self.bump();
            true
        } else {
            false
        }
    }
    fn eval_silent<T>(&mut self, f: impl FnOnce(&mut Parser) -> T) -> Option<T> {
        let dlen = self.diags.len();
        let save = self.pos;
        let out = f(self);
        if self.diags.len() == dlen {
            Some(out)
        } else {
            self.diags.truncate(dlen);
            self.pos = save;
            None
        }
    }
    fn error(&mut self, span: Span, msg: impl Into<String>) {
        self.diags
            .push(Diagnostic::new(ErrorCode::Parse, span, msg));
    }

    /// `async`/`await` were removed from the surface (no-legacy, D-104):
    /// suspension is an effect in the strands model, called directly and
    /// spawned in a `task::scope` nursery (`docs/design/ASYNC.md`). Like a
    /// retired flag (D-84), the removal explains itself and names the
    /// replacement instead of failing with a bare parse error.
    fn removed_async(&mut self, span: Span) {
        self.diags.push(
            Diagnostic::new(
                ErrorCode::Parse,
                span,
                "`async`/`await` were removed (no-legacy, D-104): suspension is \
                 an effect in the strands model -- call the suspending function \
                 directly and spawn it in a `task::scope` nursery \
                 (docs/design/ASYNC.md)",
            )
            .with_subcode("ASYNC_REMOVED"),
        );
    }
    fn expect(&mut self, p: Punct) -> bool {
        if self.eat(p) {
            true
        } else {
            let sp = self.cur().span;
            let found = self.cur().kind.describe();
            self.error(sp, format!("expected `{}`, found {}", p.as_str(), found));
            false
        }
    }
    fn expect_kw(&mut self, k: &str) -> bool {
        if self.eat_kw(k) {
            true
        } else {
            let sp = self.cur().span;
            let found = self.cur().kind.describe();
            self.error(sp, format!("expected `{k}`, found {found}"));
            false
        }
    }
    fn ident(&mut self) -> Option<Ident> {
        match &self.cur().kind {
            TokenKind::Ident(s) => {
                let id = Ident::new(s.clone(), self.cur().span);
                self.bump();
                Some(id)
            }
            _ => {
                let sp = self.cur().span;
                let found = self.cur().kind.describe();
                self.error(sp, format!("expected identifier, found {found}"));
                None
            }
        }
    }
    /// `IDENT "!" BalancedDelimiter` lookahead (decision point (c)).
    fn at_surface_invocation(&self) -> bool {
        matches!(&self.cur().kind, TokenKind::Ident(_))
            && self.nth(1).is_punct(Punct::Bang)
            && matches!(
                self.nth(2).kind,
                TokenKind::P(Punct::LParen)
                    | TokenKind::P(Punct::LBracket)
                    | TokenKind::P(Punct::LBrace)
            )
    }

    fn skip_to_sync(&mut self) {
        let mut depth = 0i32;
        while !self.at_eof() {
            match &self.cur().kind {
                TokenKind::P(Punct::LBrace)
                | TokenKind::P(Punct::LParen)
                | TokenKind::P(Punct::LBracket) => depth += 1,
                TokenKind::P(Punct::RBrace)
                | TokenKind::P(Punct::RParen)
                | TokenKind::P(Punct::RBracket) => {
                    if depth == 0 {
                        // Do not consume the closer (the enclosing construct
                        // handles it), but guarantee forward progress.
                        self.bump();
                        return;
                    }
                    depth -= 1;
                }
                TokenKind::P(Punct::Semi) if depth == 0 => {
                    self.bump();
                    return;
                }
                _ => {}
            }
            self.bump();
        }
    }

    // ---------------------------------------------------------------- program
    fn parse_program(&mut self) -> Program {
        let mut items = Vec::new();
        while !self.at_eof() {
            let before = self.pos;
            if let Some(item) = self.parse_item() {
                items.push(item);
            }
            if self.pos == before {
                self.bump();
            }
        }
        Program { items }
    }

    fn parse_attrs(&mut self) -> Vec<Attr> {
        let mut attrs = Vec::new();
        while self.at(Punct::Hash) && self.nth(1).is_punct(Punct::LBracket) {
            self.bump();
            self.bump();
            // `cfg` is not a hard keyword (§2.2), so it is recognised by its
            // spelling — otherwise the full `CfgExpr` grammar of §3.1
            // (`!`, `&&`, `||`, parentheses) is never reached and only the
            // comma sugar of the general attribute form survives.
            if self.at_soft("cfg") && self.nth(1).is_punct(Punct::LParen) {
                self.bump();
                self.expect(Punct::LParen);
                let mut cfg = self.parse_cfg_expr();
                // `#[cfg(a, b)]` is the general attribute form's sugar for a
                // conjunction; keep accepting it.
                while self.eat(Punct::Comma) {
                    let rhs = self.parse_cfg_expr();
                    cfg = CfgExpr::And(Box::new(cfg), Box::new(rhs));
                }
                self.expect(Punct::RParen);
                self.expect(Punct::RBracket);
                attrs.push(Attr::Cfg(cfg));
                continue;
            }
            // `#[name(args)]` or the shorthand `#[a, b, ...]` used by the SPEC
            // examples (§7.2), which denotes one attribute per name.
            loop {
                let start = self.cur().span;
                let name = match self.ident() {
                    Some(n) => n,
                    None => {
                        self.skip_to_sync();
                        break;
                    }
                };
                if name.name == "example" {
                    // D-131 Ф3: the example attribute is gone from the language.
                    // Refused with the destination, not as an unknown word, so the
                    // author knows where the program goes.
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Parse,
                            name.span,
                            "`#[example(...)]` is not a language attribute (D-131): write the \
                             program as `examples/<item path>.lat` with a `//! example:` header"
                                .to_string(),
                        )
                        .with_subcode("UNKNOWN_ATTRIBUTE"),
                    );
                } else if !ATTRIBUTES.contains(&name.name.as_str())
                    && !DERIVE_FAMILY.contains(&name.name.as_str())
                {
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Parse,
                            name.span,
                            format!("unknown attribute `{}` (SPEC §2.1)", name.name),
                        )
                        .with_subcode("UNKNOWN_ATTRIBUTE"),
                    );
                }
                let mut args = Vec::new();
                if self.eat(Punct::LParen) {
                    if !self.at(Punct::RParen) {
                        loop {
                            args.push(self.parse_attr_arg());
                            if !self.eat(Punct::Comma) {
                                break;
                            }
                            if self.at(Punct::RParen) {
                                break;
                            }
                        }
                    }
                    self.expect(Punct::RParen);
                }
                let span = start.join(self.cur().span);
                self.validate_attr(&name, &args);
                attrs.push(Attr::Plain { name, args, span });
                if self.eat(Punct::Comma) {
                    if self.at(Punct::RBracket) {
                        break;
                    }
                    continue;
                }
                break;
            }
            self.expect(Punct::RBracket);
        }
        attrs
    }

    /// Trait and impl item declarations do not retain attributes in their AST.
    /// Consume them only to give the closed derive family its required
    /// `E2008/DERIVE_PLACEMENT`; other unsupported attributes remain fatal
    /// parse diagnostics instead of being silently discarded.
    fn parse_rejected_nested_item_attrs(&mut self) {
        if !self.at(Punct::Hash) || !self.nth(1).is_punct(Punct::LBracket) {
            return;
        }
        for attr in self.parse_attrs() {
            if let Attr::Plain { name, span, .. } = &attr {
                if DERIVE_FAMILY.contains(&name.name.as_str()) {
                    self.diags.push(
                        Diagnostic::new(
                            ErrorCode::Derive,
                            *span,
                            format!("`#[{}]` is not legal on this item (SPEC §12.2)", name.name),
                        )
                        .with_subcode("DERIVE_PLACEMENT"),
                    );
                    continue;
                }
            }
            self.error(
                attr.span(),
                format!("attribute `{}` is not legal on this item", attr.name()),
            );
        }
    }

    fn parse_attr_arg(&mut self) -> AttrArg {
        match self.cur().kind.clone() {
            TokenKind::Str(s) => {
                self.bump();
                AttrArg::Lit(AttrValue::Str(s))
            }
            TokenKind::Int { value, .. } => {
                self.bump();
                AttrArg::Lit(AttrValue::Int(value))
            }
            TokenKind::Float { value, .. } => {
                self.bump();
                AttrArg::Lit(AttrValue::Float(value))
            }
            TokenKind::Ident(_) => {
                let id = match self.ident() {
                    Some(i) => i,
                    None => return AttrArg::Flag(Ident::new("_", self.cur().span)),
                };
                if self.eat(Punct::Eq) {
                    let v = match self.cur().kind.clone() {
                        TokenKind::Str(s) => {
                            self.bump();
                            AttrValue::Str(s)
                        }
                        TokenKind::Int { value, .. } => {
                            self.bump();
                            AttrValue::Int(value)
                        }
                        TokenKind::Float { value, .. } => {
                            self.bump();
                            AttrValue::Float(value)
                        }
                        TokenKind::Ident(s) => {
                            self.bump();
                            AttrValue::Ident(s)
                        }
                        _ => {
                            self.error(self.cur().span, "expected attribute argument value");
                            AttrValue::Str(String::new())
                        }
                    };
                    AttrArg::NameValue(id, v)
                } else {
                    AttrArg::Flag(id)
                }
            }
            _ => {
                self.error(self.cur().span, "expected attribute argument");
                self.bump();
                AttrArg::Lit(AttrValue::Str(String::new()))
            }
        }
    }

    fn validate_attr(&mut self, name: &Ident, args: &[AttrArg]) {
        if name.name == "test" {
            for arg in args {
                let value = match arg {
                    AttrArg::Lit(AttrValue::Int(value)) => Some(*value),
                    AttrArg::NameValue(id, AttrValue::Int(value)) if id.name == "suite" => {
                        Some(*value)
                    }
                    _ => None,
                };
                match value {
                    Some(value) if (1..=33).contains(&value) => {}
                    Some(_) => self.error(
                        name.span,
                        "`#[test(suite = N)]` expects an integer from 1 to 33",
                    ),
                    None => self.error(
                        name.span,
                        "`#[test]` arguments must be `suite = N` with N from 1 to 33",
                    ),
                }
            }
        }
        let needs_str = matches!(
            name.name.as_str(),
            "repr" | "export" | "header_sentinel" | "null_ptr"
        );
        if needs_str {
            let ok = args.iter().any(|a| {
                matches!(
                    a,
                    AttrArg::Lit(AttrValue::Str(_)) | AttrArg::NameValue(_, AttrValue::Str(_))
                )
            });
            if !ok {
                self.error(
                    name.span,
                    format!(
                        "attribute `{}` requires a string-literal argument",
                        name.name
                    ),
                );
            }
        }
        if name.name == "diff" {
            for arg in args {
                let valid = match arg {
                    AttrArg::NameValue(id, AttrValue::Str(value)) => {
                        matches!(id.name.as_str(), "associative" | "commutative")
                            && !value.is_empty()
                            || id.name == "identity" && value.contains(':')
                    }
                    AttrArg::Lit(AttrValue::Str(value)) => match value.split_once(':') {
                        Some((kind, payload)) => {
                            !payload.is_empty()
                                && (matches!(kind, "associative" | "commutative")
                                    || kind == "identity" && payload.contains(':'))
                        }
                        None => false,
                    },
                    _ => false,
                };
                if !valid {
                    self.error(
                        name.span,
                        "`#[diff]` expects `associative = \"op\"`, `commutative = \"op\"`, or `identity = \"op:identity\"`",
                    );
                }
            }
        }
        if name.name == "bind" {
            for a in args {
                if let AttrArg::NameValue(id, _) = a {
                    if !matches!(id.name.as_str(), "lib" | "header" | "cap" | "sym" | "abi") {
                        self.error(id.span, format!("unknown `bind` argument `{}`", id.name));
                    }
                }
            }
        }
        if name.name == "foreign" {
            for a in args {
                if let AttrArg::NameValue(id, _) = a {
                    if !matches!(
                        id.name.as_str(),
                        "c_type" | "null" | "drop" | "thread_safe" | "neg" | "zero_rc"
                    ) {
                        self.error(id.span, format!("unknown `foreign` argument `{}`", id.name));
                    }
                }
            }
        }
    }

    fn parse_cfg_expr(&mut self) -> CfgExpr {
        let mut lhs = self.parse_cfg_and();
        while self.at(Punct::OrOr) {
            self.bump();
            let rhs = self.parse_cfg_and();
            lhs = CfgExpr::Or(Box::new(lhs), Box::new(rhs));
        }
        lhs
    }
    fn parse_cfg_and(&mut self) -> CfgExpr {
        let mut lhs = self.parse_cfg_not();
        while self.at(Punct::AndAnd) {
            self.bump();
            let rhs = self.parse_cfg_not();
            lhs = CfgExpr::And(Box::new(lhs), Box::new(rhs));
        }
        lhs
    }
    fn parse_cfg_not(&mut self) -> CfgExpr {
        if self.eat(Punct::Bang) {
            return CfgExpr::Not(Box::new(self.parse_cfg_not()));
        }
        if self.eat(Punct::LParen) {
            let e = self.parse_cfg_expr();
            self.expect(Punct::RParen);
            return e;
        }
        let fact = match self.ident() {
            Some(i) => i,
            None => Ident::new("unknown", self.cur().span),
        };
        let mut value = None;
        if self.eat(Punct::Eq) {
            if let TokenKind::Str(s) = &self.cur().kind {
                value = Some(s.clone());
                self.bump();
            } else {
                self.error(
                    self.cur().span,
                    "expected string literal after `=` in #[cfg]",
                );
            }
        }
        CfgExpr::Atom { fact, value }
    }

    fn parse_vis(&mut self) -> Vis {
        if self.at_kw("pub") {
            self.bump();
            if self.at(Punct::LParen) {
                self.bump();
                let v = if self.at_kw("crate") {
                    self.bump();
                    Vis::PubCrate
                } else if self.at_kw("mod") {
                    self.bump();
                    Vis::PubMod
                } else {
                    self.error(self.cur().span, "expected `crate` or `mod` in visibility");
                    Vis::Pub
                };
                self.expect(Punct::RParen);
                return v;
            }
            return Vis::Pub;
        }
        Vis::Private
    }

    fn parse_item(&mut self) -> Option<Item> {
        let start = self.cur().span;
        let attrs = self.parse_attrs();
        let vis = self.parse_vis();
        let kind = match &self.cur().kind.clone() {
            TokenKind::Kw("use") => ItemKind::Use(self.parse_use()?),
            TokenKind::Kw("mod") => ItemKind::Mod(self.parse_mod()?),
            TokenKind::Kw("type") => ItemKind::TypeAlias(self.parse_type_alias()?),
            TokenKind::Kw("const") => ItemKind::Const(self.parse_const()?),
            TokenKind::Kw("struct") => ItemKind::Struct(self.parse_struct()?),
            TokenKind::Kw("enum") => ItemKind::Enum(self.parse_enum()?),
            TokenKind::Kw("trait") => ItemKind::Trait(self.parse_trait()?),
            TokenKind::Kw("impl") => ItemKind::Impl(self.parse_impl()?),
            TokenKind::Kw("fn") => ItemKind::Fn(self.parse_fn(false)?),
            TokenKind::Kw("async") => ItemKind::Fn(self.parse_fn(false)?),
            TokenKind::Kw("unsafe") => ItemKind::Fn(self.parse_fn(true)?),
            TokenKind::Kw("stream") => ItemKind::Fn(self.parse_stream()?),
            TokenKind::Kw("chor") => ItemKind::Fn(self.parse_chor()?),
            TokenKind::Kw("lemma") => ItemKind::Lemma(self.parse_lemma()?),
            TokenKind::Kw("extern") => ItemKind::Extern(self.parse_extern()?),
            TokenKind::Kw("surface") => {
                let d = self.parse_surface()?;
                self.shadow_check(&d.name);
                ItemKind::Surface(d)
            }
            TokenKind::Ident(s) if s == "opaque" => ItemKind::Opaque(self.parse_opaque()?),
            TokenKind::Ident(_) if self.at_surface_invocation() => {
                let name = self.ident()?;
                self.expect(Punct::Bang);
                let (delim, tokens) = self.parse_token_tree_delimited()?;
                // An item-level invocation may be terminated by `;`.
                self.eat(Punct::Semi);
                let span = start.join(self.cur().span);
                ItemKind::SurfaceInvoke {
                    name,
                    delim,
                    tokens,
                    span,
                }
            }
            other => {
                let sp = self.cur().span;
                self.error(sp, format!("expected an item, found {}", other.describe()));
                self.skip_to_sync();
                return None;
            }
        };
        let span = start.join(self.cur().span);
        Some(Item {
            attrs,
            vis,
            kind,
            span,
        })
    }

    // ---------------------------------------------------------------- paths
    fn parse_path(&mut self) -> Option<Path> {
        let start = self.cur().span;
        let mut segments = Vec::new();
        segments.push(self.ident()?);
        while self.at(Punct::ColonColon) && matches!(&self.nth(1).kind, TokenKind::Ident(_)) {
            self.bump();
            segments.push(self.ident()?);
        }
        let span = start.join(segments.last().unwrap().span);
        Some(Path::new(segments, span))
    }

    // ---------------------------------------------------------------- generics
    fn parse_generics(&mut self) -> Generics {
        let mut params = Vec::new();
        let start = self.cur().span;
        if !self.eat(Punct::LBracket) {
            return Generics {
                params,
                span: start,
            };
        }
        while !self.at(Punct::RBracket) && !self.at_eof() {
            let before = self.pos;
            match self.cur().kind.clone() {
                TokenKind::Lifetime(l) => {
                    let sp = self.cur().span;
                    self.bump();
                    params.push(GenericParam::Lifetime(l, sp));
                }
                TokenKind::Kw("const") => {
                    self.bump();
                    let name = match self.ident() {
                        Some(n) => n,
                        None => break,
                    };
                    self.expect(Punct::Colon);
                    let ty = self.parse_type();
                    params.push(GenericParam::Const(name, ty));
                }
                TokenKind::Ident(_) => {
                    let name = match self.ident() {
                        Some(n) => n,
                        None => break,
                    };
                    let mut bounds = Vec::new();
                    if self.eat(Punct::Colon) {
                        bounds = self.parse_bounds();
                    }
                    params.push(GenericParam::Type(name, bounds));
                }
                _ => {
                    let sp = self.cur().span;
                    self.error(sp, "expected generic parameter");
                    self.bump();
                    break;
                }
            }
            if !self.eat(Punct::Comma) {
                break;
            }
            if self.pos == before {
                self.bump();
                break;
            }
        }
        self.expect(Punct::RBracket);
        Generics {
            params,
            span: start,
        }
    }

    /// One bound of a `+` list: an `Fn(...)` sugar form or a trait path
    /// with its type arguments. `None` at anything else.
    fn parse_one_bound(&mut self) -> Option<Bound> {
        if self.at_kw("Fn") || self.at_soft("Fn") {
            let sp = self.cur().span;
            self.bump();
            let mut args = Vec::new();
            let mut ret = None;
            if self.eat(Punct::LParen) {
                if !self.at(Punct::RParen) {
                    loop {
                        args.push(self.parse_type());
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                }
                self.expect(Punct::RParen);
            }
            if self.eat(Punct::Arrow) {
                ret = Some(Box::new(self.parse_type()));
            }
            return Some(Bound {
                path: Path::new(vec![Ident::new("Fn", sp)], sp),
                args: vec![],
                fn_sugar: Some((args, ret)),
            });
        }
        let path = self.parse_path()?;
        let args = if self.at(Punct::LBracket) {
            self.parse_type_args()
        } else {
            vec![]
        };
        Some(Bound {
            path,
            args,
            fn_sugar: None,
        })
    }

    fn parse_bounds(&mut self) -> Vec<Bound> {
        let mut bounds = Vec::new();
        while let Some(bound) = self.parse_one_bound() {
            bounds.push(bound);
            if !self.eat(Punct::Plus) {
                break;
            }
        }
        bounds
    }

    fn parse_type_args(&mut self) -> Vec<TypeArg> {
        let mut args = Vec::new();
        if !self.eat(Punct::LBracket) {
            return args;
        }
        while !self.at(Punct::RBracket) && !self.at_eof() {
            let before = self.pos;
            args.push(self.parse_type_arg());
            if self.pos == before {
                self.bump();
                break;
            }
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RBracket);
        args
    }

    /// Decision point (b): kind-disambiguated generic argument.
    fn parse_type_arg(&mut self) -> TypeArg {
        if let TokenKind::Lifetime(l) = &self.cur().kind {
            let l = l.clone();
            self.bump();
            return TypeArg::Lifetime(l);
        }
        let save = self.pos;
        let attempt = self.eval_silent(|p| {
            let t = p.parse_type();
            if matches!(
                p.cur().kind,
                TokenKind::P(Punct::Comma) | TokenKind::P(Punct::RBracket)
            ) {
                Some(t)
            } else {
                None
            }
        });
        if let Some(Some(t)) = attempt {
            return TypeArg::Type(t);
        }
        self.pos = save;
        let e = self.parse_expr();
        if self.eat(Punct::DotDot) {
            let hi = if self.at(Punct::RBracket) || self.at(Punct::Comma) {
                None
            } else {
                Some(Box::new(self.parse_expr()))
            };
            return TypeArg::Range(e, hi.map(|b| *b));
        }
        TypeArg::Const(e)
    }

    // ---------------------------------------------------------------- types
    fn parse_type(&mut self) -> Type {
        let start = self.cur().span;
        if self.at(Punct::Amp) {
            self.bump();
            let mut mutable = false;
            if let TokenKind::Ident(s) = &self.cur().kind {
                if s == "mut" {
                    mutable = true;
                    self.bump();
                }
            }
            let mut lifetime = None;
            if let TokenKind::Lifetime(l) = &self.cur().kind {
                lifetime = Some(l.clone());
                self.bump();
            }
            let inner = self.parse_type_atom();
            let span = start.join(inner.span);
            let inner = match inner.kind {
                TypeKind::Borrow {
                    lifetime: Some(ref l),
                    mutable: false,
                    ref inner,
                } if l == "static"
                    && matches!(inner.kind, TypeKind::Path { ref path, .. } if path.text() == "str") =>
                {
                    *inner.clone()
                }
                _ => inner,
            };
            return Type::new(
                TypeKind::Borrow {
                    lifetime,
                    mutable,
                    inner: Box::new(inner),
                },
                span,
            );
        }
        if self.at_soft("own") {
            self.bump();
            let inner = self.parse_type_atom();
            let span = start.join(inner.span);
            return Type::new(TypeKind::Own(Box::new(inner)), span);
        }
        self.parse_type_atom()
    }

    fn parse_type_atom(&mut self) -> Type {
        let start = self.cur().span;
        match self.cur().kind.clone() {
            TokenKind::P(Punct::LBracket) => {
                self.bump();
                let inner = self.parse_type();
                self.expect(Punct::RBracket);
                let span = start.join(self.cur().span);
                Type::new(TypeKind::Slice(Box::new(inner)), span)
            }
            TokenKind::P(Punct::LParen) => {
                self.bump();
                let mut elems = Vec::new();
                let mut trailing_comma = false;
                while !self.at(Punct::RParen) && !self.at_eof() {
                    elems.push(self.parse_type());
                    if self.eat(Punct::Comma) {
                        trailing_comma = true;
                    } else {
                        break;
                    }
                }
                self.expect(Punct::RParen);
                let span = start.join(self.cur().span);
                if elems.is_empty() {
                    Type::new(TypeKind::Unit, span)
                } else if elems.len() == 1 && !trailing_comma {
                    elems.pop().unwrap()
                } else {
                    Type::new(TypeKind::Tuple(elems), span)
                }
            }
            TokenKind::P(Punct::Bang) => {
                self.bump();
                Type::new(TypeKind::Never, start)
            }
            // `some T` / `any T` (`docs/design/TYPES.md` §A): the
            // `impl`/`exists` type forms this position used to parse
            // had no semantics in any build (D-118) and are gone —
            // no-legacy keeps one spelling per idea.
            TokenKind::Ident(ref s) if s == "some" || s == "any" => {
                let any = s == "any";
                let word = if any { "any" } else { "some" };
                self.bump();
                match self.parse_one_bound() {
                    Some(bound) => Type::new(
                        if any {
                            TypeKind::Any(bound)
                        } else {
                            TypeKind::Some(bound)
                        },
                        start,
                    ),
                    None => {
                        self.error(start, format!("expected a trait bound after `{word}`"));
                        Type::new(TypeKind::Unit, start)
                    }
                }
            }
            TokenKind::Ident(_) => {
                let path = match self.parse_path() {
                    Some(p) => p,
                    None => return Type::new(TypeKind::Unit, start),
                };
                let args = if self.at(Punct::LBracket) {
                    self.parse_type_args()
                } else {
                    vec![]
                };
                let span = start.join(self.cur().span);
                // `str` written as a path type is a borrowed string
                if path.text() == "str" && args.is_empty() {
                    return Type::new(
                        TypeKind::Borrow {
                            lifetime: Some("static".into()),
                            mutable: false,
                            inner: Box::new(Type::new(TypeKind::Path { path, args }, span)),
                        },
                        span,
                    );
                }
                Type::new(TypeKind::Path { path, args }, span)
            }
            other => {
                let sp = self.cur().span;
                self.error(sp, format!("expected a type, found {}", other.describe()));
                Type::new(TypeKind::Unit, sp)
            }
        }
    }

    // ---------------------------------------------------------------- patterns
    fn parse_pattern(&mut self) -> Pattern {
        let start = self.cur().span;
        match self.cur().kind.clone() {
            TokenKind::P(Punct::Underscore) => {
                self.bump();
                Pattern::Wild(start)
            }
            TokenKind::P(Punct::LParen) => {
                self.bump();
                let mut pats = Vec::new();
                while !self.at(Punct::RParen) && !self.at_eof() {
                    pats.push(self.parse_pattern());
                    if !self.eat(Punct::Comma) {
                        break;
                    }
                }
                self.expect(Punct::RParen);
                Pattern::Tuple(pats, start.join(self.cur().span))
            }
            TokenKind::Int { value, .. } => {
                self.bump();
                let lit = Pattern::Lit(
                    Lit::Int {
                        value,
                        suffix: None,
                    },
                    start,
                );
                self.finish_pattern_range(lit)
            }
            TokenKind::Float { value, .. } => {
                self.bump();
                Pattern::Lit(
                    Lit::Float {
                        value,
                        suffix: None,
                    },
                    start,
                )
            }
            TokenKind::Bool(b) => {
                self.bump();
                Pattern::Lit(Lit::Bool(b), start)
            }
            TokenKind::Str(s) => {
                self.bump();
                Pattern::Lit(Lit::Str(s), start)
            }
            TokenKind::Char(c) => {
                self.bump();
                Pattern::Lit(Lit::Char(c), start)
            }
            TokenKind::P(Punct::Minus) => {
                self.bump();
                if let TokenKind::Int { value, .. } = self.cur().kind.clone() {
                    self.bump();
                    let lit = Pattern::Lit(
                        Lit::Int {
                            value: -value,
                            suffix: None,
                        },
                        start,
                    );
                    self.finish_pattern_range(lit)
                } else {
                    self.error(start, "expected integer literal after `-` in pattern");
                    Pattern::Wild(start)
                }
            }
            TokenKind::Ident(ref s)
                if s == "ref" && matches!(self.nth(1).kind, TokenKind::Ident(_)) =>
            {
                self.bump();
                let id = self.ident().unwrap_or_else(|| Ident::new("_", start));
                Pattern::Ref(id)
            }
            TokenKind::Ident(ref s)
                if s == "own" && matches!(self.nth(1).kind, TokenKind::Ident(_)) =>
            {
                self.bump();
                let id = self.ident().unwrap_or_else(|| Ident::new("_", start));
                Pattern::Own(id)
            }
            TokenKind::Ident(_) => {
                let path = match self.parse_path() {
                    Some(p) => p,
                    None => return Pattern::Wild(start),
                };
                if self.at(Punct::DotDot) {
                    self.bump();
                    let hi = match self.parse_path() {
                        Some(p) => p,
                        None => path.clone(),
                    };
                    return Pattern::PathRange {
                        lo: path,
                        hi,
                        span: start.join(self.cur().span),
                    };
                }
                if self.at(Punct::LParen) {
                    self.bump();
                    let mut args = Vec::new();
                    while !self.at(Punct::RParen) && !self.at_eof() {
                        args.push(self.parse_pattern());
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                    self.expect(Punct::RParen);
                    return Pattern::Path {
                        path,
                        args: Some(args),
                        span: start.join(self.cur().span),
                    };
                }
                if self.at(Punct::LBrace) {
                    self.bump();
                    let mut fields = Vec::new();
                    let mut rest = false;
                    while !self.at(Punct::RBrace) && !self.at_eof() {
                        if self.eat(Punct::DotDot) {
                            rest = true;
                            self.eat(Punct::Comma);
                            break;
                        }
                        let name = match self.ident() {
                            Some(n) => n,
                            None => break,
                        };
                        let sub = if self.eat(Punct::Colon) {
                            Some(self.parse_pattern())
                        } else {
                            None
                        };
                        fields.push((name, sub));
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                    self.expect(Punct::RBrace);
                    return Pattern::Struct {
                        path,
                        fields,
                        rest,
                        span: start.join(self.cur().span),
                    };
                }
                if path.segments.len() == 1 {
                    Pattern::Bind(path.segments[0].clone())
                } else {
                    Pattern::Path {
                        path,
                        args: None,
                        span: start.join(self.cur().span),
                    }
                }
            }
            other => {
                let sp = self.cur().span;
                self.error(
                    sp,
                    format!("expected a pattern, found {}", other.describe()),
                );
                self.bump();
                Pattern::Wild(sp)
            }
        }
    }

    fn finish_pattern_range(&mut self, lo: Pattern) -> Pattern {
        if self.at(Punct::DotDot) {
            let span = self.cur().span;
            self.bump();
            let hi = self.parse_pattern();
            Pattern::Range {
                lo: Box::new(lo),
                hi: Box::new(hi),
                span,
            }
        } else {
            lo
        }
    }

    // ---------------------------------------------------------------- statements
    fn at_stmt_start(&self) -> bool {
        match self.word() {
            Some(w) => match w {
                "let" | "assert" | "return" | "break" | "continue" | "yield" | "stop"
                | "send_tag" => true,
                // §2.2: `next`/`done` are soft words — fold terminators only
                // inside a `fold` body, ordinary identifiers elsewhere
                // (`it.next()`, `let done = …`).
                "next" | "done" => self.fold_depth > 0 || self.place_assign_ahead(),
                _ => self.place_assign_ahead(),
            },
            None => false,
        }
    }

    /// Does a `Place AssignOp` start here (§3.1)?
    ///
    /// The statement grammar has no marker for a place, and a block item is
    /// classified *before* it is parsed, so the shape is recognised on the token
    /// stream: a root identifier, any number of `.field`/`[expr]` projections,
    /// then `=` or a compound operator (`+` followed by `=`, since `+=` is not a
    /// token). `s.field(x)` and `v[0]` fail this test and stay expressions.
    fn place_assign_ahead(&self) -> bool {
        if !matches!(self.cur().kind, TokenKind::Ident(_)) {
            return false;
        }
        let kind_at = |i: usize| self.toks.get(i).map(|t| &t.kind);
        let mut i = self.pos + 1;
        loop {
            match kind_at(i) {
                Some(TokenKind::P(Punct::Dot)) => {
                    if !matches!(kind_at(i + 1), Some(TokenKind::Ident(_))) {
                        return false;
                    }
                    i += 2;
                }
                Some(TokenKind::P(Punct::LBracket)) => {
                    // The index is an arbitrary expression; only its extent
                    // matters here, so brackets are matched up to their close.
                    let mut depth = 1usize;
                    i += 1;
                    while let Some(kind) = kind_at(i) {
                        match kind {
                            TokenKind::P(Punct::LBracket) => depth += 1,
                            TokenKind::P(Punct::RBracket) => {
                                depth -= 1;
                                if depth == 0 {
                                    break;
                                }
                            }
                            _ => {}
                        }
                        i += 1;
                    }
                    if depth != 0 {
                        return false;
                    }
                    i += 1;
                }
                _ => break,
            }
        }
        match kind_at(i) {
            Some(TokenKind::P(Punct::Eq)) => true,
            Some(TokenKind::P(
                Punct::Plus | Punct::Minus | Punct::Star | Punct::Slash | Punct::Percent,
            )) => matches!(kind_at(i + 1), Some(TokenKind::P(Punct::Eq))),
            _ => false,
        }
    }

    fn parse_block(&mut self) -> Block {
        let start = self.cur().span;
        if self.declarations_only {
            // Consume `{ … }` as a token run and answer an empty block. Depth is
            // counted on the tokens themselves, so a brace inside a string or a
            // comment cannot confuse it (the lexer has already folded both).
            self.expect(Punct::LBrace);
            let mut depth = 1usize;
            while depth > 0 && !self.at_eof() {
                if self.at(Punct::LBrace) {
                    depth += 1;
                } else if self.at(Punct::RBrace) {
                    depth -= 1;
                }
                self.bump();
            }
            return Block::empty(start);
        }
        self.expect(Punct::LBrace);
        self.depth += 1;
        if self.depth > MAX_DEPTH {
            self.error(start, "block nesting exceeds parser depth limit");
            self.depth -= 1;
            return Block::empty(start);
        }
        let mut stmts = Vec::new();
        let mut tail = None;
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let before = self.pos;
            if self.at_stmt_start() {
                if let Some(s) = self.parse_stmt() {
                    stmts.push(s);
                }
            } else {
                let expr = self.parse_expr();
                if self.eat(Punct::Semi) {
                    stmts.push(Stmt::Expr(expr));
                } else if self.at(Punct::RBrace) {
                    tail = Some(Box::new(expr));
                    break;
                } else if is_blocklike(&expr) {
                    // §3.1 (a): a block-like expression without `;` is a
                    // statement, and its type must be `()` or `!` — checked in
                    // `lattice-expand`, which is the first place types exist.
                    stmts.push(Stmt::Value(expr));
                } else {
                    let sp = self.cur().span;
                    let found = self.cur().kind.describe();
                    self.error(
                        sp,
                        format!("expected `;` or `}}` after expression statement, found {found}"),
                    );
                    stmts.push(Stmt::Expr(expr));
                    self.skip_to_sync();
                }
            }
            if self.pos == before {
                self.bump();
            }
        }
        self.expect(Punct::RBrace);
        self.depth -= 1;
        let span = start.join(self.cur().span);
        Block { stmts, tail, span }
    }

    fn parse_stmt(&mut self) -> Option<Stmt> {
        let start = self.cur().span;
        let word = self.word().map(|s| s.to_string());
        match word.as_deref() {
            Some("let") => {
                self.bump();
                let mut mutable = false;
                let pattern =
                    if self.at_soft("mut") && matches!(self.nth(1).kind, TokenKind::Ident(_)) {
                        self.bump();
                        mutable = true;
                        Pattern::Bind(self.ident()?)
                    } else {
                        self.parse_pattern()
                    };
                let ty = if self.eat(Punct::Colon) {
                    Some(self.parse_type())
                } else {
                    None
                };
                self.expect(Punct::Eq);
                let value = self.parse_expr();
                let by = self.parse_optional_proof();
                self.expect(Punct::Semi);
                Some(Stmt::Let {
                    pattern,
                    ty,
                    value,
                    by,
                    mutable,
                    span: start.join(self.cur().span),
                })
            }
            Some("assert") => {
                self.bump();
                let cond = self.parse_expr_contract();
                let by = self.parse_optional_proof();
                self.expect(Punct::Semi);
                Some(Stmt::Assert {
                    cond,
                    by,
                    span: start.join(self.cur().span),
                })
            }
            Some("return") => {
                self.bump();
                let mut values = Vec::new();
                if !self.at(Punct::Semi) {
                    loop {
                        values.push(self.parse_expr());
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                }
                let by = self.parse_optional_proof();
                self.expect(Punct::Semi);
                Some(Stmt::Return {
                    values,
                    by,
                    span: start.join(self.cur().span),
                })
            }
            Some("break") => {
                self.bump();
                let mut values = Vec::new();
                if !self.at(Punct::Semi) {
                    loop {
                        values.push(self.parse_expr());
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                }
                self.expect(Punct::Semi);
                Some(Stmt::Break {
                    values,
                    span: start.join(self.cur().span),
                })
            }
            Some("continue") => {
                self.bump();
                self.expect(Punct::Semi);
                Some(Stmt::Continue {
                    span: start.join(self.cur().span),
                })
            }
            Some("next") if self.fold_depth > 0 => {
                self.bump();
                let mut assigns = Vec::new();
                loop {
                    let name = self.ident()?;
                    self.expect(Punct::Eq);
                    let value = self.parse_expr();
                    assigns.push(NamedAssign { name, value });
                    if !self.eat(Punct::Comma) {
                        break;
                    }
                }
                self.expect(Punct::Semi);
                Some(Stmt::Next {
                    assigns,
                    span: start.join(self.cur().span),
                })
            }
            Some("done") if self.fold_depth > 0 => {
                self.bump();
                let value = self.parse_expr();
                self.expect(Punct::Semi);
                Some(Stmt::Done {
                    value,
                    span: start.join(self.cur().span),
                })
            }
            Some("yield") => {
                self.bump();
                let value = self.parse_expr();
                self.expect(Punct::Semi);
                Some(Stmt::Yield {
                    value,
                    span: start.join(self.cur().span),
                })
            }
            Some("stop") => {
                self.bump();
                let value = self.parse_expr();
                self.expect(Punct::Semi);
                Some(Stmt::Stop {
                    value,
                    span: start.join(self.cur().span),
                })
            }
            Some("send_tag") => {
                self.bump();
                let tag = match &self.cur().kind {
                    TokenKind::HashIdent(h) => {
                        let id = Ident::new(h.clone(), self.cur().span);
                        self.bump();
                        id
                    }
                    _ => self.ident()?,
                };
                self.expect(Punct::At);
                let src = self.ident()?;
                self.expect(Punct::Arrow);
                let dst = self.ident()?;
                self.expect(Punct::Semi);
                Some(Stmt::SendTag {
                    tag,
                    src,
                    dst,
                    span: start.join(self.cur().span),
                })
            }
            _ => {
                if let Some(stmt) = self.parse_place_assign() {
                    return Some(stmt);
                }
                let e = self.parse_expr();
                self.expect(Punct::Semi);
                Some(Stmt::Expr(e))
            }
        }
    }

    /// `Place AssignOp Expr ";"` (§3.1, §3.4): `p.f = e`, `v[i] += 1`.
    ///
    /// Nothing in the statement grammar separates a place from an expression,
    /// and this parser has one token of lookahead. A candidate place is parsed
    /// speculatively and rewound: `s.field(x);` and `v[0];` are expressions,
    /// while `s.field = x;` and `v[0] += 1;` are statements. Only the token
    /// position and the diagnostics cursor are restored.
    ///
    /// A bare local keeps the SSA rebinding statement (D-64): `x = e` is
    /// `Stmt::Assign`, and `x op= e` is desugared here into `x = x op e`, which
    /// is exactly §3.4's definition and needs no place at all. A place with a
    /// projection keeps its `Place`, because the store has to rebuild the
    /// aggregate it reaches into.
    fn parse_place_assign(&mut self) -> Option<Stmt> {
        let start = self.cur().span;
        let TokenKind::Ident(name) = self.cur().kind.clone() else {
            return None;
        };
        let save_pos = self.pos;
        let save_diags = self.diags.len();
        let root = Ident::new(name, start);
        self.bump();
        let mut steps = Vec::new();
        loop {
            if self.at(Punct::Dot) {
                self.bump();
                let TokenKind::Ident(field) = self.cur().kind.clone() else {
                    self.pos = save_pos;
                    self.diags.truncate(save_diags);
                    return None;
                };
                let span = self.cur().span;
                self.bump();
                steps.push(PlaceStep::Field(Ident::new(field, span)));
            } else if self.at(Punct::LBracket) {
                self.bump();
                let index = self.parse_expr();
                if !self.eat(Punct::RBracket) {
                    self.pos = save_pos;
                    self.diags.truncate(save_diags);
                    return None;
                }
                steps.push(PlaceStep::Index(Box::new(index)));
            } else {
                break;
            }
        }
        // `+=` has no token of its own: it is `+` followed by `=`, and that pair
        // cannot begin an expression continuation of a place.
        let mut op = match self.cur().kind {
            TokenKind::P(Punct::Eq) => Some(AssignOp::Assign),
            _ => None,
        };
        if op.is_none() {
            let candidate = match self.cur().kind {
                TokenKind::P(Punct::Plus) => Some(AssignOp::Add),
                TokenKind::P(Punct::Minus) => Some(AssignOp::Sub),
                TokenKind::P(Punct::Star) => Some(AssignOp::Mul),
                TokenKind::P(Punct::Slash) => Some(AssignOp::Div),
                TokenKind::P(Punct::Percent) => Some(AssignOp::Rem),
                _ => None,
            };
            if let (Some(candidate), TokenKind::P(Punct::Eq)) = (candidate, &self.nth(1).kind) {
                op = Some(candidate);
                self.bump();
            }
        }
        let Some(op) = op else {
            self.pos = save_pos;
            self.diags.truncate(save_diags);
            return None;
        };
        self.bump();
        let value = self.parse_expr();
        self.expect(Punct::Semi);
        let span = start.join(self.cur().span);
        if steps.is_empty() {
            let value = match op.binary() {
                Some(binary) => Expr::new(
                    ExprKind::Binary {
                        op: binary,
                        lhs: Box::new(Expr::new(
                            ExprKind::Path {
                                path: Path::new(vec![root.clone()], root.span),
                                args: Vec::new(),
                            },
                            root.span,
                        )),
                        rhs: Box::new(value),
                    },
                    span,
                ),
                None => value,
            };
            return Some(Stmt::Assign {
                name: root,
                value,
                span,
            });
        }
        Some(Stmt::AssignPlace {
            place: Place { root, steps },
            op,
            value,
            span,
        })
    }

    fn parse_optional_proof(&mut self) -> Option<Proof> {
        if self.at_soft("by") {
            Some(self.parse_proof())
        } else {
            None
        }
    }

    fn parse_proof(&mut self) -> Proof {
        let start = self.cur().span;
        self.bump();
        let mut steps = Vec::new();
        while let Some(name) = self.ident() {
            let mut args = Vec::new();
            if self.eat(Punct::LParen) {
                if !self.at(Punct::RParen) {
                    loop {
                        args.push(self.parse_expr());
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                }
                self.expect(Punct::RParen);
            }
            steps.push(TacticStep { name, args });
            if !self.eat(Punct::Semi) {
                break;
            }
            if !matches!(self.cur().kind, TokenKind::Ident(_)) {
                break;
            }
        }
        Proof {
            steps,
            span: start.join(self.cur().span),
        }
    }

    // ---------------------------------------------------------------- expressions
    fn parse_expr(&mut self) -> Expr {
        self.parse_or()
    }

    fn parse_expr_contract(&mut self) -> Expr {
        let saved = self.in_contract;
        self.in_contract = true;
        let e = self.parse_contract_expr();
        self.in_contract = saved;
        e
    }

    fn parse_contract_expr(&mut self) -> Expr {
        let start = self.cur().span;
        if self.at_soft("forall") || self.at_soft("exists") {
            let forall = self.at_soft("forall");
            self.bump();
            self.expect(Punct::LParen);
            let mut params = Vec::new();
            while !self.at(Punct::RParen) && !self.at_eof() {
                let name = match self.ident() {
                    Some(n) => n,
                    None => break,
                };
                self.expect(Punct::Colon);
                let ty = self.parse_type();
                params.push(Param {
                    attrs: vec![],
                    kind: ParamKind::Named {
                        name,
                        node: None,
                        ty,
                    },
                    span: start,
                });
                if !self.eat(Punct::Comma) {
                    break;
                }
            }
            self.expect(Punct::RParen);
            self.expect(Punct::FatArrow);
            let body = self.parse_contract_expr();
            return Expr::new(
                ExprKind::Quantified {
                    forall,
                    params,
                    body: Box::new(body),
                },
                start.join(self.cur().span),
            );
        }
        self.parse_impl_contract()
    }

    /// Contract implication is below the ordinary boolean connectives.  The
    /// operand parser delegates unparenthesised expressions to `parse_expr`;
    /// these layers are needed when a parenthesised `ContractExpr` is followed
    /// by `&&` or `||`, as in the two-sided §14.2 postcondition.
    fn parse_impl_contract(&mut self) -> Expr {
        let start = self.cur().span;
        let lhs = self.parse_contract_or();
        if self.at(Punct::Arrow) || self.at(Punct::LArrow) {
            self.bump();
            let iff = matches!(self.toks[self.pos - 1].kind, TokenKind::P(Punct::LArrow));
            let rhs = self.parse_contract_expr();
            return Expr::new(
                ExprKind::Implies {
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                    iff,
                },
                start.join(self.cur().span),
            );
        }
        lhs
    }

    fn parse_contract_or(&mut self) -> Expr {
        let mut lhs = self.parse_contract_and();
        while self.at(Punct::OrOr) || self.at_soft("or") {
            let start = lhs.span;
            self.bump();
            let rhs = self.parse_contract_and();
            lhs = Expr::new(
                ExprKind::Binary {
                    op: BinOp::Or,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                start.join(self.cur().span),
            );
        }
        lhs
    }

    fn parse_contract_and(&mut self) -> Expr {
        let mut lhs = self.parse_contract_operand();
        while self.at(Punct::AndAnd) || self.at_soft("and") {
            let start = lhs.span;
            self.bump();
            let rhs = self.parse_contract_operand();
            lhs = Expr::new(
                ExprKind::Binary {
                    op: BinOp::And,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                start.join(self.cur().span),
            );
        }
        lhs
    }

    fn parse_contract_operand(&mut self) -> Expr {
        if self.at(Punct::Bang) {
            let start = self.cur().span;
            self.bump();
            let e = self.parse_contract_operand();
            return Expr::new(
                ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(e),
                },
                start.join(self.cur().span),
            );
        }
        if self.at(Punct::LParen) {
            let start = self.cur().span;
            let save = self.pos;
            self.bump();
            let inner = self.parse_contract_expr();
            if self.eat(Punct::RParen) {
                return Expr::new(
                    ExprKind::Block(Block {
                        stmts: vec![],
                        tail: Some(Box::new(inner)),
                        span: start,
                    }),
                    start,
                );
            }
            self.pos = save;
        }
        self.parse_expr()
    }

    fn parse_or(&mut self) -> Expr {
        let mut lhs = self.parse_and();
        loop {
            if self.at(Punct::OrOr) || self.at_soft("or") {
                let start = lhs.span;
                self.bump();
                let rhs = self.parse_and();
                lhs = Expr::new(
                    ExprKind::Binary {
                        op: BinOp::Or,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                    start.join(self.cur().span),
                );
            } else {
                return lhs;
            }
        }
    }

    fn parse_and(&mut self) -> Expr {
        let mut lhs = self.parse_rel();
        loop {
            if self.at(Punct::AndAnd) || self.at_soft("and") {
                let start = lhs.span;
                self.bump();
                let rhs = self.parse_rel();
                lhs = Expr::new(
                    ExprKind::Binary {
                        op: BinOp::And,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                    start.join(self.cur().span),
                );
            } else {
                return lhs;
            }
        }
    }

    fn parse_rel(&mut self) -> Expr {
        let lhs = self.parse_bitor();
        let op = match &self.cur().kind {
            TokenKind::P(Punct::EqEq) => Some(BinOp::Eq),
            TokenKind::P(Punct::NotEq) => Some(BinOp::Ne),
            TokenKind::P(Punct::Lt) => Some(BinOp::Lt),
            TokenKind::P(Punct::Le) => Some(BinOp::Le),
            TokenKind::P(Punct::Gt) => Some(BinOp::Gt),
            TokenKind::P(Punct::Ge) => Some(BinOp::Ge),
            TokenKind::Ident(s) if s == "in" => Some(BinOp::In),
            _ => None,
        };
        match op {
            Some(op) => {
                let start = lhs.span;
                self.bump();
                let rhs = self.parse_bitor();
                Expr::new(
                    ExprKind::Binary {
                        op,
                        lhs: Box::new(lhs),
                        rhs: Box::new(rhs),
                    },
                    start.join(self.cur().span),
                )
            }
            None => lhs,
        }
    }

    fn parse_bitor(&mut self) -> Expr {
        let mut lhs = self.parse_bitxor();
        while self.at(Punct::Pipe) {
            let start = lhs.span;
            self.bump();
            let rhs = self.parse_bitxor();
            lhs = Expr::new(
                ExprKind::Binary {
                    op: BinOp::BitOr,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                start.join(self.cur().span),
            );
        }
        lhs
    }
    fn parse_bitxor(&mut self) -> Expr {
        let mut lhs = self.parse_bitand();
        while self.at(Punct::Caret) {
            let start = lhs.span;
            self.bump();
            let rhs = self.parse_bitand();
            lhs = Expr::new(
                ExprKind::Binary {
                    op: BinOp::BitXor,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                start.join(self.cur().span),
            );
        }
        lhs
    }
    fn parse_bitand(&mut self) -> Expr {
        let mut lhs = self.parse_shift();
        while self.at(Punct::Amp) {
            let start = lhs.span;
            self.bump();
            let rhs = self.parse_shift();
            lhs = Expr::new(
                ExprKind::Binary {
                    op: BinOp::BitAnd,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                start.join(self.cur().span),
            );
        }
        lhs
    }
    fn parse_shift(&mut self) -> Expr {
        let mut lhs = self.parse_add();
        loop {
            let op = if self.at(Punct::Shl) {
                BinOp::Shl
            } else if self.at(Punct::Shr) {
                BinOp::Shr
            } else {
                return lhs;
            };
            let start = lhs.span;
            self.bump();
            let rhs = self.parse_add();
            lhs = Expr::new(
                ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                start.join(self.cur().span),
            );
        }
    }
    fn parse_add(&mut self) -> Expr {
        let mut lhs = self.parse_mul();
        loop {
            let op = if self.at(Punct::Plus) {
                BinOp::Add
            } else if self.at(Punct::Minus) {
                BinOp::Sub
            } else {
                return lhs;
            };
            let start = lhs.span;
            self.bump();
            let rhs = self.parse_mul();
            lhs = Expr::new(
                ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                start.join(self.cur().span),
            );
        }
    }
    fn parse_mul(&mut self) -> Expr {
        let mut lhs = self.parse_cast();
        loop {
            let op = if self.at(Punct::Star) {
                BinOp::Mul
            } else if self.at(Punct::Slash) {
                BinOp::Div
            } else if self.at(Punct::Percent) {
                BinOp::Rem
            } else {
                return lhs;
            };
            let start = lhs.span;
            self.bump();
            let rhs = self.parse_cast();
            lhs = Expr::new(
                ExprKind::Binary {
                    op,
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                },
                start.join(self.cur().span),
            );
        }
    }
    fn parse_cast(&mut self) -> Expr {
        let mut e = self.parse_unary();
        while self.at_soft("as") {
            self.bump();
            let ty = self.parse_type();
            let span = e.span.join(ty.span);
            e = Expr::new(
                ExprKind::Cast {
                    expr: Box::new(e),
                    ty,
                },
                span,
            );
        }
        e
    }

    fn parse_unary(&mut self) -> Expr {
        let start = self.cur().span;
        if self.at(Punct::Minus) {
            self.bump();
            let e = self.parse_unary();
            return Expr::new(
                ExprKind::Unary {
                    op: UnOp::Neg,
                    expr: Box::new(e),
                },
                start.join(self.cur().span),
            );
        }
        if self.at(Punct::Bang) {
            self.bump();
            let e = self.parse_unary();
            return Expr::new(
                ExprKind::Unary {
                    op: UnOp::Not,
                    expr: Box::new(e),
                },
                start.join(self.cur().span),
            );
        }
        if self.at(Punct::Amp) {
            self.bump();
            let mut op = UnOp::Deref; // shared borrow
            if let TokenKind::Ident(s) = &self.cur().kind {
                if s == "mut" {
                    op = UnOp::MutRef;
                    self.bump();
                }
            }
            let e = self.parse_unary();
            return Expr::new(
                ExprKind::Unary {
                    op,
                    expr: Box::new(e),
                },
                start.join(self.cur().span),
            );
        }
        self.parse_try()
    }

    fn parse_try(&mut self) -> Expr {
        let start = self.cur().span;
        if self.at_soft("try")
            && !self.nth(1).is_punct(Punct::Bang)
            && !self.nth(1).is_punct(Punct::LParen)
        {
            self.bump();
            let inner = self.parse_postfix();
            if self.at_kw("else") {
                self.bump();
                let mut pattern = None;
                if self.at(Punct::Pipe) {
                    self.bump();
                    let mut pats = Vec::new();
                    while !self.at(Punct::Pipe) && !self.at_eof() {
                        pats.push(self.parse_pattern());
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                    self.expect(Punct::Pipe);
                    pattern = if pats.len() == 1 {
                        Some(pats.pop().unwrap())
                    } else {
                        Some(Pattern::Tuple(pats, start))
                    };
                }
                let handler = self.parse_block();
                return Expr::new(
                    ExprKind::TryElse {
                        expr: Box::new(inner),
                        pattern,
                        handler,
                    },
                    start.join(self.cur().span),
                );
            }
            return Expr::new(
                ExprKind::Propagate(Box::new(inner)),
                start.join(self.cur().span),
            );
        }
        let e = self.parse_postfix();
        if self.at(Punct::Question) {
            self.bump();
            return Expr::new(
                ExprKind::Propagate(Box::new(e)),
                start.join(self.cur().span),
            );
        }
        e
    }

    fn parse_postfix(&mut self) -> Expr {
        let mut e = self.parse_atom();
        loop {
            if self.at(Punct::Dot) {
                self.bump();
                if self.at_kw("await") {
                    let sp = self.cur().span;
                    self.bump();
                    self.removed_async(sp);
                    continue;
                }
                if let TokenKind::Int { value, .. } = self.cur().kind.clone() {
                    self.bump();
                    let span = e.span.join(self.cur().span);
                    e = Expr::new(
                        ExprKind::TupleIndex {
                            recv: Box::new(e),
                            index: value as u32,
                        },
                        span,
                    );
                    continue;
                }
                let name = match self.ident() {
                    Some(n) => n,
                    None => return e,
                };
                let mut args = Vec::new();
                if self.at(Punct::LBracket) {
                    let saved = self.pos;
                    let diagnostics = self.diags.len();
                    let candidate = self.parse_type_args();
                    if self.at(Punct::LParen) {
                        args = candidate;
                    } else {
                        // `s.base[s.at]` is field access followed by indexing;
                        // method type arguments only precede a call's `(...)`.
                        self.pos = saved;
                        self.diags.truncate(diagnostics);
                    }
                }
                let mut call_args = Vec::new();
                // `x.f()` is a call even with no arguments; only `x.f` is a field.
                let parens = self.at(Punct::LParen);
                if self.at(Punct::LParen) {
                    self.bump();
                    if !self.at(Punct::RParen) {
                        loop {
                            call_args.push(self.parse_expr());
                            if !self.eat(Punct::Comma) {
                                break;
                            }
                        }
                    }
                    self.expect(Punct::RParen);
                }
                let span = e.span.join(self.cur().span);
                if args.is_empty() && call_args.is_empty() && !parens {
                    e = Expr::new(
                        ExprKind::Field {
                            recv: Box::new(e),
                            name,
                        },
                        span,
                    );
                } else {
                    e = Expr::new(
                        ExprKind::MethodCall {
                            recv: Box::new(e),
                            name,
                            args,
                            call_args,
                        },
                        span,
                    );
                }
                continue;
            }
            if self.at(Punct::LParen) {
                self.bump();
                let mut args = Vec::new();
                if !self.at(Punct::RParen) {
                    loop {
                        args.push(self.parse_expr());
                        if !self.eat(Punct::Comma) {
                            break;
                        }
                    }
                }
                self.expect(Punct::RParen);
                let span = e.span.join(self.cur().span);
                e = Expr::new(
                    ExprKind::Call {
                        callee: Box::new(e),
                        args,
                    },
                    span,
                );
                continue;
            }
            if self.at(Punct::LBracket) {
                self.bump();
                // `xs[u32]`-style type argument for builtin ops (vec_load[64]).
                // Only a *function-like* receiver takes one: `ptr.vec_load[64]`
                // is a type argument, while `a[mid]` is an index — `mid` parses
                // as a type path too, so the receiver decides, not the contents.
                let save = self.pos;
                let value_like = matches!(
                    e.kind,
                    ExprKind::Path { .. }
                        | ExprKind::Index { .. }
                        | ExprKind::TupleIndex { .. }
                        | ExprKind::Field { .. }
                        | ExprKind::Lit(_)
                        | ExprKind::Tuple(_)
                );
                let attempt = if value_like {
                    None
                } else {
                    self.eval_silent(|p| {
                        let t = p.parse_type();
                        if p.at(Punct::RBracket) {
                            Some(t)
                        } else {
                            None
                        }
                    })
                };
                if let Some(Some(t)) = attempt {
                    self.bump();
                    let span = e.span.join(self.cur().span);
                    e = Expr::new(
                        ExprKind::Index {
                            recv: Box::new(e),
                            index: Box::new(Expr::unit(t.span)),
                            range_end: None,
                            ty_arg: Some(t),
                        },
                        span,
                    );
                    continue;
                }
                self.pos = save;
                let index = self.parse_expr();
                let mut range_end = None;
                if self.eat(Punct::DotDot) {
                    if self.at(Punct::RBracket) {
                        range_end = Some(None);
                    } else {
                        let hi = self.parse_expr();
                        range_end = Some(Some(Box::new(hi)));
                    }
                } else if self.eat(Punct::Colon) {
                    let _ty = self.parse_type();
                }
                self.expect(Punct::RBracket);
                let span = e.span.join(self.cur().span);
                e = Expr::new(
                    ExprKind::Index {
                        recv: Box::new(e),
                        index: Box::new(index),
                        range_end,
                        ty_arg: None,
                    },
                    span,
                );
                continue;
            }
            return e;
        }
    }

    fn parse_atom(&mut self) -> Expr {
        let start = self.cur().span;
        match self.cur().kind.clone() {
            // A `[` in atom position cannot be an index (postfix has already
            // run), so it opens an array literal. `[a, b, c]` fixes the element
            // type from its elements and the length from their count.
            TokenKind::P(Punct::LBracket) => {
                self.bump();
                let mut elems = Vec::new();
                while !self.at(Punct::RBracket) && !self.at_eof() {
                    elems.push(self.parse_expr());
                    if self.eat(Punct::Comma) {
                        continue;
                    }
                    break;
                }
                self.expect(Punct::RBracket);
                let span = start.join(self.cur().span);
                Expr::new(ExprKind::Array { elems }, span)
            }
            TokenKind::Int { value, suffix, .. } => {
                self.bump();
                Expr::new(ExprKind::Lit(Lit::Int { value, suffix }), start)
            }
            TokenKind::Float { value, suffix, .. } => {
                self.bump();
                Expr::new(ExprKind::Lit(Lit::Float { value, suffix }), start)
            }
            TokenKind::Str(s) => {
                self.bump();
                Expr::new(ExprKind::Lit(Lit::Str(s)), start)
            }
            TokenKind::ByteStr(b) => {
                self.bump();
                Expr::new(ExprKind::Lit(Lit::ByteStr(b)), start)
            }
            TokenKind::Char(c) => {
                self.bump();
                Expr::new(ExprKind::Lit(Lit::Char(c)), start)
            }
            TokenKind::Bool(b) => {
                self.bump();
                Expr::new(ExprKind::Lit(Lit::Bool(b)), start)
            }
            TokenKind::HashLit(h) => {
                self.bump();
                Expr::new(ExprKind::Lit(Lit::Hash(h)), start)
            }
            TokenKind::HashIdent(h) => {
                self.bump();
                Expr::new(ExprKind::Lit(Lit::HashIdent(h)), start)
            }
            TokenKind::P(Punct::Dot) if matches!(self.nth(1).kind, TokenKind::Int { .. }) => {
                self.bump();
                let sp = self.cur().span;
                self.diags.push(
                    Diagnostic::new(
                        ErrorCode::Lex,
                        start.join(sp),
                        "malformed float literal `.5`: Surface requires a leading digit",
                    )
                    .with_subcode("LEX_FLOAT_FORM"),
                );
                self.bump();
                Expr::new(
                    ExprKind::Lit(Lit::Float {
                        value: 0.0,
                        suffix: None,
                    }),
                    start.join(sp),
                )
            }
            TokenKind::P(Punct::LParen) => {
                self.bump();
                let mut elems = Vec::new();
                let mut trailing = false;
                while !self.at(Punct::RParen) && !self.at_eof() {
                    elems.push(self.parse_expr());
                    if self.eat(Punct::Comma) {
                        trailing = true;
                    } else {
                        break;
                    }
                }
                self.expect(Punct::RParen);
                let span = start.join(self.cur().span);
                if elems.len() == 1 && !trailing {
                    let mut e = elems.pop().unwrap();
                    e.span = span;
                    e
                } else {
                    Expr::new(ExprKind::Tuple(elems), span)
                }
            }
            TokenKind::P(Punct::LBrace) => {
                let b = self.parse_block();
                let span = b.span;
                Expr::new(ExprKind::Block(b), span)
            }
            TokenKind::P(Punct::Pipe) => self.parse_closure(false),
            TokenKind::Kw("move") => {
                self.bump();
                self.parse_closure(true)
            }
            TokenKind::Kw("async") => {
                let sp = self.cur().span;
                self.bump();
                self.removed_async(sp);
                if self.at_kw("move") {
                    self.bump();
                    return self.parse_closure(true);
                }
                self.parse_closure(false)
            }
            TokenKind::Kw("unsafe") => {
                self.bump();
                let b = self.parse_block();
                let span = start.join(b.span);
                Expr::new(ExprKind::UnsafeBlock(b), span)
            }
            TokenKind::Kw("if") => self.parse_if(),
            TokenKind::Kw("match") => self.parse_match(),
            TokenKind::Kw("for") => self.parse_for(),
            TokenKind::Kw("while") => self.parse_while(),
            TokenKind::Kw("fold") => self.parse_fold(),
            TokenKind::Kw("par") => self.parse_par(),
            TokenKind::Ident(ref s) if self.in_contract && (s == "forall" || s == "exists") => {
                self.parse_contract_expr()
            }
            TokenKind::Ident(ref s) if s == "alloc" || s == "try_alloc" => {
                let name = s.clone();
                self.bump();
                let mut args = Vec::new();
                while self.starts_atom() {
                    args.push(self.parse_atom());
                }
                let b = if name == "alloc" {
                    Builtin::Alloc { args }
                } else {
                    Builtin::TryAlloc { args }
                };
                Expr::new(ExprKind::Builtin(b), start.join(self.cur().span))
            }
            TokenKind::Ident(ref s) if s == "send" => {
                let save = self.pos;
                let dlen = self.diags.len();
                self.bump();
                let value = self.parse_postfix();
                if self.at(Punct::At) {
                    self.bump();
                    let src = self.ident().unwrap_or_else(|| Ident::new("_", start));
                    self.expect(Punct::Arrow);
                    let dst = self.ident().unwrap_or_else(|| Ident::new("_", start));
                    let within = if self.at_soft("within") {
                        self.bump();
                        Some(Box::new(self.parse_expr()))
                    } else {
                        None
                    };
                    let b = Builtin::Send {
                        value: Box::new(value),
                        src,
                        dst,
                        within,
                    };
                    return Expr::new(ExprKind::Builtin(b), start.join(self.cur().span));
                }
                self.diags.truncate(dlen);
                self.pos = save;
                self.parse_path_expr()
            }
            TokenKind::Ident(_) => {
                if self.at_surface_invocation() {
                    let name = self.ident().unwrap();
                    self.expect(Punct::Bang);
                    if let Some((delim, tokens)) = self.parse_token_tree_delimited() {
                        let span = start.join(self.cur().span);
                        if builtin_fmt::is_builtin(&name.name) {
                            let d = builtin_fmt::check_call_with_context(
                                &name.name,
                                &tokens,
                                span,
                                self.in_contract,
                                self.no_struct_lit,
                            );
                            self.diags.extend(d);
                        }
                        return Expr::new(
                            ExprKind::SurfaceCall {
                                name,
                                delim,
                                tokens,
                            },
                            span,
                        );
                    }
                    return Expr::new(ExprKind::Tuple(vec![]), start);
                }
                self.parse_path_expr()
            }
            other => {
                let sp = self.cur().span;
                self.error(
                    sp,
                    format!("expected an expression, found {}", other.describe()),
                );
                self.bump();
                Expr::new(ExprKind::Tuple(vec![]), sp)
            }
        }
    }

    fn starts_atom(&self) -> bool {
        matches!(
            &self.cur().kind,
            TokenKind::Ident(_)
                | TokenKind::Int { .. }
                | TokenKind::Float { .. }
                | TokenKind::Str(_)
                | TokenKind::ByteStr(_)
                | TokenKind::Char(_)
                | TokenKind::Bool(_)
                | TokenKind::P(Punct::LParen)
                | TokenKind::P(Punct::LBrace)
                | TokenKind::P(Punct::LBracket)
        )
    }

    fn parse_path_expr(&mut self) -> Expr {
        let start = self.cur().span;
        let path = match self.parse_path() {
            Some(p) => p,
            None => return Expr::new(ExprKind::Tuple(vec![]), start),
        };
        let mut args = Vec::new();
        if self.at(Punct::LBracket) {
            let save = self.pos;
            // A module-qualified path followed by `(...)` reads its brackets
            // as generic arguments (`chan::bounded[u64, 16](...)`, D-104
            // phase 2): indexing a module path and immediately calling the
            // element is not a shape the language has, so the generic
            // reading wins there. A single-segment path keeps the index
            // reading (`handlers[i](x)`), and a trailing `(` after a
            // capitalised last segment (a module constant) also stays an
            // index. Struct literals and `::` continuations keep their
            // existing readings on every path.
            let generic_call = path.segments.len() >= 2
                && path
                    .segments
                    .last()
                    .is_some_and(|seg| seg.name.starts_with(|c: char| c.is_lowercase()));
            let attempt = self.eval_silent(|p| {
                let a = p.parse_type_args();
                if (!p.no_struct_lit && p.at(Punct::LBrace))
                    || p.at(Punct::ColonColon)
                    || (generic_call && p.at(Punct::LParen))
                {
                    Some(a)
                } else {
                    None
                }
            });
            match attempt {
                Some(Some(a)) => args = a,
                _ => self.pos = save,
            }
        }
        if self.at(Punct::LBrace) && !self.no_struct_lit {
            let saved = self.no_struct_lit;
            self.no_struct_lit = false;
            self.bump();
            let mut fields = Vec::new();
            let mut base = None;
            while !self.at(Punct::RBrace) && !self.at_eof() {
                if self.at(Punct::DotDot) {
                    self.bump();
                    base = Some(Box::new(self.parse_expr()));
                    self.eat(Punct::Comma);
                    break;
                }
                let name = match self.ident() {
                    Some(n) => n,
                    None => break,
                };
                self.expect(Punct::Colon);
                let value = self.parse_expr();
                fields.push(FieldInit { name, value });
                if !self.eat(Punct::Comma) {
                    break;
                }
            }
            self.expect(Punct::RBrace);
            self.no_struct_lit = saved;
            let span = start.join(self.cur().span);
            return Expr::new(
                ExprKind::StructLit {
                    path,
                    args,
                    fields,
                    base,
                },
                span,
            );
        }
        let span = start.join(self.cur().span);
        Expr::new(ExprKind::Path { path, args }, span)
    }

    fn parse_closure(&mut self, is_move: bool) -> Expr {
        let start = self.cur().span;
        self.expect(Punct::Pipe);
        let mut params = Vec::new();
        while !self.at(Punct::Pipe) && !self.at_eof() {
            let pattern = self.parse_pattern();
            let ty = if self.eat(Punct::Colon) {
                Some(self.parse_type())
            } else {
                None
            };
            params.push(ClosureParam { pattern, ty });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::Pipe);
        let ret = if self.eat(Punct::Arrow) {
            Some(self.parse_type())
        } else {
            None
        };
        let body = if self.at(Punct::LBrace) {
            let b = self.parse_block();
            let span = b.span;
            Expr::new(ExprKind::Block(b), span)
        } else {
            self.parse_expr()
        };
        Expr::new(
            ExprKind::Closure {
                is_move,
                params,
                ret,
                body: Box::new(body),
            },
            start.join(self.cur().span),
        )
    }

    fn parse_if(&mut self) -> Expr {
        let start = self.cur().span;
        self.bump();
        let saved = self.no_struct_lit;
        self.no_struct_lit = true;
        let cond = self.parse_expr();
        self.no_struct_lit = saved;
        let then_block = self.parse_block();
        let else_block = if self.at_kw("else") {
            self.bump();
            if self.at_kw("if") {
                Some(Box::new(self.parse_if()))
            } else {
                let b = self.parse_block();
                let span = b.span;
                Some(Box::new(Expr::new(ExprKind::Block(b), span)))
            }
        } else {
            None
        };
        Expr::new(
            ExprKind::If {
                cond: Box::new(cond),
                then_block,
                else_block,
            },
            start.join(self.cur().span),
        )
    }

    fn parse_match(&mut self) -> Expr {
        let start = self.cur().span;
        self.bump();
        let saved = self.no_struct_lit;
        self.no_struct_lit = true;
        let scrutinee = self.parse_expr();
        self.no_struct_lit = saved;
        self.expect(Punct::LBrace);
        let mut arms = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let astart = self.cur().span;
            let pattern = self.parse_pattern();
            let guard = if self.at_kw("if") {
                self.bump();
                let saved = self.no_struct_lit;
                self.no_struct_lit = true;
                let g = self.parse_expr();
                self.no_struct_lit = saved;
                Some(g)
            } else {
                None
            };
            self.expect(Punct::FatArrow);
            let body = if self.at(Punct::LBrace) {
                self.parse_block()
            } else {
                let e = self.parse_expr();
                let span = e.span;
                Block {
                    stmts: vec![],
                    tail: Some(Box::new(e)),
                    span,
                }
            };
            arms.push(Arm {
                pattern,
                guard,
                body,
                span: astart.join(self.cur().span),
            });
            self.eat(Punct::Comma);
        }
        self.expect(Punct::RBrace);
        Expr::new(
            ExprKind::Match {
                scrutinee: Box::new(scrutinee),
                arms,
            },
            start.join(self.cur().span),
        )
    }

    fn parse_state_inits(&mut self) -> Vec<StateInit> {
        let mut inits = Vec::new();
        self.expect(Punct::LParen);
        while !self.at(Punct::RParen) && !self.at_eof() {
            let name = match self.ident() {
                Some(n) => n,
                None => break,
            };
            let ty = if self.eat(Punct::Colon) {
                Some(self.parse_type())
            } else {
                None
            };
            self.expect(Punct::Eq);
            let value = self.parse_expr();
            inits.push(StateInit { name, ty, value });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen);
        inits
    }

    fn parse_meas(&mut self) -> Option<(Box<Expr>, String)> {
        if !(self.at_soft("meas") && self.nth(1).is_punct(Punct::LParen)) {
            return None;
        }
        self.bump();
        self.bump();
        let e = self.parse_expr();
        self.expect(Punct::Comma);
        let dec = match self.ident() {
            Some(i) => i.name,
            None => "LINEAR".to_string(),
        };
        self.expect(Punct::RParen);
        Some((Box::new(e), dec))
    }

    fn parse_inv(&mut self) -> Option<Box<Expr>> {
        if self.at_soft("inv") && self.nth(1).is_punct(Punct::LParen) {
            self.bump();
            self.bump();
            let e = self.parse_expr_contract();
            self.expect(Punct::RParen);
            Some(Box::new(e))
        } else {
            None
        }
    }

    /// Whether `e` can head an iterate `for x in e` (§3.3): a variable, or a
    /// field/index chain over one. The desugared index re-reads the
    /// collection each iteration (`len` is read once, at entry — the range
    /// head lowers its bounds once), so a computed head would re-evaluate;
    /// those are rejected where the fix is a `let`.
    fn collectable(e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Path { .. } => true,
            ExprKind::Field { recv, .. } | ExprKind::Index { recv, .. } => Self::collectable(recv),
            _ => false,
        }
    }

    fn parse_for(&mut self) -> Expr {
        let start = self.cur().span;
        self.bump();
        let var = self.ident().unwrap_or_else(|| Ident::new("_", start));
        if self.at_soft("in") || self.at_kw("in") {
            self.bump();
        } else {
            self.expect_kw("in");
        }
        // The head is a block-head position (§3.1 decision point (d)): after
        // `for IDENT in <Expr>` a following `..` selects the range form and
        // anything else the iterate form. The head is parsed with struct
        // literals suppressed so the body's `{` opens the body, not a
        // literal (`for x in coll { … }`); the flag is shallow — call
        // arguments inside the head still admit literals.
        let saved = self.no_struct_lit;
        self.no_struct_lit = true;
        let head = self.parse_expr();
        self.no_struct_lit = saved;
        if self.eat(Punct::DotDot) {
            // The range end is a block-head position like `if`/`while`'s
            // condition: the body's `{` starts the body, not a struct
            // literal, so `for i in 0..n { … }` must parse as a `for` and
            // not as `n { … }`.
            let saved = self.no_struct_lit;
            self.no_struct_lit = true;
            let hi = self.parse_expr();
            self.no_struct_lit = saved;
            let state = if self.at_soft("with") && self.nth(1).is_punct(Punct::LParen) {
                self.bump();
                self.parse_state_inits()
            } else {
                vec![]
            };
            let inv = self.parse_inv();
            let body = self.parse_block();
            return Expr::new(
                ExprKind::For {
                    var,
                    lo: Box::new(head),
                    hi: Box::new(hi),
                    state,
                    inv,
                    body,
                },
                start.join(self.cur().span),
            );
        }
        // Iterate form `for x in <coll>` (§3.3). It desugars to the range
        // fold `for __iter in 0..coll.len() { let x = coll[__iter]; … }`, so
        // the canonical invariant `i ≤ len`, the measure, the index
        // obligations and the `break`/`continue` rules are exactly the range
        // loop's — §3.3's stated lowering, with `len` evaluated once at
        // entry because the range head lowers its bounds once. The item
        // binding is whatever an index expression binds: a copy for `Copy`
        // elements, an owned value for `own` elements (the body consumes or
        // frees it), a borrow for borrowing elements. A leading `&`/`&mut`
        // is dropped: indexing already reads through a borrow and never
        // consumes the collection, which is §3.3's "an `own` container is
        // implicitly borrowed".
        let mut coll = head;
        while let ExprKind::Unary {
            op: UnOp::Deref | UnOp::MutRef,
            expr,
        } = coll.kind
        {
            coll = *expr;
        }
        if !Self::collectable(&coll) {
            self.error(
                coll.span,
                "the iterate form needs a place — a variable or a field/index \
                 chain — not a computed collection; bind the collection with \
                 `let` first (`let c = …; for x in c { … }`)",
            );
        }
        let idx = Ident::new(format!("__iter{}", start.start), var.span);
        let lo = Expr::new(
            ExprKind::Lit(Lit::Int {
                value: 0,
                suffix: None,
            }),
            var.span,
        );
        let hi = Expr::new(
            ExprKind::MethodCall {
                recv: Box::new(coll.clone()),
                name: Ident::new("len", coll.span),
                args: vec![],
                call_args: vec![],
            },
            coll.span,
        );
        let elem = Stmt::Let {
            pattern: Pattern::Bind(var.clone()),
            ty: None,
            value: Expr::new(
                ExprKind::Index {
                    recv: Box::new(coll),
                    index: Box::new(Expr::new(
                        ExprKind::Path {
                            path: Path::single(idx.clone()),
                            args: vec![],
                        },
                        var.span,
                    )),
                    range_end: None,
                    ty_arg: None,
                },
                var.span,
            ),
            by: None,
            mutable: false,
            span: var.span,
        };
        let state = if self.at_soft("with") && self.nth(1).is_punct(Punct::LParen) {
            self.bump();
            self.parse_state_inits()
        } else {
            vec![]
        };
        let inv = self.parse_inv();
        let mut body = self.parse_block();
        let mut stmts = Vec::with_capacity(body.stmts.len() + 1);
        stmts.push(elem);
        stmts.extend(body.stmts);
        body.stmts = stmts;
        Expr::new(
            ExprKind::For {
                var: idx,
                lo: Box::new(lo),
                hi: Box::new(hi),
                state,
                inv,
                body,
            },
            start.join(self.cur().span),
        )
    }

    fn parse_while(&mut self) -> Expr {
        let start = self.cur().span;
        self.bump();
        // §3.3 WhileExpr: `while (Expr)` and `while Expr` are identical; a bare
        // condition stops at the body's `{` (the block-head restriction of
        // §3.1), exactly as `if` does.
        let saved = self.no_struct_lit;
        self.no_struct_lit = true;
        let cond = self.parse_expr();
        self.no_struct_lit = saved;
        let state = if self.at_soft("with") && self.nth(1).is_punct(Punct::LParen) {
            self.bump();
            self.parse_state_inits()
        } else {
            vec![]
        };
        let meas = self.parse_meas();
        let inv = self.parse_inv();
        let init_by = if self.at_soft("init") {
            self.bump();
            self.parse_optional_proof()
        } else {
            None
        };
        let body = self.parse_block();
        let else_block = if self.at_kw("else") {
            self.bump();
            Some(self.parse_block())
        } else {
            None
        };
        Expr::new(
            ExprKind::While {
                cond: Box::new(cond),
                state,
                meas,
                inv,
                init_by,
                body,
                else_block,
            },
            start.join(self.cur().span),
        )
    }

    fn parse_fold(&mut self) -> Expr {
        let start = self.cur().span;
        self.bump();
        let state = self.parse_state_inits();
        let meas = self.parse_meas();
        let inv = self.parse_inv();
        let init_by = if self.at_soft("init") {
            self.bump();
            self.parse_optional_proof()
        } else {
            None
        };
        self.fold_depth += 1;
        let body = self.parse_block();
        self.fold_depth -= 1;
        Expr::new(
            ExprKind::Fold {
                state,
                meas,
                inv,
                init_by,
                body,
            },
            start.join(self.cur().span),
        )
    }

    fn parse_par(&mut self) -> Expr {
        let start = self.cur().span;
        self.bump();
        let with = if self.at_soft("with") {
            self.bump();
            Some(self.ident().unwrap_or_else(|| Ident::new("held", start)))
        } else {
            None
        };
        self.expect(Punct::LBrace);
        let mut lanes = Vec::new();
        loop {
            let lstart = self.cur().span;
            if !self.eat_soft("let") {
                self.error(self.cur().span, "expected `let` in par lane");
                break;
            }
            let name = match self.ident() {
                Some(n) => n,
                None => break,
            };
            self.expect(Punct::Eq);
            let value = self.parse_expr();
            let by = self.parse_optional_proof();
            self.expect(Punct::Semi);
            lanes.push(Lane {
                name,
                value,
                by,
                span: lstart.join(self.cur().span),
            });
            if !self.eat(Punct::OrOr) {
                break;
            }
        }
        self.expect(Punct::RBrace);
        Expr::new(ExprKind::Par { with, lanes }, start.join(self.cur().span))
    }

    // ---------------------------------------------------------------- token trees
    /// `E1004/SHADOW_BUILTIN`: a user `macro` may not take the name of
    /// a builtin formatting form (§3.4).
    fn shadow_check(&mut self, name: &Ident) {
        if builtin_fmt::is_builtin(&name.name) {
            self.diags.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    name.span,
                    format!(
                        "`{}` is a builtin form and cannot be redefined (SPEC §3.4)",
                        name.name
                    ),
                )
                .with_subcode("SHADOW_BUILTIN"),
            );
        }
    }

    fn parse_token_tree_delimited(&mut self) -> Option<(Punct, Vec<TokenTree>)> {
        let open = match &self.cur().kind {
            TokenKind::P(p @ (Punct::LParen | Punct::LBracket | Punct::LBrace)) => *p,
            _ => {
                self.error(self.cur().span, "expected `(`, `[` or `{`");
                return None;
            }
        };
        self.bump();
        let close = lattice_ast::core::delimiter_close(open);
        let mut inner = Vec::new();
        while !self.at_eof() {
            if self.at(close) {
                self.bump();
                break;
            }
            if let TokenKind::P(p @ (Punct::LParen | Punct::LBracket | Punct::LBrace)) =
                self.cur().kind.clone()
            {
                let sp = self.cur().span;
                self.bump();
                let ic = lattice_ast::core::delimiter_close(p);
                inner.push(self.capture_nested(sp, p, ic));
                continue;
            }
            if matches!(
                self.cur().kind,
                TokenKind::P(Punct::RParen)
                    | TokenKind::P(Punct::RBracket)
                    | TokenKind::P(Punct::RBrace)
            ) {
                self.bump();
                continue;
            }
            inner.push(TokenTree::Leaf(self.bump()));
        }
        Some((open, inner))
    }

    fn capture_nested(&mut self, span: Span, open: Punct, close: Punct) -> TokenTree {
        let mut sub = Vec::new();
        while !self.at_eof() {
            if self.at(close) {
                self.bump();
                break;
            }
            if let TokenKind::P(p @ (Punct::LParen | Punct::LBracket | Punct::LBrace)) =
                self.cur().kind.clone()
            {
                let s2 = self.cur().span;
                self.bump();
                let ic = lattice_ast::core::delimiter_close(p);
                sub.push(self.capture_nested(s2, p, ic));
                continue;
            }
            sub.push(TokenTree::Leaf(self.bump()));
        }
        TokenTree::Delimited {
            delim: open,
            inner: sub,
            span,
        }
    }

    // ---------------------------------------------------------------- declarations
    fn parse_use(&mut self) -> Option<UseDecl> {
        let start = self.cur().span;
        self.bump();
        if let TokenKind::Str(s) = self.cur().kind.clone() {
            self.bump();
            let alias = if self.eat_soft("as") {
                Some(self.ident()?)
            } else {
                None
            };
            let eff = self.parse_eff_clause();
            self.expect(Punct::Semi);
            return Some(UseDecl {
                path: None,
                group: vec![],
                hash: Some(s),
                alias,
                eff,
                span: start.join(self.cur().span),
            });
        }
        if let TokenKind::HashLit(h) = self.cur().kind.clone() {
            self.bump();
            let alias = if self.eat_soft("as") {
                Some(self.ident()?)
            } else {
                None
            };
            let eff = self.parse_eff_clause();
            self.expect(Punct::Semi);
            // Content imports are stored with their `#` sigil, as the string
            // form `use \"#<hash>\"` is (§3.1, §1.3.9).
            return Some(UseDecl {
                path: None,
                group: vec![],
                hash: Some(format!("#{h}")),
                alias,
                eff,
                span: start.join(self.cur().span),
            });
        }
        let mut segments = vec![self.ident()?];
        let mut group = Vec::new();
        while self.at(Punct::ColonColon) {
            self.bump();
            if self.eat(Punct::LBrace) {
                while !self.at(Punct::RBrace) && !self.at_eof() {
                    if let Some(id) = self.ident() {
                        group.push(id);
                    }
                    if !self.eat(Punct::Comma) {
                        break;
                    }
                }
                self.expect(Punct::RBrace);
                break;
            }
            match self.ident() {
                Some(i) => segments.push(i),
                None => break,
            }
        }
        let path = Some(Path::new(segments, start));
        let alias = if self.eat_soft("as") {
            Some(self.ident()?)
        } else {
            None
        };
        let eff = self.parse_eff_clause();
        self.expect(Punct::Semi);
        Some(UseDecl {
            path,
            group,
            hash: None,
            alias,
            eff,
            span: start.join(self.cur().span),
        })
    }

    fn parse_mod(&mut self) -> Option<ModDecl> {
        let start = self.cur().span;
        self.bump();
        let name = self.ident()?;
        if self.eat(Punct::Semi) {
            return Some(ModDecl {
                name,
                items: None,
                span: start.join(self.cur().span),
            });
        }
        self.expect(Punct::LBrace);
        let mut items = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let before = self.pos;
            if let Some(i) = self.parse_item() {
                items.push(i);
            }
            if self.pos == before {
                self.bump();
            }
        }
        self.expect(Punct::RBrace);
        Some(ModDecl {
            name,
            items: Some(items),
            span: start.join(self.cur().span),
        })
    }

    fn parse_type_alias(&mut self) -> Option<TypeAliasDecl> {
        let start = self.cur().span;
        self.bump();
        let name = self.ident()?;
        let generics = self.parse_generics();
        self.expect(Punct::Eq);
        let ty = self.parse_type();
        self.expect(Punct::Semi);
        Some(TypeAliasDecl {
            name,
            generics,
            ty,
            span: start.join(self.cur().span),
        })
    }

    fn parse_const(&mut self) -> Option<ConstDecl> {
        let start = self.cur().span;
        self.bump();
        let name = self.ident()?;
        self.expect(Punct::Colon);
        let ty = self.parse_type();
        self.expect(Punct::Eq);
        let value = self.parse_expr();
        self.expect(Punct::Semi);
        Some(ConstDecl {
            name,
            ty,
            value,
            span: start.join(self.cur().span),
        })
    }

    fn parse_opaque(&mut self) -> Option<OpaqueDecl> {
        let start = self.cur().span;
        self.bump();
        self.expect_kw("type");
        let name = self.ident()?;
        let generics = self.parse_generics();
        let repr = if self.eat(Punct::Eq) {
            Some(self.parse_type())
        } else {
            None
        };
        self.expect(Punct::Semi);
        Some(OpaqueDecl {
            name,
            generics,
            repr,
            span: start.join(self.cur().span),
        })
    }

    fn parse_struct(&mut self) -> Option<StructDecl> {
        self.bump();
        let name = self.ident()?;
        let generics = self.parse_generics();
        self.expect(Punct::LBrace);
        let mut fields = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let fstart = self.cur().span;
            let attrs = self.parse_attrs();
            let vis = self.parse_vis();
            let fname = match self.ident() {
                Some(n) => n,
                None => break,
            };
            self.expect(Punct::Colon);
            let ty = self.parse_type();
            fields.push(FieldDecl {
                attrs,
                vis,
                name: fname,
                ty,
                span: fstart.join(self.cur().span),
            });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RBrace);
        Some(StructDecl {
            name,
            generics,
            fields,
        })
    }

    fn parse_enum(&mut self) -> Option<EnumDecl> {
        self.bump();
        let name = self.ident()?;
        let generics = self.parse_generics();
        self.expect(Punct::LBrace);
        let mut variants = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let vstart = self.cur().span;
            let attrs = self.parse_attrs();
            let vname = match self.ident() {
                Some(n) => n,
                None => break,
            };
            let mut payload = Vec::new();
            let mut fields = Vec::new();
            let mut named = false;
            if self.eat(Punct::LParen) {
                while !self.at(Punct::RParen) && !self.at_eof() {
                    payload.push(self.parse_type());
                    if !self.eat(Punct::Comma) {
                        break;
                    }
                }
                self.expect(Punct::RParen);
            } else if self.eat(Punct::LBrace) {
                named = true;
                while !self.at(Punct::RBrace) && !self.at_eof() {
                    let fstart = self.cur().span;
                    let field_attrs = self.parse_attrs();
                    let vis = self.parse_vis();
                    let fname = match self.ident() {
                        Some(n) => n,
                        None => break,
                    };
                    self.expect(Punct::Colon);
                    let ty = self.parse_type();
                    fields.push(FieldDecl {
                        attrs: field_attrs,
                        vis,
                        name: fname,
                        ty,
                        span: fstart.join(self.cur().span),
                    });
                    if !self.eat(Punct::Comma) {
                        break;
                    }
                }
                self.expect(Punct::RBrace);
            }
            variants.push(VariantDecl {
                attrs,
                name: vname,
                payload,
                fields,
                named,
                span: vstart.join(self.cur().span),
            });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RBrace);
        Some(EnumDecl {
            name,
            generics,
            variants,
        })
    }

    fn parse_eff_clause(&mut self) -> Option<EffectSet> {
        if self.at_soft("eff") && self.nth(1).is_punct(Punct::LParen) {
            let span = self.cur().span;
            self.bump();
            self.bump();
            let mut caps = Vec::new();
            while !self.at(Punct::RParen) && !self.at_eof() {
                if let Some(id) = self.ident() {
                    caps.push(id);
                }
                if !self.eat(Punct::Comma) {
                    break;
                }
            }
            self.expect(Punct::RParen);
            return Some(EffectSet {
                caps,
                span: span.join(self.cur().span),
            });
        }
        None
    }

    fn parse_cost_clause(&mut self) -> Option<Vec<CostBound>> {
        if !(self.at_soft("cost") && self.nth(1).is_punct(Punct::LParen)) {
            return None;
        }
        self.bump();
        self.bump();
        let mut bounds = Vec::new();
        while !self.at(Punct::RParen) && !self.at_eof() {
            let dim = match self.ident().map(|i| i.name) {
                Some(d) => match d.as_str() {
                    "time" => CostDim::Time,
                    "work" => CostDim::Work,
                    "mem" => CostDim::Mem,
                    "span" => CostDim::Span,
                    "model" => CostDim::Model,
                    other => {
                        self.error(self.cur().span, format!("unknown cost dimension `{other}`"));
                        CostDim::Time
                    }
                },
                None => break,
            };
            let op = if self.at(Punct::Le) || self.at(Punct::Lt) {
                self.bump();
                CostOp::Le
            } else if self.at(Punct::Eq) || self.at(Punct::EqEq) {
                self.bump();
                CostOp::Eq
            } else {
                self.error(self.cur().span, "expected `<=` or `=` in cost bound");
                CostOp::Le
            };
            let expr = self.parse_expr();
            // COST-AUTO §4: `auto` is a request to synthesise the bound, so it
            // is only meaningful under `<=`. `= auto` would pin the cost to an
            // exact value nobody wrote, which is exactly the claim the
            // synthesiser must refuse — say so here, at the token, instead of
            // letting `auto` read as an ordinary identifier below.
            if let ExprKind::Path { path, .. } = &expr.kind {
                if path.segments.len() == 1 && path.segments[0].name == "auto" && op == CostOp::Eq {
                    self.error(
                        expr.span,
                        "`= auto` is not a bound: `auto` asks the checker to                          synthesise the bound, and a synthesised bound is an                          upper estimate, never an exact value. Write `<= auto`",
                    );
                }
            }
            bounds.push(CostBound { dim, op, expr });
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen);
        Some(bounds)
    }

    fn parse_clauses(&mut self) -> Clauses {
        let start = self.cur().span;
        let mut c = Clauses::default();
        loop {
            if self.at_soft("requires") && !self.nth(1).is_punct(Punct::Colon) {
                self.bump();
                let e = self.parse_expr_contract();
                c.requires.push(e);
                continue;
            }
            if self.at_soft("ensures") && !self.nth(1).is_punct(Punct::Colon) {
                self.bump();
                let e = self.parse_expr_contract();
                c.ensures.push(e);
                continue;
            }
            if self.at_soft("eff") && self.nth(1).is_punct(Punct::LParen) {
                if let Some(e) = self.parse_eff_clause() {
                    c.eff = Some(e);
                }
                continue;
            }
            if self.at_soft("cost") && self.nth(1).is_punct(Punct::LParen) {
                if let Some(b) = self.parse_cost_clause() {
                    c.cost = b;
                }
                continue;
            }
            if self.at_soft("meas") && self.nth(1).is_punct(Punct::LParen) {
                c.meas = self.parse_meas();
                continue;
            }
            if self.at_soft("provides") && self.nth(1).is_punct(Punct::LParen) {
                self.bump();
                self.expect(Punct::LParen);
                while !self.at(Punct::RParen) && !self.at_eof() {
                    let start = self.cur().span;
                    let Some(kind) = self.ident() else {
                        self.skip_to_sync();
                        break;
                    };
                    self.expect(Punct::Eq);
                    // Block 8: the clause carries a construction expression
                    // (`provides(fs = mem(...))`), evaluated in the root's
                    // scope at entry — not a bare type path.
                    let value = self.parse_expr();
                    c.provides.push(Provide {
                        span: start.join(value.span),
                        kind,
                        value,
                    });
                    if !self.eat(Punct::Comma) {
                        break;
                    }
                }
                self.expect(Punct::RParen);
                continue;
            }
            break;
        }
        c.span = start.join(self.cur().span);
        c
    }

    fn parse_params(&mut self) -> Vec<Param> {
        let mut params = Vec::new();
        self.expect(Punct::LParen);
        while !self.at(Punct::RParen) && !self.at_eof() {
            let start = self.cur().span;
            let attrs = self.parse_attrs();
            if self.at(Punct::Amp) && self.nth(1).is_soft("self") {
                self.bump();
                self.bump();
                params.push(Param {
                    attrs,
                    kind: ParamKind::SelfRef { mutable: false },
                    span: start,
                });
            } else if self.at(Punct::Amp)
                && self.nth(1).is_soft("mut")
                && self.nth(2).is_soft("self")
            {
                // `self` lexes as an identifier, not a hard keyword (`tok.rs`
                // `is_soft`), so asking `is_kw("self")` here made this branch
                // unreachable and `&mut self` fell through to the type parser —
                // `expected ")", found "&"`. DEVIATIONS D-78.
                self.bump();
                self.bump();
                self.bump();
                params.push(Param {
                    attrs,
                    kind: ParamKind::SelfRef { mutable: true },
                    span: start,
                });
            } else if self.at_soft("self")
                && matches!(
                    self.nth(1).kind,
                    TokenKind::P(Punct::Comma) | TokenKind::P(Punct::RParen)
                )
            {
                self.bump();
                params.push(Param {
                    attrs,
                    kind: ParamKind::SelfValue,
                    span: start,
                });
            } else if !attrs.is_empty()
                && matches!(
                    self.cur().kind,
                    TokenKind::P(Punct::Comma) | TokenKind::P(Punct::RParen)
                )
            {
                params.push(Param {
                    attrs,
                    kind: ParamKind::AttrOnly(vec![]),
                    span: start,
                });
            } else {
                let name = match self.ident() {
                    Some(n) => n,
                    None => break,
                };
                let node = if self.eat(Punct::At) {
                    self.ident()
                } else {
                    None
                };
                self.expect(Punct::Colon);
                let ty = self.parse_type();
                params.push(Param {
                    attrs,
                    kind: ParamKind::Named { name, node, ty },
                    span: start.join(self.cur().span),
                });
            }
            if !self.eat(Punct::Comma) {
                break;
            }
        }
        self.expect(Punct::RParen);
        params
    }

    fn parse_ret(&mut self) -> Option<RetTy> {
        if !self.eat(Punct::Arrow) {
            return None;
        }
        let start = self.cur().span;
        if self.at(Punct::LParen) {
            self.bump();
            let mut comps = Vec::new();
            while !self.at(Punct::RParen) && !self.at_eof() {
                comps.push(self.parse_named_type());
                if !self.eat(Punct::Comma) {
                    break;
                }
            }
            self.expect(Punct::RParen);
            return Some(RetTy {
                components: comps,
                span: start.join(self.cur().span),
            });
        }
        let nt = self.parse_named_type();
        Some(RetTy {
            components: vec![nt],
            span: start.join(self.cur().span),
        })
    }

    fn parse_named_type(&mut self) -> NamedType {
        let mut name = None;
        if let TokenKind::Ident(_) = self.cur().kind {
            if self.nth(1).is_punct(Punct::Colon) {
                name = self.ident();
                self.bump();
            }
        }
        let ty = self.parse_type();
        let node = if self.eat(Punct::At) {
            self.ident()
        } else {
            None
        };
        NamedType { name, ty, node }
    }

    fn parse_fn(&mut self, is_unsafe: bool) -> Option<FnDecl> {
        let start = self.cur().span;
        let mut is_unsafe = is_unsafe;
        loop {
            if self.at_kw("async") {
                let sp = self.cur().span;
                self.bump();
                self.removed_async(sp);
            } else if self.at_kw("unsafe") {
                is_unsafe = true;
                self.bump();
            } else {
                break;
            }
        }
        self.expect_kw("fn");
        let name = self.ident()?;
        let generics = self.parse_generics();
        let params = self.parse_params();
        let ret = self.parse_ret();
        let clauses = self.parse_clauses();
        // `derived;` says the body is the term the contract defines the result by.
        // The expander materialises it, so nothing downstream sees a special form;
        // the word here is where a reviewer sees that the body is not written.
        let derived = self.at_soft("derived");
        let body = if derived {
            let span = self.cur().span;
            self.bump();
            self.expect(Punct::Semi);
            Block::empty(span)
        } else {
            self.parse_block()
        };
        Some(FnDecl {
            name,
            generics,
            params,
            ret,
            clauses,
            body,
            is_unsafe,
            is_stream: false,
            state: vec![],
            chor: None,
            derived,
            span: start.join(self.cur().span),
        })
    }

    /// `derived;` where a block is required: a body whose *shape* carries the
    /// meaning (a state machine, a choreography) is not something a contract
    /// states, so the word is rejected here by name instead of surfacing as
    /// `expected \`{\`` two lines later.
    fn reject_derived(&mut self, what: &str) -> bool {
        if !self.at_soft("derived") {
            return false;
        }
        let span = self.cur().span;
        self.bump();
        self.eat(Punct::Semi);
        self.error(
            span,
            format!("{what} cannot be derived: the contract states facts about values, not this body's shape"),
        );
        true
    }

    fn parse_stream(&mut self) -> Option<FnDecl> {
        let start = self.cur().span;
        self.bump();
        self.expect_kw("fn");
        let name = self.ident()?;
        let generics = self.parse_generics();
        let params = self.parse_params();
        let ret = self.parse_ret();
        let mut state = Vec::new();
        if self.at_soft("state") && self.nth(1).is_punct(Punct::LParen) {
            self.bump();
            state = self.parse_params();
        }
        if self.at_soft("inv") {
            self.bump();
            let _inv = self.parse_expr_contract();
        }
        let clauses = self.parse_clauses();
        if self.reject_derived("a `stream fn` body (a state machine over a protocol)") {
            return None;
        }
        let body = self.parse_block();
        Some(FnDecl {
            name,
            generics,
            params,
            ret,
            clauses,
            body,
            is_unsafe: false,
            is_stream: true,
            derived: false,
            state,
            chor: None,
            span: start.join(self.cur().span),
        })
    }

    fn parse_chor(&mut self) -> Option<FnDecl> {
        let start = self.cur().span;
        self.bump();
        self.expect_kw("fn");
        let name = self.ident()?;
        let nodes = if self.at(Punct::At) {
            self.bump();
            let _ = self.ident();
            self.expect(Punct::LBracket);
            let mut nodes = Vec::new();
            while !self.at(Punct::RBracket) && !self.at_eof() {
                if let Some(i) = self.ident() {
                    nodes.push(i);
                }
                if !self.eat(Punct::Comma) {
                    break;
                }
            }
            self.expect(Punct::RBracket);
            nodes
        } else {
            vec![]
        };
        let generics = self.parse_generics();
        let params = self.parse_params();
        let ret = self.parse_ret();
        let clauses = self.parse_clauses();
        if self.reject_derived("a `chor fn` body (a message order between nodes)") {
            return None;
        }
        let body = self.parse_block();
        Some(FnDecl {
            name,
            generics,
            params,
            ret,
            clauses,
            body,
            is_unsafe: false,
            is_stream: false,
            state: vec![],
            chor: Some(ChorInfo { nodes, span: start }),
            derived: false,
            span: start.join(self.cur().span),
        })
    }

    fn parse_lemma(&mut self) -> Option<LemmaDecl> {
        let start = self.cur().span;
        self.bump();
        let name = self.ident()?;
        let generics = self.parse_generics();
        let params = self.parse_params();
        let mut requires = Vec::new();
        if self.at_soft("requires") {
            self.bump();
            requires.push(self.parse_expr_contract());
        }
        let mut ensures = Vec::new();
        if self.at_soft("ensures") {
            self.bump();
            ensures.push(self.parse_expr_contract());
        }
        let proof = if self.at_soft("by") {
            self.parse_proof()
        } else {
            self.error(self.cur().span, "lemma requires `by <proof>`");
            Proof {
                steps: vec![],
                span: start,
            }
        };
        self.expect(Punct::Semi);
        Some(LemmaDecl {
            name,
            generics,
            params,
            requires,
            ensures,
            proof,
            span: start.join(self.cur().span),
        })
    }

    fn parse_trait(&mut self) -> Option<TraitDecl> {
        let start = self.cur().span;
        self.bump();
        let name = self.ident()?;
        let generics = self.parse_generics();
        let mut supertraits = Vec::new();
        if self.eat(Punct::Colon) {
            supertraits = self.parse_bounds();
        }
        let mut clauses = Clauses::default();
        loop {
            if self.at_soft("eff") && self.nth(1).is_punct(Punct::LParen) {
                clauses.eff = self.parse_eff_clause();
            } else if self.at_soft("cost") && self.nth(1).is_punct(Punct::LParen) {
                clauses.cost = self.parse_cost_clause().unwrap_or_default();
            } else {
                break;
            }
        }
        self.expect(Punct::LBrace);
        let mut items = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let istart = self.cur().span;
            self.parse_rejected_nested_item_attrs();
            if self.at_kw("type") {
                self.bump();
                let tname = match self.ident() {
                    Some(n) => n,
                    None => break,
                };
                let tgenerics = self.parse_generics();
                let default = if self.eat(Punct::Eq) {
                    Some(self.parse_type())
                } else {
                    None
                };
                self.expect(Punct::Semi);
                items.push(TraitItem::AssocType {
                    name: tname,
                    generics: tgenerics,
                    default,
                    span: istart.join(self.cur().span),
                });
                continue;
            }
            if self.at_kw("const") {
                if let Some(c) = self.parse_const() {
                    items.push(TraitItem::Const(c));
                }
                continue;
            }
            if self.at_kw("lemma") {
                if let Some(l) = self.parse_lemma() {
                    items.push(TraitItem::Lemma(l));
                }
                continue;
            }
            if self.at_kw("fn") || self.at_kw("async") || self.at_kw("unsafe") {
                let mut is_unsafe = false;
                loop {
                    if self.at_kw("async") {
                        let sp = self.cur().span;
                        self.bump();
                        self.removed_async(sp);
                    } else if self.at_kw("unsafe") {
                        is_unsafe = true;
                        self.bump();
                    } else {
                        break;
                    }
                }
                self.expect_kw("fn");
                let fname = match self.ident() {
                    Some(n) => n,
                    None => break,
                };
                let fgenerics = self.parse_generics();
                let fparams = self.parse_params();
                let fret = self.parse_ret();
                let fclauses = self.parse_clauses();
                let body = if self.at(Punct::LBrace) {
                    Some(self.parse_block())
                } else {
                    self.expect(Punct::Semi);
                    None
                };
                let _ = is_unsafe;
                items.push(TraitItem::Fn(FnSig {
                    name: fname,
                    generics: fgenerics,
                    params: fparams,
                    ret: fret,
                    clauses: fclauses,
                    body,
                    span: istart.join(self.cur().span),
                }));
                continue;
            }
            let sp = self.cur().span;
            self.error(sp, "expected a trait item");
            self.bump();
        }
        self.expect(Punct::RBrace);
        Some(TraitDecl {
            name,
            generics,
            supertraits,
            clauses,
            items,
            span: start.join(self.cur().span),
        })
    }

    fn parse_impl(&mut self) -> Option<ImplDecl> {
        let start = self.cur().span;
        self.bump();
        let generics = self.parse_generics();
        let first_start = self.cur().span;
        let first_path = self.parse_path();
        let mut trait_ref = None;
        let self_ty;
        if let Some(p) = first_path {
            // `impl Trait[Args] for T` (§3.2, `impl From[E] for T`): the
            // arguments belong to the trait when `for` follows them.
            let args = if self.at(Punct::LBracket) {
                self.parse_type_args()
            } else {
                vec![]
            };
            if self.at_kw("for") {
                self.bump();
                trait_ref = Some((p, args, first_start));
                self_ty = self.parse_type();
            } else {
                let span = first_start.join(self.cur().span);
                self_ty = Type::new(TypeKind::Path { path: p, args }, span);
            }
        } else {
            self_ty = self.parse_type();
        }
        self.expect(Punct::LBrace);
        let mut items = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let istart = self.cur().span;
            self.parse_rejected_nested_item_attrs();
            if self.at_kw("type") {
                self.bump();
                let name = match self.ident() {
                    Some(n) => n,
                    None => break,
                };
                self.expect(Punct::Eq);
                let ty = self.parse_type();
                self.expect(Punct::Semi);
                items.push(ImplItem::AssocTypeDef {
                    name,
                    ty,
                    span: istart.join(self.cur().span),
                });
                continue;
            }
            if self.at_kw("const") {
                if let Some(c) = self.parse_const() {
                    items.push(ImplItem::Const(c));
                }
                continue;
            }
            if self.at_kw("fn") || self.at_kw("async") || self.at_kw("unsafe") {
                if let Some(f) = self.parse_fn(false) {
                    items.push(ImplItem::Fn(f));
                }
                continue;
            }
            let sp = self.cur().span;
            self.error(sp, "expected an impl item");
            self.bump();
        }
        self.expect(Punct::RBrace);
        Some(ImplDecl {
            generics,
            trait_ref,
            self_ty,
            items,
            span: start.join(self.cur().span),
        })
    }

    fn parse_extern(&mut self) -> Option<ExternBlock> {
        let start = self.cur().span;
        self.bump();
        let abi = match self.cur().kind.clone() {
            TokenKind::Str(s) => {
                self.bump();
                s
            }
            _ => {
                self.error(self.cur().span, "expected ABI string (only \"C\" is legal)");
                String::new()
            }
        };
        if abi != "C" {
            self.error(start, format!("extern ABI must be \"C\", found \"{abi}\""));
        }
        self.expect(Punct::LBrace);
        let mut items = Vec::new();
        while !self.at(Punct::RBrace) && !self.at_eof() {
            let before = self.pos;
            let istart = self.cur().span;
            let attrs = self.parse_attrs();
            if !self.at_kw("fn") {
                self.error(self.cur().span, "expected `fn` in extern block");
                self.skip_to_sync();
                if self.pos == before {
                    self.bump();
                }
                continue;
            }
            self.bump();
            let name = match self.ident() {
                Some(n) => n,
                None => break,
            };
            let generics = self.parse_generics();
            let params = self.parse_params();
            let ret = self.parse_ret();
            let clauses = self.parse_clauses();
            self.expect(Punct::Semi);
            items.push(ExternFn {
                attrs,
                name,
                generics,
                params,
                ret,
                clauses,
                span: istart.join(self.cur().span),
            });
        }
        self.expect(Punct::RBrace);
        Some(ExternBlock {
            abi,
            attrs: vec![],
            items,
            span: start.join(self.cur().span),
        })
    }

    /// One grammar production inside a `surface` block: `name ::= seq (| seq (=> template)?)* ;`
    /// The caller has already confirmed `IDENT` followed by `::=`; the head
    /// ident is consumed here.
    fn parse_production(&mut self) -> Option<SyntaxRule> {
        let start = self.cur().span;
        let name = self.ident()?;
        self.expect(Punct::ColonColon);
        self.expect(Punct::Eq);
        let mut alts = Vec::new();
        loop {
            let mut atoms = Vec::new();
            while !self.at(Punct::Semi)
                && !self.at(Punct::Pipe)
                && !self.at(Punct::FatArrow)
                && !self.at_eof()
            {
                atoms.push(self.parse_syntax_atom());
            }
            let template = if self.eat(Punct::FatArrow) {
                // A production template ends at the alternative separator
                // or the production terminator, whichever comes first.
                Some(self.capture_balanced_tokens_until(true))
            } else {
                None
            };
            alts.push(SyntaxAlt { atoms, template });
            if !self.eat(Punct::Pipe) {
                break;
            }
        }
        self.expect(Punct::Semi);
        Some(SyntaxRule {
            name,
            alts,
            span: start.join(self.cur().span),
        })
    }

    fn parse_syntax_atom(&mut self) -> SyntaxAtom {
        match self.cur().kind.clone() {
            TokenKind::P(Punct::Dollar) => {
                self.bump();
                let name = match self.ident() {
                    Some(n) => n,
                    None => {
                        return SyntaxAtom::Str(String::new());
                    }
                };
                self.expect(Punct::Colon);
                let atom = self.parse_syntax_atom();
                SyntaxAtom::Named {
                    name,
                    atom: Box::new(atom),
                }
            }
            TokenKind::Str(s) => {
                self.bump();
                SyntaxAtom::Str(s)
            }
            TokenKind::P(Punct::LParen) => {
                self.bump();
                let mut alts = Vec::new();
                loop {
                    let mut seq = Vec::new();
                    while !self.at(Punct::Pipe) && !self.at(Punct::RParen) && !self.at_eof() {
                        seq.push(self.parse_syntax_atom());
                    }
                    alts.push(seq);
                    if !self.eat(Punct::Pipe) {
                        break;
                    }
                }
                self.expect(Punct::RParen);
                let repeat = if self.at(Punct::Question) {
                    self.bump();
                    Some('?')
                } else if self.at(Punct::Star) {
                    self.bump();
                    Some('*')
                } else if self.at(Punct::Plus) {
                    self.bump();
                    Some('+')
                } else {
                    None
                };
                SyntaxAtom::Group { alts, repeat }
            }
            TokenKind::Ident(_) => match self.ident() {
                Some(i) => SyntaxAtom::Ident(i),
                None => SyntaxAtom::Str(String::new()),
            },
            _ => {
                let sp = self.cur().span;
                self.error(sp, "invalid atom in surface production");
                self.bump();
                SyntaxAtom::Str(String::new())
            }
        }
    }

    fn parse_surface(&mut self) -> Option<SurfaceDecl> {
        let start = self.cur().span;
        self.bump();
        let name = self.ident()?;
        self.expect(Punct::LBrace);
        let mut context = SurfaceContext::Any;
        let mut seen_context = false;
        let mut bindings: Vec<SurfaceBinding> = Vec::new();
        let mut bound_tokens: Option<usize> = None;
        let mut pattern_rules = Vec::new();
        let mut productions = Vec::new();
        let is_word = |parser: &Parser, word: &str| matches!(&parser.cur().kind, TokenKind::Ident(n) if n == word);
        while !self.at(Punct::RBrace) && !self.at_eof() {
            // Contract clauses come first by lookahead so ordinary
            // productions and pattern rules keep their shapes.
            if is_word(self, "context")
                && matches!(self.nth(1).kind, TokenKind::Ident(_))
                && matches!(self.nth(2).kind, TokenKind::P(Punct::Semi))
            {
                let cstart = self.cur().span;
                self.bump();
                let ctx = self.ident()?;
                if seen_context {
                    self.error(cstart, "duplicate `context` clause in surface declaration");
                }
                seen_context = true;
                context = match ctx.name.as_str() {
                    "item" => SurfaceContext::Item,
                    "expr" => SurfaceContext::Expr,
                    other => {
                        self.error(
                            ctx.span,
                            format!("surface context must be `item` or `expr`, found `{other}`"),
                        );
                        SurfaceContext::Any
                    }
                };
                self.expect(Punct::Semi);
                continue;
            }
            if is_word(self, "bind") && matches!(self.nth(1).kind, TokenKind::P(Punct::Dollar)) {
                let bstart = self.cur().span;
                self.bump();
                self.expect(Punct::Dollar);
                let bname = self.ident()?;
                self.expect(Punct::Eq);
                let mode_id = self.ident()?;
                let mode = match mode_id.name.as_str() {
                    "caller" => SurfaceBindMode::Caller,
                    "def" => SurfaceBindMode::Def,
                    "export" => SurfaceBindMode::Export,
                    "fresh" => {
                        self.error(
                            mode_id.span,
                            "`fresh` binders are introduced by templates, not declared on captures",
                        );
                        SurfaceBindMode::Caller
                    }
                    other => {
                        self.error(
                            mode_id.span,
                            format!("unknown surface bind mode `{other}` (caller, def, export)"),
                        );
                        SurfaceBindMode::Caller
                    }
                };
                self.expect(Punct::Semi);
                bindings.push(SurfaceBinding {
                    name: bname,
                    mode,
                    span: bstart.join(mode_id.span),
                });
                continue;
            }
            if is_word(self, "bound")
                && matches!(&self.nth(1).kind, TokenKind::Ident(n) if n == "tokens")
            {
                let bstart = self.cur().span;
                self.bump();
                let _ = self.ident();
                self.expect(Punct::Le);
                let limit = match self.cur().kind.clone() {
                    TokenKind::Int { value, .. } if value >= 0 => {
                        self.bump();
                        Some(value as usize)
                    }
                    _ => {
                        let sp = self.cur().span;
                        self.error(sp, "expected a non-negative integer token bound");
                        None
                    }
                };
                if bound_tokens.is_some() {
                    self.error(bstart, "duplicate `bound` clause in surface declaration");
                } else {
                    bound_tokens = limit;
                }
                self.expect(Punct::Semi);
                continue;
            }
            // A production head is `IDENT ::= …`; anything else is a token
            // pattern rule. `::=` lexes as two tokens (`::` then `=`).
            let is_production = matches!(self.cur().kind, TokenKind::Ident(_))
                && matches!(self.nth(1).kind, TokenKind::P(Punct::ColonColon))
                && matches!(self.nth(2).kind, TokenKind::P(Punct::Eq));
            if is_production {
                if let Some(pr) = self.parse_production() {
                    productions.push(pr);
                }
            } else {
                let lhs = self.capture_balanced_tokens();
                self.expect(Punct::FatArrow);
                let rhs = self.capture_balanced_tokens();
                self.expect(Punct::Semi);
                pattern_rules.push(SurfacePatternRule {
                    lhs,
                    rhs,
                    span: start,
                });
            }
        }
        self.expect(Punct::RBrace);
        Some(SurfaceDecl {
            name,
            context,
            pattern_rules,
            productions,
            bindings,
            bound_tokens,
            span: start.join(self.cur().span),
        })
    }

    fn capture_balanced_tokens(&mut self) -> TokenTree {
        self.capture_balanced_tokens_until(false)
    }

    fn capture_balanced_tokens_until(&mut self, stop_at_pipe: bool) -> TokenTree {
        let start = self.cur().span;
        let mut inner = Vec::new();
        while !self.at(Punct::FatArrow)
            && !self.at(Punct::Semi)
            && !(stop_at_pipe && self.at(Punct::Pipe))
            && !self.at_eof()
        {
            if let TokenKind::P(p @ (Punct::LParen | Punct::LBracket | Punct::LBrace)) =
                self.cur().kind.clone()
            {
                let sp = self.cur().span;
                self.bump();
                let close = lattice_ast::core::delimiter_close(p);
                inner.push(self.capture_nested(sp, p, close));
                continue;
            }
            inner.push(TokenTree::Leaf(self.bump()));
        }
        TokenTree::Delimited {
            delim: Punct::LParen,
            inner,
            span: start.join(self.cur().span),
        }
    }
}

fn is_blocklike(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::If { .. }
            | ExprKind::Match { .. }
            | ExprKind::For { .. }
            | ExprKind::While { .. }
            | ExprKind::Fold { .. }
            | ExprKind::Par { .. }
            | ExprKind::Block(_)
            | ExprKind::UnsafeBlock(_)
    )
}
