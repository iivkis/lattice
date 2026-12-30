//! Lexer for Surface LATTICE (SPEC §2.1, §2.2).

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::span::Span;
use lattice_ast::tok::{is_reserved_keyword, Punct, Token, TokenKind};

/// What followed the digits of a decimal literal: a type suffix (`u64`), or a
/// scale suffix (`K`, `MiB`, … — `docs/design/COST-AUTO.md` §5). A scaled
/// literal carries no type suffix: its type is the type of the plain literal
/// with the same value, and the scale is already inside that value.
enum LexedSuffix {
    Type(String),
    Scale {
        name: &'static str,
        int_mult: i128,
        bytes: bool,
    },
}

impl LexedSuffix {
    fn len(&self) -> usize {
        match self {
            LexedSuffix::Type(s) => s.len(),
            LexedSuffix::Scale { name, .. } => name.len(),
        }
    }
}

/// Scale suffixes, longest first so `KiB` wins over `K`. `K`/`M`/`G` are powers
/// of 1000 on integers and floats; the byte units are integers only (`KB`/
/// `MB`/`GB` decimal, `KiB`/`MiB`/`GiB` binary). Case is fixed — one canonical
/// spelling.
const SCALE_SUFFIXES: &[(&str, i128, bool)] = &[
    ("KiB", 1 << 10, true),
    ("MiB", 1 << 20, true),
    ("GiB", 1 << 30, true),
    ("KB", 1_000, true),
    ("MB", 1_000_000, true),
    ("GB", 1_000_000_000, true),
    ("K", 1_000, false),
    ("M", 1_000_000, false),
    ("G", 1_000_000_000, false),
];

/// Lex `src` into tokens. The final token is always `Eof`.
/// Lexical errors are collected; a maximal prefix is still tokenised so that the
/// parser can report further structural problems.
pub fn lex(src: &str) -> (Vec<Token>, Vec<Diagnostic>) {
    let mut lx = Lexer {
        src: src.as_bytes(),
        text: src,
        pos: 0,
        toks: Vec::new(),
        diags: Vec::new(),
    };
    lx.run();
    (lx.toks, lx.diags)
}

struct Lexer<'a> {
    src: &'a [u8],
    text: &'a str,
    pos: usize,
    toks: Vec<Token>,
    diags: Vec<Diagnostic>,
}

impl<'a> Lexer<'a> {
    fn run(&mut self) {
        loop {
            self.skip_trivia();
            if self.pos >= self.src.len() {
                let sp = Span::new(self.src.len() as u32, self.src.len() as u32);
                self.toks.push(Token::eof(sp));
                return;
            }
            let start = self.pos;
            let c = self.peek_char();
            match c {
                c if is_ident_start(c) => self.lex_ident(),
                '0'..='9' => self.lex_number(),
                '"' => self.lex_string(false, 0),
                '\'' => self.lex_quote(),
                '#' => self.lex_hash(),
                _ => self.lex_punct(start),
            }
        }
    }

    fn skip_trivia(&mut self) {
        loop {
            while self.pos < self.src.len() {
                let c = self.peek_char();
                if c.is_whitespace() {
                    self.pos += c.len_utf8();
                } else {
                    break;
                }
            }
            if self.pos + 1 < self.src.len()
                && self.src[self.pos] == b'/'
                && self.src[self.pos + 1] == b'/'
            {
                while self.pos < self.src.len() && self.src[self.pos] != b'\n' {
                    self.pos += 1;
                }
                continue;
            }
            break;
        }
    }

    fn peek_char(&self) -> char {
        self.text[self.pos..].chars().next().unwrap_or('\0')
    }

    fn peek_at(&self, byte_off: usize) -> Option<char> {
        self.text.get(self.pos + byte_off..)?.chars().next()
    }

    fn push(&mut self, kind: TokenKind, start: usize) {
        self.toks
            .push(Token::new(kind, Span::new(start as u32, self.pos as u32)));
    }

    fn push_alias(&mut self, kind: TokenKind, start: usize) {
        let mut t = Token::new(kind, Span::new(start as u32, self.pos as u32));
        t.unicode_alias = true;
        self.toks.push(t);
    }

    fn err(&mut self, span: Span, msg: impl Into<String>, sub: Option<&'static str>) {
        let mut d = Diagnostic::new(ErrorCode::Lex, span, msg);
        if let Some(s) = sub {
            d = d.with_subcode(s);
        }
        self.diags.push(d);
    }

    fn lex_ident(&mut self) {
        let start = self.pos;
        while self.pos < self.src.len() {
            let c = self.peek_char();
            if is_ident_continue(c) {
                self.pos += c.len_utf8();
            } else {
                break;
            }
        }
        let word = &self.text[start..self.pos];
        let sp = Span::new(start as u32, self.pos as u32);
        if is_reserved_keyword(word) {
            self.err(
                sp,
                format!("`{word}` is reserved and has no production (SPEC §2.2)"),
                None,
            );
            self.push(TokenKind::Ident(word.to_string()), start);
            return;
        }
        match word {
            // built-in punctuation-like words are normal identifiers; hard keywords:
            w if lattice_ast::tok::is_hard_keyword(w) => {
                // `true`/`false` lex as bool literals
                if w == "true" || w == "false" {
                    self.push(TokenKind::Bool(w == "true"), start);
                    return;
                }
                let kw: &'static str = lattice_ast::tok::HARD_KEYWORDS
                    .iter()
                    .find(|k| **k == w)
                    .copied()
                    .unwrap_or("fn");
                self.push(TokenKind::Kw(kw), start);
            }
            "b" if self.pos < self.src.len() && self.src[self.pos] == b'"' => {
                self.lex_string(true, 1);
            }
            // §2: `r"…"` and `r#"…"#` — a raw string, only when the opener is
            // complete; `r#ident` never reaches here (no quote after the hashes).
            "r" if self.raw_hashes().is_some() => {
                let n = self.raw_hashes().unwrap_or(0);
                self.lex_raw_string(n, 1);
            }
            _ => self.push(TokenKind::Ident(word.to_string()), start),
        }
    }

    fn lex_number(&mut self) {
        let start = self.pos;
        let mut is_float = false;
        if self.peek_char() == '0' && matches!(self.peek_at(1), Some('x') | Some('X')) {
            self.pos += 2;
            let digits_start = self.pos;
            while self.pos < self.src.len() {
                let c = self.peek_char();
                if c.is_ascii_hexdigit() || c == '_' {
                    self.pos += 1;
                } else {
                    break;
                }
            }
            let raw: String = self.text[digits_start..self.pos].replace('_', "");
            if raw.is_empty() {
                self.err(
                    Span::new(start as u32, self.pos as u32),
                    "empty hexadecimal literal",
                    None,
                );
                self.push(
                    TokenKind::Int {
                        value: 0,
                        suffix: None,
                        text: "0x".into(),
                    },
                    start,
                );
                return;
            }
            let value = i128::from_str_radix(&raw, 16).unwrap_or_else(|_| {
                self.err(
                    Span::new(start as u32, self.pos as u32),
                    "hexadecimal literal out of range",
                    Some("INT_LIT_RANGE"),
                );
                0
            });
            let suffix = self.lex_suffix();
            self.push(
                TokenKind::Int {
                    value,
                    suffix,
                    text: self.text[start..self.pos].to_string(),
                },
                start,
            );
            return;
        }
        while self.pos < self.src.len() {
            let c = self.peek_char();
            if c.is_ascii_digit() || c == '_' {
                self.pos += 1;
            } else {
                break;
            }
        }
        // fractional part
        if self.pos < self.src.len() && self.src[self.pos] == b'.' {
            let next = self.peek_at(1);
            let is_range = next == Some('.');
            match next {
                Some(d) if d.is_ascii_digit() => {
                    is_float = true;
                    self.pos += 1;
                    while self.pos < self.src.len() {
                        let c = self.peek_char();
                        if c.is_ascii_digit() || c == '_' {
                            self.pos += 1;
                        } else {
                            break;
                        }
                    }
                }
                Some(d) if d.is_ascii_alphabetic() || d == '_' => {
                    // `1.to_string()`-like forms are not part of Surface; `1.` is a
                    // malformed float (§2.1).
                    self.err(
                        Span::new(start as u32, self.pos as u32 + 1),
                        "malformed float literal: digits followed by `.` must be followed by a digit",
                        Some("LEX_FLOAT_FORM"),
                    );
                    is_float = true;
                    self.pos += 1;
                }
                _ if !is_range => {
                    // trailing dot at end of number: `1.`
                    let after = self.pos + 1;
                    let at_end = after >= self.src.len();
                    let boundary = at_end
                        || self.text[after..]
                            .chars()
                            .next()
                            .map(|c| c.is_whitespace() || matches!(c, ')' | ']' | '}' | ',' | ';'))
                            .unwrap_or(true);
                    if boundary {
                        self.err(
                            Span::new(start as u32, self.pos as u32 + 1),
                            "malformed float literal `1.`",
                            Some("LEX_FLOAT_FORM"),
                        );
                        is_float = true;
                        self.pos += 1;
                    }
                }
                _ => {}
            }
        }
        // exponent
        if matches!(self.peek_char(), 'e' | 'E') {
            let save = self.pos;
            let mut p = self.pos + 1;
            if matches!(self.text[p..].chars().next(), Some('+') | Some('-')) {
                p += 1;
            }
            let exp_digits = self.text[p..]
                .chars()
                .take_while(|c| c.is_ascii_digit())
                .count();
            if exp_digits > 0 {
                is_float = true;
                self.pos = p + exp_digits;
            } else {
                self.pos = save;
            }
        }
        let suffix = self.lex_number_suffix();
        let raw: String = self.text
            [start..self.pos - suffix.as_ref().map(|s| s.len()).unwrap_or(0)]
            .chars()
            .filter(|c| *c != '_')
            .collect();
        // Scaling happens here, before the downstream range checks ever see
        // the value: `1K` *is* `1000`, typed and checked exactly like it
        // (`docs/design/COST-AUTO.md` §5).
        if is_float {
            let mut value = raw.parse::<f64>().unwrap_or_else(|_| {
                self.err(
                    Span::new(start as u32, self.pos as u32),
                    "float literal out of range",
                    Some("FLOAT_LIT_RANGE"),
                );
                f64::INFINITY
            });
            let mut type_suffix = None;
            match &suffix {
                Some(LexedSuffix::Type(s)) => type_suffix = Some(s.clone()),
                Some(LexedSuffix::Scale {
                    name,
                    int_mult,
                    bytes,
                }) => {
                    if *bytes {
                        // Written out rather than via `err` so the subcode
                        // sweep sees the literal at a `.with_subcode(` site
                        // (`crates/lattice-cli/tests/subcodes.rs`).
                        self.diags.push(
                            Diagnostic::new(
                                ErrorCode::Lex,
                                Span::new(start as u32, self.pos as u32),
                                format!("byte suffix `{name}` is only allowed on integer literals"),
                            )
                            .with_subcode("LEX_SCALE_KIND"),
                        );
                    } else {
                        value *= *int_mult as f64;
                    }
                }
                None => {}
            }
            if value.is_infinite() {
                self.err(
                    Span::new(start as u32, self.pos as u32),
                    "float literal is not representable as f64",
                    Some("FLOAT_LIT_RANGE"),
                );
            }
            self.push(
                TokenKind::Float {
                    value,
                    suffix: type_suffix,
                    text: self.text[start..self.pos].to_string(),
                },
                start,
            );
        } else {
            let mut value = raw.parse::<i128>().unwrap_or_else(|_| {
                self.err(
                    Span::new(start as u32, self.pos as u32),
                    "integer literal out of range",
                    Some("INT_LIT_RANGE"),
                );
                0
            });
            let mut type_suffix = None;
            match &suffix {
                Some(LexedSuffix::Type(s)) => type_suffix = Some(s.clone()),
                Some(LexedSuffix::Scale { name, int_mult, .. }) => {
                    match value.checked_mul(*int_mult) {
                        Some(v) => value = v,
                        None => {
                            self.err(
                                Span::new(start as u32, self.pos as u32),
                                format!(
                                    "integer literal is out of range after applying \
                                     scale suffix `{name}`"
                                ),
                                Some("INT_LIT_RANGE"),
                            );
                            value = 0;
                        }
                    }
                }
                None => {}
            }
            self.push(
                TokenKind::Int {
                    value,
                    suffix: type_suffix,
                    text: self.text[start..self.pos].to_string(),
                },
                start,
            );
        }
    }

    fn lex_suffix(&mut self) -> Option<String> {
        let start = self.pos;
        for suf in [
            "bf16", "f16", "f32", "f64", "u64", "u32", "u16", "u8", "i64", "i32", "i16", "i8",
        ] {
            if self.text[self.pos..].starts_with(suf) {
                let after = self.text[self.pos + suf.len()..].chars().next();
                if after.map(|c| !is_ident_continue(c)).unwrap_or(true) {
                    self.pos += suf.len();
                    return Some(self.text[start..self.pos].to_string());
                }
            }
        }
        None
    }

    /// The suffix of a *decimal* literal: a scale (`1K`, `4KiB`) or a type
    /// (`3u8`), never both — `5Ki64` is not one literal, it is `5` followed by
    /// the identifier `Ki64`, and the parser refuses the pair. Hexadecimal
    /// literals keep type suffixes only (`0x1KB` would be ambiguous: `B` is a
    /// hex digit), so the hex branch calls `lex_suffix` directly.
    fn lex_number_suffix(&mut self) -> Option<LexedSuffix> {
        for &(name, int_mult, bytes) in SCALE_SUFFIXES {
            if self.text[self.pos..].starts_with(name) {
                let after = self.text[self.pos + name.len()..].chars().next();
                if after.map(|c| !is_ident_continue(c)).unwrap_or(true) {
                    self.pos += name.len();
                    return Some(LexedSuffix::Scale {
                        name,
                        int_mult,
                        bytes,
                    });
                }
            }
        }
        self.lex_suffix().map(LexedSuffix::Type)
    }

    fn lex_quote(&mut self) {
        let start = self.pos;
        // char literal forms: 'x' | '\n' | '\u{1F600}'
        let after = self.peek_at(1);
        let is_char = match after {
            None => false,
            Some('\\') => true,
            Some(c) => {
                let width = c.len_utf8();
                self.peek_at(1 + width) == Some('\'')
            }
        };
        if is_char {
            self.pos += 1;
            let ch = if self.peek_char() == '\\' {
                self.pos += 1;
                match self.lex_escape() {
                    Some(c) => c,
                    None => {
                        self.err(
                            Span::new(start as u32, self.pos as u32),
                            "invalid escape in char literal",
                            None,
                        );
                        '?'
                    }
                }
            } else {
                let c = self.peek_char();
                self.pos += c.len_utf8();
                c
            };
            if self.peek_char() == '\'' {
                self.pos += 1;
                self.push(TokenKind::Char(ch), start);
            } else {
                self.err(
                    Span::new(start as u32, self.pos as u32),
                    "unterminated char literal",
                    None,
                );
                self.push(TokenKind::Char(ch), start);
            }
            return;
        }
        // lifetime
        self.pos += 1;
        let id_start = self.pos;
        while self.pos < self.src.len() {
            let c = self.peek_char();
            if is_ident_continue(c) {
                self.pos += c.len_utf8();
            } else {
                break;
            }
        }
        if self.pos == id_start {
            self.err(
                Span::new(start as u32, self.pos as u32),
                "expected lifetime or char literal",
                None,
            );
            return;
        }
        let name = self.text[id_start..self.pos].to_string();
        self.push(TokenKind::Lifetime(name), start);
    }

    fn lex_escape(&mut self) -> Option<char> {
        let c = self.peek_char();
        self.pos += c.len_utf8();
        Some(match c {
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            '0' => '\0',
            '\\' => '\\',
            '\'' => '\'',
            '"' => '"',
            'a' => '\x07',
            'b' => '\x08',
            'f' => '\x0c',
            'v' => '\x0b',
            'x' => {
                let mut v = 0u32;
                for _ in 0..2 {
                    let d = self.peek_char().to_digit(16)?;
                    v = v * 16 + d;
                    self.pos += 1;
                }
                char::from_u32(v)?
            }
            'u' => {
                if self.peek_char() != '{' {
                    return None;
                }
                self.pos += 1;
                let mut v = 0u32;
                while self.peek_char() != '}' {
                    let d = self.peek_char().to_digit(16)?;
                    v = v * 16 + d;
                    self.pos += 1;
                    if v > 0x10FFFF {
                        return None;
                    }
                }
                self.pos += 1;
                char::from_u32(v)?
            }
            other => other,
        })
    }

    /// Number of `#` after an `r` if a `"` follows them, else `None`.
    fn raw_hashes(&self) -> Option<usize> {
        let mut i = self.pos;
        let mut n = 0;
        while i < self.src.len() && self.src[i] == b'#' {
            n += 1;
            i += 1;
        }
        (i < self.src.len() && self.src[i] == b'"').then_some(n)
    }

    /// Does the closing `"` at `self.pos` carry the opener's `hashes` count?
    fn closes_raw(&self, hashes: usize) -> bool {
        self.src.len() > self.pos + hashes
            && self.src[self.pos + 1..=self.pos + hashes]
                .iter()
                .all(|&b| b == b'#')
    }

    /// A raw string body is verbatim: no escapes, newlines allowed, and the
    /// terminator must match the opener's hash count (§2). Type `&'static str`.
    fn lex_raw_string(&mut self, hashes: usize, prefix_len: usize) {
        let start = self.pos - prefix_len;
        self.pos += hashes + 1; // over the hashes and the opening quote
        let body_start = self.pos;
        loop {
            if self.pos >= self.src.len() {
                self.err(
                    Span::new(start as u32, self.pos as u32),
                    "unterminated raw string literal",
                    None,
                );
                self.push(TokenKind::Str(String::new()), start);
                return;
            }
            if self.src[self.pos] == b'"' && self.closes_raw(hashes) {
                let body = self.text[body_start..self.pos].to_string();
                self.pos += 1 + hashes;
                self.push(TokenKind::Str(body), start);
                return;
            }
            self.pos += self.peek_char().len_utf8();
        }
    }

    fn lex_string(&mut self, is_bytes: bool, prefix_len: usize) {
        let start = self.pos - prefix_len;
        // self.pos points at the opening quote
        debug_assert_eq!(self.src[self.pos], b'"');
        self.pos += 1;
        let mut out = String::new();
        let mut bytes: Vec<u8> = Vec::new();
        loop {
            if self.pos >= self.src.len() {
                self.err(
                    Span::new(start as u32, self.pos as u32),
                    "unterminated string literal",
                    None,
                );
                break;
            }
            let c = self.peek_char();
            if c == '"' {
                self.pos += 1;
                break;
            }
            if c == '\\' {
                self.pos += 1;
                match self.lex_escape() {
                    Some(ch) => {
                        out.push(ch);
                        let mut buf = [0u8; 4];
                        bytes.extend_from_slice(ch.encode_utf8(&mut buf).as_bytes());
                    }
                    None => {
                        self.err(
                            Span::new(start as u32, self.pos as u32),
                            "invalid escape sequence",
                            None,
                        );
                    }
                }
                continue;
            }
            self.pos += c.len_utf8();
            out.push(c);
            let mut buf = [0u8; 4];
            bytes.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
        }
        if is_bytes {
            self.push(TokenKind::ByteStr(bytes), start);
        } else {
            self.push(TokenKind::Str(out), start);
        }
    }

    fn lex_hash(&mut self) {
        let start = self.pos;
        self.pos += 1;
        if self.pos < self.src.len() && self.src[self.pos] == b'[' {
            self.push(TokenKind::P(Punct::Hash), start);
            return;
        }
        if self.pos < self.src.len() && self.src[self.pos] == b'"' {
            // `#"…"` tags are abolished in Surface (§2.1)
            self.err(
                Span::new(start as u32, start as u32 + 1),
                "`#\"…\"` tags are abolished in Surface; use `#<hash>` or `#ident`",
                None,
            );
            self.lex_string(false, 0);
            return;
        }
        let hex_start = self.pos;
        let mut n = 0;
        while self.pos < self.src.len() && self.src[self.pos].is_ascii_hexdigit() {
            self.pos += 1;
            n += 1;
        }
        if n == 64 {
            let hex = self.text[hex_start..self.pos].to_ascii_lowercase();
            self.push(TokenKind::HashLit(hex), start);
            return;
        }
        // hash-ident
        self.pos = hex_start;
        if self.pos < self.src.len() && is_ident_start(self.peek_char()) {
            while self.pos < self.src.len() && is_ident_continue(self.peek_char()) {
                let c = self.peek_char();
                self.pos += c.len_utf8();
            }
            let name = self.text[hex_start..self.pos].to_string();
            self.push(TokenKind::HashIdent(name), start);
            return;
        }
        self.err(
            Span::new(start as u32, self.pos as u32),
            "`#` must introduce a 64-hex-digit hash or an identifier",
            None,
        );
    }

    fn lex_punct(&mut self, start: usize) {
        // Longest match first.
        const TABLE: &[(&str, Punct)] = &[
            ("..=", Punct::DotDotEq),
            ("::", Punct::ColonColon),
            ("==", Punct::EqEq),
            ("!=", Punct::NotEq),
            ("<=", Punct::Le),
            (">=", Punct::Ge),
            ("&&", Punct::AndAnd),
            ("||", Punct::OrOr),
            ("<<", Punct::Shl),
            (">>", Punct::Shr),
            ("=>", Punct::FatArrow),
            ("->", Punct::Arrow),
            ("<->", Punct::LArrow),
            ("<-", Punct::LArrow),
            ("..", Punct::DotDot),
        ];
        for (s, p) in TABLE {
            if self.text[self.pos..].starts_with(s) {
                self.pos += s.len();
                self.push(TokenKind::P(*p), start);
                return;
            }
        }
        let c = self.peek_char();
        self.pos += c.len_utf8();
        let single = match c {
            '+' => Some(Punct::Plus),
            '-' => Some(Punct::Minus),
            '*' => Some(Punct::Star),
            '/' => Some(Punct::Slash),
            '%' => Some(Punct::Percent),
            '<' => Some(Punct::Lt),
            '>' => Some(Punct::Gt),
            '!' => Some(Punct::Bang),
            '&' => Some(Punct::Amp),
            '|' => Some(Punct::Pipe),
            '^' => Some(Punct::Caret),
            '=' => Some(Punct::Eq),
            '?' => Some(Punct::Question),
            '@' => Some(Punct::At),
            '$' => Some(Punct::Dollar),
            '(' => Some(Punct::LParen),
            ')' => Some(Punct::RParen),
            '[' => Some(Punct::LBracket),
            ']' => Some(Punct::RBracket),
            '{' => Some(Punct::LBrace),
            '}' => Some(Punct::RBrace),
            ',' => Some(Punct::Comma),
            ';' => Some(Punct::Semi),
            ':' => Some(Punct::Colon),
            '.' => Some(Punct::Dot),
            '_' => Some(Punct::Underscore),
            _ => None,
        };
        if let Some(p) = single {
            self.push(TokenKind::P(p), start);
            return;
        }
        // Unicode aliases (§2.1): accepted only in contract expressions, flagged.
        let alias = match c {
            '\u{2264}' => Some(Punct::Le),
            '\u{2265}' => Some(Punct::Ge),
            '\u{2227}' => Some(Punct::AndAnd),
            '\u{2228}' => Some(Punct::OrOr),
            '\u{00ac}' => Some(Punct::Bang),
            '\u{2208}' => Some(Punct::EqEq), // membership handled by the contract checker
            '\u{2209}' => Some(Punct::NotEq),
            '\u{2286}' => Some(Punct::Le),
            '\u{222a}' => Some(Punct::Pipe),
            '\u{2205}' => Some(Punct::Underscore),
            '\u{2200}' => Some(Punct::Underscore),
            '\u{2203}' => Some(Punct::Underscore),
            _ => None,
        };
        if let Some(p) = alias {
            self.push_alias(TokenKind::P(p), start);
            return;
        }
        if c == '.' && self.peek_char().is_ascii_digit() {
            self.err(
                Span::new(start as u32, self.pos as u32 + 1),
                "malformed float literal `.5`: Surface requires a leading digit",
                Some("LEX_FLOAT_FORM"),
            );
        } else {
            self.err(
                Span::new(start as u32, self.pos as u32),
                format!("unexpected character `{c}`"),
                None,
            );
        }
    }
}

pub fn is_ident_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

pub fn is_ident_continue(c: char) -> bool {
    c == '_' || c.is_alphanumeric()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn kinds(src: &str) -> Vec<TokenKind> {
        let (toks, diags) = lex(src);
        assert!(diags.is_empty(), "unexpected diagnostics: {:?}", diags);
        toks.into_iter().map(|t| t.kind).collect()
    }

    #[test]
    fn keywords_and_idents() {
        let k = kinds("fn main() { let x = 1; }");
        assert!(matches!(k[0], TokenKind::Kw("fn")));
        assert!(matches!(&k[1], TokenKind::Ident(s) if s == "main"));
        assert!(matches!(&k[5], TokenKind::Ident(s) if s == "let"));
    }

    #[test]
    fn numbers() {
        let k = kinds("1 0xff 1_000 1.5 1e3 2.5e-2 3u8 4.0f32 0b101");
        assert!(matches!(k[0], TokenKind::Int { value: 1, .. }));
        assert!(matches!(k[1], TokenKind::Int { value: 255, .. }));
        assert!(matches!(k[2], TokenKind::Int { value: 1000, .. }));
        assert!(matches!(k[3], TokenKind::Float { value, .. } if value == 1.5));
        assert!(matches!(k[4], TokenKind::Float { value, .. } if value == 1000.0));
        assert!(matches!(k[5], TokenKind::Float { value, .. } if (value - 0.025).abs() < 1e-12));
        assert!(matches!(&k[6], TokenKind::Int { suffix: Some(s), .. } if s == "u8"));
        assert!(matches!(&k[7], TokenKind::Float { suffix: Some(s), .. } if s == "f32"));
        // 0b101 is two tokens: `0` and ident `b101`
        assert!(matches!(k[8], TokenKind::Int { value: 0, .. }));
    }

    #[test]
    fn scaled_numbers() {
        // `docs/design/COST-AUTO.md` §5: the value is scaled in the lexer, so a
        // suffixed literal and the plain literal are the same token value, and
        // a scaled literal carries no type suffix.
        let k = kinds("1K 2M 3G 1KB 1MB 1GB 1KiB 1MiB 1GiB 2.5M 1_000K 0K");
        let ints: Vec<i128> = k
            .iter()
            .filter_map(|t| match t {
                TokenKind::Int { value, suffix, .. } => {
                    assert!(suffix.is_none(), "scaled literals carry no type suffix");
                    Some(*value)
                }
                _ => None,
            })
            .collect();
        assert_eq!(
            ints,
            vec![
                1_000,
                2_000_000,
                3_000_000_000,
                1_000,
                1_000_000,
                1_000_000_000,
                1024,
                1 << 20,
                1 << 30,
                1_000_000,
                0,
            ]
        );
        assert!(matches!(&k[9], TokenKind::Float { value, suffix, .. }
            if *value == 2_500_000.0 && suffix.is_none()));
    }

    #[test]
    fn a_byte_suffix_on_a_float_is_refused() {
        let (_t, d) = lex("1.5MiB");
        assert_eq!(d.len(), 1, "{d:?}");
        assert_eq!(d[0].subcode, Some("LEX_SCALE_KIND"));
    }

    #[test]
    fn a_scale_suffix_does_not_combine_with_a_type_suffix() {
        // `5Ki64` is not one literal: the scale candidate fails its boundary
        // check (`i` continues the identifier), so this is `5` and `Ki64`,
        // which the parser refuses as two adjacent primaries.
        let (toks, diags) = lex("5Ki64");
        assert!(diags.is_empty(), "{diags:?}");
        assert!(matches!(&toks[0].kind, TokenKind::Int { value: 5, .. }));
        assert!(matches!(&toks[1].kind, TokenKind::Ident(s) if s == "Ki64"));
    }

    #[test]
    fn a_scaled_overflow_is_the_range_error_on_the_scaled_value() {
        // i128::MAX fits the digits; multiplying by K does not fit i128.
        let (_t, d) = lex("170141183460469231731687303715884105727K");
        assert!(
            d.iter().any(|x| x.subcode == Some("INT_LIT_RANGE")),
            "{d:?}"
        );
    }

    #[test]
    fn char_and_lifetime() {
        let k = kinds("'a' 'static '\\n' 'x");
        assert!(matches!(k[0], TokenKind::Char('a')));
        assert!(matches!(&k[1], TokenKind::Lifetime(s) if s == "static"));
        assert!(matches!(k[2], TokenKind::Char('\n')));
        assert!(matches!(&k[3], TokenKind::Lifetime(s) if s == "x"));
    }

    #[test]
    fn raw_strings_are_verbatim() {
        let k = kinds("r\"a\\nb\" r#\"x\"y\"# r##\"\"#\"##");
        assert!(matches!(&k[0], TokenKind::Str(s) if s == "a\\nb"), "{k:?}");
        assert!(matches!(&k[1], TokenKind::Str(s) if s == "x\"y"), "{k:?}");
        assert!(matches!(&k[2], TokenKind::Str(s) if s == "\"#"), "{k:?}");
    }

    #[test]
    fn an_unterminated_raw_string_is_an_error() {
        let (_, diags) = lex("r#\"abc\"");
        assert!(
            !diags.is_empty(),
            "unterminated raw string must be reported"
        );
    }

    #[test]
    fn hash_forms() {
        let h = "a".repeat(64);
        let k = kinds(&format!("#{h} #tag"));
        assert!(matches!(k[0], TokenKind::HashLit(_)));
        assert!(matches!(&k[1], TokenKind::HashIdent(s) if s == "tag"));
    }

    #[test]
    fn operators() {
        let k = kinds("-> <- => .. ..= == != <= >= && || << >> ::");
        assert!(matches!(k[0], TokenKind::P(Punct::Arrow)));
        assert!(matches!(k[1], TokenKind::P(Punct::LArrow)));
        assert!(matches!(k[3], TokenKind::P(Punct::DotDot)));
        assert!(matches!(k[4], TokenKind::P(Punct::DotDotEq)));
    }

    #[test]
    fn contract_iff_operator_is_single_token() {
        let k = kinds("a <-> b");
        assert!(matches!(k[1], TokenKind::P(Punct::LArrow)), "{k:?}");
        assert!(matches!(k[2], TokenKind::Ident(_)), "{k:?}");
    }

    #[test]
    fn malformed_floats_are_rejected() {
        let (_t, d) = lex("1.");
        assert_eq!(d.len(), 1);
        assert_eq!(d[0].subcode, Some("LEX_FLOAT_FORM"));
        let (_t, d) = lex("0.5");
        assert!(d.is_empty());
    }

    #[test]
    fn reserved_words_rejected() {
        let (_t, d) = lex("loop");
        assert_eq!(d[0].code, ErrorCode::Lex);
    }

    #[test]
    fn unicode_alias_flagged() {
        let (t, _d) = lex("a \u{2264} b");
        assert!(t[1].unicode_alias);
    }

    #[test]
    fn strings_and_bytes() {
        let k = kinds(r#""hi\n" b"raw" 'x'"#);
        assert!(matches!(&k[0], TokenKind::Str(s) if s == "hi\n"));
        assert!(matches!(&k[1], TokenKind::ByteStr(b) if b == b"raw"));
    }
}
