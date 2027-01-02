//! Tokens and the lexical vocabulary (SPEC §2.1, §2.2).

use crate::span::Span;
use std::fmt;

/// Canonical ASCII punctuation set (§2.1). Unicode aliases only survive as
/// `Token::unicode_alias` markers and are rejected outside contract expressions.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Punct {
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    EqEq,
    NotEq,
    Lt,
    Le,
    Gt,
    Ge,
    AndAnd,
    OrOr,
    Bang,
    Amp,
    Pipe,
    Caret,
    Shl,
    Shr,
    Eq,
    FatArrow,
    Arrow,
    LArrow,
    ColonColon,
    DotDot,
    DotDotEq,
    Question,
    At,
    Hash,
    Dollar,
    LParen,
    RParen,
    LBracket,
    RBracket,
    LBrace,
    RBrace,
    Comma,
    Semi,
    Colon,
    Dot,
    Underscore,
}

impl Punct {
    pub fn as_str(self) -> &'static str {
        use Punct::*;
        match self {
            Plus => "+",
            Minus => "-",
            Star => "*",
            Slash => "/",
            Percent => "%",
            EqEq => "==",
            NotEq => "!=",
            Lt => "<",
            Le => "<=",
            Gt => ">",
            Ge => ">=",
            AndAnd => "&&",
            OrOr => "||",
            Bang => "!",
            Amp => "&",
            Pipe => "|",
            Caret => "^",
            Shl => "<<",
            Shr => ">>",
            Eq => "=",
            FatArrow => "=>",
            Arrow => "->",
            LArrow => "<-",
            ColonColon => "::",
            DotDot => "..",
            DotDotEq => "..=",
            Question => "?",
            At => "@",
            Hash => "#",
            Dollar => "$",
            LParen => "(",
            RParen => ")",
            LBracket => "[",
            RBracket => "]",
            LBrace => "{",
            RBrace => "}",
            Comma => ",",
            Semi => ";",
            Colon => ":",
            Dot => ".",
            Underscore => "_",
        }
    }
}

/// Hard keywords of §2.2. Soft keywords (`requires`, `ensures`, …) are lexed as
/// identifiers and recognised contextually by the parser.
pub const HARD_KEYWORDS: &[&str] = &[
    "fn", "async", "trait", "impl", "type", "const", "struct", "enum", "mod", "use", "pub",
    "crate", "extern", "unsafe", "stream", "chor", "lemma", "macro", "syntax", "match", "if",
    "else", "for", "while", "fold", "par", "return", "break", "continue", "next", "done", "yield",
    "stop", "move", "await", "true", "false", "char", "bool", "str",
];

/// Reserved words with no production (§2.2).
pub const RESERVED_KEYWORDS: &[&str] = &["loop", "dyn", "gen"];

/// Soft keywords: contextual only (§2.1).
/// `field` and `step` are soft too (`docs/SIMULATION.md` §4.1, §4.3):
/// `step` is the established name of a stream step function, and `field`
/// is a field name in half the structs ever written, so both are
/// recognised contextually by the parser, never reserved.
pub const SOFT_KEYWORDS: &[&str] = &[
    "field",
    "step",
    "requires",
    "ensures",
    "eff",
    "cost",
    "state",
    "inv",
    "meas",
    "init",
    "by",
    "with",
    "cap",
    "as",
    "in",
    "where",
    "ref",
    "own",
    "forall",
    "exists",
    "opaque",
    "let",
    "assert",
    "send_tag",
    "send",
    "try",
    "alloc",
    "try_alloc",
    "within",
    "or",
    "and",
];

pub fn is_hard_keyword(s: &str) -> bool {
    HARD_KEYWORDS.contains(&s)
}

pub fn is_reserved_keyword(s: &str) -> bool {
    RESERVED_KEYWORDS.contains(&s)
}

#[derive(Clone, Debug, PartialEq)]
pub enum TokenKind {
    Eof,
    Ident(String),
    /// A hard keyword; the payload is the canonical spelling.
    Kw(&'static str),
    /// `'a`, `'static` (type position only).
    Lifetime(String),
    Int {
        value: i128,
        suffix: Option<String>,
        text: String,
    },
    Bool(bool),
    Float {
        value: f64,
        suffix: Option<String>,
        text: String,
    },
    Str(String),
    ByteStr(Vec<u8>),
    Char(char),
    /// `#<64 hex>`
    HashLit(String),
    /// `#ident`
    HashIdent(String),
    P(Punct),
}

impl TokenKind {
    pub fn describe(&self) -> String {
        match self {
            TokenKind::Eof => "end of file".into(),
            TokenKind::Ident(s) => format!("identifier `{s}`"),
            TokenKind::Kw(s) => format!("keyword `{s}`"),
            TokenKind::Lifetime(s) => format!("lifetime `'{s}`"),
            TokenKind::Int { text, .. } => format!("integer literal `{text}`"),
            TokenKind::Bool(b) => format!("boolean literal `{b}`"),
            TokenKind::Float { text, .. } => format!("float literal `{text}`"),
            TokenKind::Str(s) => format!("string literal {:?}", s),
            TokenKind::ByteStr(_) => "byte string literal".into(),
            TokenKind::Char(c) => format!("char literal {:?}", c),
            TokenKind::HashLit(h) => format!("hash literal `#{h}`"),
            TokenKind::HashIdent(h) => format!("hash identifier `#{h}`"),
            TokenKind::P(p) => format!("`{}`", p.as_str()),
        }
    }
}

#[derive(Clone, Debug, PartialEq)]
pub struct Token {
    pub kind: TokenKind,
    pub span: Span,
    /// True when the token was spelled with a Unicode alias (§2.1). Such tokens
    /// are only legal inside contract expressions.
    pub unicode_alias: bool,
}

impl Token {
    pub fn new(kind: TokenKind, span: Span) -> Token {
        Token {
            kind,
            span,
            unicode_alias: false,
        }
    }

    pub fn eof(span: Span) -> Token {
        Token::new(TokenKind::Eof, span)
    }

    pub fn is_punct(&self, p: Punct) -> bool {
        matches!(&self.kind, TokenKind::P(p2) if *p2 == p)
    }

    pub fn is_kw(&self, k: &str) -> bool {
        matches!(&self.kind, TokenKind::Kw(k2) if *k2 == k)
    }

    pub fn ident(&self) -> Option<&str> {
        match &self.kind {
            TokenKind::Ident(s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Contextual soft keyword / identifier match.
    pub fn is_soft(&self, k: &str) -> bool {
        matches!(&self.kind, TokenKind::Ident(s) if s == k)
    }
}

impl fmt::Display for Token {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.kind.describe())
    }
}
