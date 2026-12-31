//! `lattice-parser` — lexer (§2.1), recursive-descent parser (§3.1) and the
//! `syntax`/`macro` token-tree machinery (§3.4).
#![forbid(unsafe_code)]

pub mod builtin_fmt;
pub mod lexer;
pub mod parser;

pub use lexer::lex;
pub use parser::{parse_expr_tokens, parse_program, parse_program_declarations, ParseOutput};
