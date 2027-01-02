//! `lattice-expand` — `#[cfg]`, macros, visibility, traits, capture analysis,
//! Surface → Core lowering, and the quality/policy gates (SPEC §3.2–§3.4, §8).
//!
//! Expansion is *untrusted*: everything soundness-carrying it emits is a
//! certificate that `lattice-core` re-checks (§6.1, directive 0.1(2)).

#![forbid(unsafe_code)]

pub mod alias;
pub mod bind;
pub mod capture;
pub mod cfg;
pub mod check;
pub mod cost;
pub mod derive;
pub mod derive_schema;
pub mod effects;
pub mod field_expand;
pub mod gates;
pub mod lower;
pub mod macros;
pub mod monomorphise;
pub mod name;
pub mod sew;
pub mod stdlib_link;
pub mod typeform;
pub mod types;
pub mod visibility;
pub mod walk;

pub use cfg::TargetFacts;

/// A parsed source unit (file id `0`) plus its diagnostics.
#[derive(Clone, Debug)]
pub struct File {
    pub items: Vec<lattice_ast::surface::Item>,
    pub diagnostics: Vec<lattice_ast::Diagnostic>,
}

/// Parse a single source string. Used by tests and by macro expansion, which
/// re-parses the token stream a rule produced.
pub fn parse_file(src: &str) -> File {
    let out = lattice_parser::parse_program(0, src);
    File {
        items: out.program.items,
        diagnostics: out.diagnostics,
    }
}
pub use check::{expand_module, ExpandConfig, Expansion};
