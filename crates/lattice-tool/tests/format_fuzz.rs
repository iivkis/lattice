//! D-128 T0.5 / D-127 invariant, generated instead of written by hand.
//!
//! D-127 was found after a human noticed the formatter could change a program.
//! The invariant it protects is mechanical, so it is checked here on generated
//! input rather than on a list of cases someone remembered:
//!
//! 1. **Token preservation** — formatting a source that lexes cleanly yields a
//!    text that lexes cleanly to the *same token kinds in the same order*.
//! 2. **Idempotence** — formatting the canonical form changes nothing.
//!
//! The generator draws from a lexeme pool that covers every `TokenKind` family
//! (identifiers, keywords, all numeric forms, strings, byte strings, chars,
//! lifetimes, hash literals, and punctuation) and inserts random trivia
//! (spaces, newlines, line comments). A small xorshift PRNG with a fixed seed
//! keeps the run deterministic and reproducible; a failure prints the input.
//! Inputs that do not lex cleanly are skipped and counted, so the check never
//! passes by generating nothing useful.

use lattice_tool::format::format_source;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[(self.next() % xs.len() as u64) as usize]
    }
}

const LEXEMES: &[&str] = &[
    "fn",
    "let",
    "pub",
    "struct",
    "enum",
    "match",
    "if",
    "else",
    "while",
    "return",
    "x",
    "y",
    "total",
    "_tmp",
    "Option",
    "Vec2",
    "0",
    "42",
    "1000",
    "7u64",
    "3i32",
    "1K",
    "2Mi",
    "0x1F",
    "0b101",
    "1.5",
    "2.0f64",
    "3e4",
    "\"hi\"",
    "\"a\\nb\"",
    "b\"raw\"",
    "'c'",
    "'\\n'",
    "true",
    "false",
    "(",
    ")",
    "[",
    "]",
    "{",
    "}",
    ",",
    ";",
    ":",
    "::",
    ".",
    "->",
    "=>",
    "+",
    "-",
    "*",
    "/",
    "%",
    "==",
    "!=",
    "<=",
    ">=",
    "&&",
    "||",
    "!",
    "=",
    "<",
    ">",
    "?",
    "&",
    "|",
    "^",
    "#",
];

const TRIVIA: &[&str] = &[" ", "  ", "\n", "\n    ", "\t", " // note\n", "\n\n"];

fn generate(rng: &mut Rng) -> String {
    let n = 1 + (rng.next() % 40) as usize;
    let mut out = String::new();
    for _ in 0..n {
        out.push_str(rng.pick(LEXEMES));
        out.push_str(rng.pick(TRIVIA));
    }
    out
}

fn kinds(src: &str) -> Option<Vec<String>> {
    let (tokens, diagnostics) = lattice_parser::lex(src);
    if !diagnostics.is_empty() {
        return None;
    }
    Some(tokens.iter().map(|t| format!("{:?}", t.kind)).collect())
}

#[test]
fn formatting_preserves_tokens_and_is_idempotent() {
    const CASES: usize = 20_000;
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut checked = 0usize;
    for case in 0..CASES {
        let src = generate(&mut rng);
        let Some(before) = kinds(&src) else {
            continue;
        };
        checked += 1;
        let once = format_source(&src).text;
        let after = kinds(&once).unwrap_or_else(|| {
            panic!("case {case}: formatted text no longer lexes cleanly\n--- input\n{src}\n--- output\n{once}")
        });
        assert_eq!(
            before, after,
            "case {case}: the formatter changed the token stream\n--- input\n{src}\n--- output\n{once}"
        );
        let twice = format_source(&once).text;
        assert_eq!(
            once, twice,
            "case {case}: formatting is not idempotent\n--- once\n{once}\n--- twice\n{twice}"
        );
    }
    // The generator must produce a meaningful share of clean inputs, or the
    // invariant was never exercised.
    assert!(
        checked * 4 >= CASES,
        "only {checked}/{CASES} generated inputs lexed cleanly; the generator is too noisy"
    );
}
