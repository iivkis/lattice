//! Builtin formatting forms (SPEC §3.4, §12.2): the literal, the holes and the
//! argument count.
//!
//! This file is about what the *parser* decides at the literal — a malformed
//! literal, a mismatched argument count, a missing separator — and about the two
//! things that must not happen to a valid call: it must never be reported as an
//! unknown user macro (`UNEXPANDED`), and never as a form the checker accepted
//! but the compiler did not implement (`BUILTIN_UNLOWERED` was the D-35 state and
//! no longer exists: a valid call expands into `String` assembly). What the
//! expansion *does* is pinned in `format_expand.rs`.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn check(name: &str, src: &str) -> (i32, String) {
    let dir = lattice_tool::scratch::base().join(format!("lat-format-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o = lat(&["check", p.to_str().unwrap()]);
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).to_string(),
    )
}

fn main_with(stmt: &str) -> String {
    format!("fn main() -> i64 {{\n    {stmt}\n    0\n}}\n")
}

/// A valid call expands instead of being refused: the literal's braces are
/// text, the holes are typed, and the assembled `own String` is consumed like
/// any other owned value.
#[test]
fn a_valid_call_expands_and_is_neither_unknown_nor_unimplemented() {
    let (code, out) = check(
        "valid",
        &main_with(
            r#"let s: own String = format!("a {} b {:?} {{x}}", 1u8, 2u8);
    s.free();"#,
        ),
    );
    assert_eq!(code, 0, "{out}");
    assert!(!out.contains("BUILTIN_UNLOWERED"), "{out}");
    assert!(!out.contains("UNEXPANDED"), "{out}");
    assert!(!out.contains("FMT_"), "{out}");
}

/// The expansion is `own`: an unannotated binding of `format!` is still linear,
/// so forgetting to free it is the ordinary residual error and not a silent
/// leak the formatting form gets away with.
#[test]
fn the_assembled_string_is_linear() {
    let (code, out) = check("linear", &main_with(r#"let s = format!("{}", 1u8);"#));
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("E3003/LEAK"), "{out}");
}

#[test]
fn unsupported_placeholder_is_fmt_spec() {
    let (code, out) = check("spec", &main_with(r#"let s = format!("a {x}", 1);"#));
    assert_ne!(code, 0);
    assert!(out.contains("E1002/FMT_SPEC"), "{out}");
}

#[test]
fn lone_closing_brace_is_fmt_spec() {
    let (code, out) = check("lone", &main_with(r#"let s = format!("a } b", 1);"#));
    assert_ne!(code, 0);
    assert!(out.contains("E1002/FMT_SPEC"), "{out}");
}

#[test]
fn argument_count_mismatch_is_fmt_arity() {
    let (code, out) = check("arity", &main_with(r#"let s = format!("{} {}", 1);"#));
    assert_ne!(code, 0);
    assert!(out.contains("E1002/FMT_ARITY"), "{out}");
}

#[test]
fn missing_argument_separator_and_semicolon_are_fmt_spec() {
    for (name, statement) in [
        ("missing-comma", r#"let s = format!("{}", 1 2);"#),
        ("argument-semicolon", r#"let s = format!("{}", 1;);"#),
    ] {
        let (code, out) = check(name, &main_with(statement));
        assert_ne!(code, 0, "{out}");
        assert!(out.contains("E1002/FMT_SPEC"), "{out}");
        assert!(!out.contains("BUILTIN_UNLOWERED"), "{out}");
    }
}

#[test]
fn expression_arguments_are_not_mistaken_for_missing_separators() {
    for (name, expression) in [
        ("cast", "x as u64"),
        ("try", "try x"),
        ("in", "x in y"),
        ("call", "f(x)"),
        ("closure", "move |z| z"),
        ("block", "{ let z = x; z }"),
    ] {
        let source = format!(
            r#"pub fn f(x: i64, y: i64) -> i64 {{
  let s: own String = format!("{{}}", {expression});
  s.free();
  0
}}
pub fn main() -> i64 {{ 0 }}
"#
        );
        let (_, out) = check(name, &source);
        assert!(!out.contains("FMT_SPEC"), "{name}: {out}");
        assert!(!out.contains("UNEXPANDED"), "{name}: {out}");
    }
}

#[test]
fn non_literal_first_argument_is_fmt_spec() {
    let (code, out) = check("nolit", &main_with("let s = format!(1, 2);"));
    assert_ne!(code, 0);
    assert!(out.contains("E1002/FMT_SPEC"), "{out}");
}

#[test]
fn print_without_a_literal_is_fmt_spec_but_println_alone_is_accepted() {
    let (_, out) = check("print_empty", &main_with("print!();"));
    assert!(out.contains("E1002/FMT_SPEC"), "{out}");
    let (_, out) = check("println_empty", &main_with("println!();"));
    assert!(!out.contains("FMT_SPEC"), "{out}");
}

/// A raw string is a format string like any other, and `println!` is legal where
/// `eff(stdio)` is declared and a `&Cap[stdio]` is reachable (§4.4).
#[test]
fn raw_string_literal_is_accepted_as_format_string() {
    let source = "pub fn main(cap: &Cap[stdio]) -> i64\n  eff(stdio) cost(time <= 8, work <= 8, mem <= 64)\n{\n  println!(r#\"x {}\"#, 3u8);\n  0\n}\n";
    let (code, out) = check("raw", source);
    assert_eq!(code, 0, "{out}");
    assert!(!out.contains("FMT_"), "{out}");
    assert!(!out.contains("BUILTIN_UNLOWERED"), "{out}");
}

#[test]
fn user_macro_cannot_shadow_a_builtin_form() {
    let (code, out) = check(
        "shadow",
        "macro format {\n    () => { 0 }\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E1004/SHADOW_BUILTIN"), "{out}");
}
