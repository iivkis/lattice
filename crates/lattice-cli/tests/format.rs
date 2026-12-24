//! Builtin formatting forms (SPEC §3.4, §12.2).
//!
//! The format literal and argument count are checked at the literal. A valid
//! call is recognised and validated, but its `String`/`core::fmt` expansion is
//! not implemented (DEVIATIONS D-35), so it must be reported as
//! `BUILTIN_UNLOWERED`, never as an unknown user macro.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn check(name: &str, src: &str) -> (i32, String) {
    let dir = std::env::temp_dir().join(format!("lat-format-{}", std::process::id()));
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

#[test]
fn valid_call_is_recognised_and_reported_as_unlowered() {
    let (_, out) = check(
        "valid",
        &main_with(r#"let s = format!("a {} b {:?} {{x}}", 1, 2);"#),
    );
    assert!(out.contains("E1003/BUILTIN_UNLOWERED"), "{out}");
    assert!(!out.contains("UNEXPANDED"), "{out}");
    assert!(!out.contains("FMT_"), "{out}");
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

#[test]
fn raw_string_literal_is_accepted_as_format_string() {
    let (_, out) = check("raw", &main_with(r##"let s = println!(r#"x {}"#, 3);"##));
    assert!(out.contains("E1003/BUILTIN_UNLOWERED"), "{out}");
    assert!(!out.contains("FMT_"), "{out}");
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
