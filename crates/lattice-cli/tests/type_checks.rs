//! Declared types against the types of values (SPEC §3.1; DEVIATIONS D-47).
//!
//! The language has no implicit conversions: a value of one scalar type does
//! not initialise, pass, or return as another. The check applies where the
//! type of the expression is certain: declared bindings, free functions with
//! one signature, casts, comparisons and fields. An unannotated `let` is a
//! guess (`let n = 5` is `u64` by default) and is never checked against.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn check(name: &str, src: &str) -> (i32, String) {
    let dir = std::env::temp_dir().join(format!("lat-typecheck-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o: Output = Command::new(BIN)
        .args(["check", "--json", p.to_str().unwrap()])
        .output()
        .expect("run lat");
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).to_string(),
    )
}

fn run(name: &str, src: &str) -> String {
    let dir = std::env::temp_dir().join(format!("lat-typerun-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o: Output = Command::new(BIN)
        .args(["run", "--entry", "main", p.to_str().unwrap()])
        .output()
        .expect("run lat");
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stdout)
    );
    String::from_utf8_lossy(&o.stdout).trim().to_string()
}

fn rejected(name: &str, src: &str, subcode: &str) {
    let (code, out) = check(name, src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains(subcode), "{out}");
}

#[test]
fn bool_result_into_an_unsigned_let_is_rejected() {
    rejected(
        "bool_call",
        "fn g() -> bool {\n    true\n}\n\npub fn main() -> i64 {\n    let x: u64 = g();\n    7\n}\n",
        "TYPE_MISMATCH",
    );
}

#[test]
fn signed_variable_into_an_unsigned_let_is_rejected() {
    rejected(
        "var_let",
        "pub fn main() -> i64 {\n    let a: i64 = 3;\n    let b: u64 = a;\n    7\n}\n",
        "TYPE_MISMATCH",
    );
}

#[test]
fn unsigned_variable_as_a_signed_argument_is_rejected() {
    let src = "fn h(x: i64) -> i64 {\n    x + 1\n}\n\npub fn main() -> i64 {\n    let a: u64 = 3;\n    let r = h(a);\n    r + 7\n}\n";
    rejected("var_arg", src, "TYPE_MISMATCH");
}

#[test]
fn declared_variable_as_the_result_is_checked_in_the_body_scope() {
    let src = "fn r() -> i64 {\n    let a: u64 = 3;\n    a\n}\n\npub fn main() -> i64 {\n    r() + 1\n}\n";
    rejected("var_tail", src, "TYPE_MISMATCH");
}

#[test]
fn suffixed_literal_of_another_type_is_rejected() {
    rejected(
        "suffix",
        "pub fn main() -> i64 {\n    let x: i64 = 5u8;\n    7\n}\n",
        "LITERAL_MISMATCH",
    );
}

#[test]
fn unannotated_let_is_not_checked_against_its_default_type() {
    // `n` is a guess (u64 by default), not a declared type.
    let src = "pub fn main() -> i64 {\n    let n = 5;\n    let y: i64 = n;\n    let mut m = 0;\n    m = -2;\n    y + m\n}\n";
    assert_eq!(run("unannotated", src), "3");
}

#[test]
fn matching_types_and_casts_are_accepted() {
    let src = "pub fn main() -> i64 {\n    let a: u64 = 3;\n    let b: bool = a < 5;\n    let c: u8 = 5u8;\n    let d: i64 = 5i64 + 1;\n    let e: c_int = 5i32;\n    let f: f64 = 2.5;\n    if b {\n        d + e as i64 + c as i64 + f as i64\n    } else {\n        0\n    }\n}\n";
    assert_eq!(run("matching", src), "18");
}
