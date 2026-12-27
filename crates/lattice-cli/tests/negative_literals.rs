//! Negative integer constants (DEVIATIONS D-44, SPEC §2 integer literals, §3.1).
//!
//! An unsuffixed integer literal defaults to `u64`, so `-1` and `0 - 3` used to
//! be a checked `u64` negation that trapped with `E5005/VM`. A constant
//! expression with a negative value is an `i64`; a negative constant where an
//! unsigned integer is required is `E2001/NEGATIVE_UNSIGNED`.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(cmd: &str, name: &str, src: &str) -> (i32, String) {
    let dir = lattice_tool::scratch::base().join(format!("lat-neglit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o: Output = Command::new(BIN)
        .args([cmd, "--json", p.to_str().unwrap()])
        .output()
        .expect("run lat");
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).to_string(),
    )
}

fn value(name: &str, src: &str) -> String {
    let dir = lattice_tool::scratch::base().join(format!("lat-neglit-run-{}", std::process::id()));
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

#[test]
fn negative_literal_is_an_i64_value() {
    assert_eq!(value("neg1", "pub fn main() -> i64 {\n    -1\n}\n"), "-1");
}

#[test]
fn zero_minus_literal_is_negative() {
    assert_eq!(value("sub", "pub fn main() -> i64 {\n    0 - 3\n}\n"), "-3");
}

#[test]
fn negative_constant_in_a_let_and_arithmetic() {
    let src = "pub fn main() -> i64 {\n    let x: i64 = -7;\n    x + 10\n}\n";
    assert_eq!(value("let_i64", src), "3");
    let src = "pub fn main() -> i64 {\n    let x: i64 = 2 * -3 + 1;\n    x\n}\n";
    assert_eq!(value("mul", src), "-5");
}

#[test]
fn non_negative_literal_arithmetic_is_unchanged() {
    assert_eq!(value("pos", "pub fn main() -> i64 {\n    7 - 3\n}\n"), "4");
}

#[test]
fn negative_constant_for_unsigned_let_is_rejected() {
    let (code, out) = run(
        "check",
        "let_u64",
        "pub fn main() -> i64 {\n    let x: u64 = 0 - 3;\n    7\n}\n",
    );
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("NEGATIVE_UNSIGNED"), "{out}");
}

#[test]
fn negative_constant_for_unsigned_argument_is_rejected() {
    let src = "fn take(x: u64) -> u64 {\n    x\n}\n\npub fn main() -> i64 {\n    let r: i64 = take(-1) as i64;\n    r\n}\n";
    let (code, out) = run("check", "arg_u64", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("NEGATIVE_UNSIGNED"), "{out}");
}

#[test]
fn negative_constant_for_unsigned_return_is_rejected() {
    let src = "pub fn neg() -> u64 {\n    -1\n}\n\npub fn main() -> i64 {\n    let r: i64 = neg() as i64;\n    r\n}\n";
    let (code, out) = run("check", "ret_u64", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("NEGATIVE_UNSIGNED"), "{out}");
}

#[test]
fn negative_constant_for_signed_argument_is_accepted() {
    let src = "fn take(x: i64) -> i64 {\n    x\n}\n\npub fn main() -> i64 {\n    let r = take(-4);\n    r + 1\n}\n";
    assert_eq!(value("arg_i64", src), "-3");
}

fn expect_reject(name: &str, src: &str, subcode: &str) {
    let (code, out) = run("check", name, src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains(subcode), "{out}");
}

#[test]
fn negative_constant_assigned_to_unsigned_variable_is_rejected() {
    let src = "pub fn main() -> i64 {\n    let mut x: u64 = 5;\n    x = -1;\n    7\n}\n";
    expect_reject("assign_u64", src, "NEGATIVE_UNSIGNED");
}

#[test]
fn negative_constant_for_unsigned_method_argument_is_rejected() {
    let src = "pub struct S {\n    pub v: i64,\n}\n\n\
pub trait M eff() cost(time <= 10, work <= 10, mem = 0) {\n    fn m(&self, x: u64) -> u64;\n}\n\n\
impl M for S {\n    fn m(&self, x: u64) -> u64 {\n        x\n    }\n}\n\n\
pub fn main() -> i64 {\n    let s = S { v: 1 };\n    let r: u64 = s.m(-1);\n    7\n}\n";
    expect_reject("method_u64", src, "NEGATIVE_UNSIGNED");
}

#[test]
fn negative_constant_for_unsigned_extern_argument_is_rejected() {
    let src = "#[bind(lib = \"c\", header = \"stdlib.h\")]\nextern \"C\" {\n    fn labs(x: u64) -> u64;\n}\n\n\
pub fn main() -> i64 {\n    let r: u64 = labs(-1);\n    7\n}\n";
    expect_reject("extern_u64", src, "NEGATIVE_UNSIGNED");
}

#[test]
fn bool_literal_for_unsigned_let_is_rejected() {
    expect_reject(
        "bool_u64",
        "pub fn main() -> i64 {\n    let x: u64 = true;\n    7\n}\n",
        "LITERAL_MISMATCH",
    );
}

#[test]
fn bool_literal_for_integer_argument_is_rejected() {
    let src = "fn flag(b: bool) -> i64 {\n    if b { 1 } else { 0 }\n}\n\n\
pub fn main() -> i64 {\n    flag(1)\n}\n";
    expect_reject("flag_int", src, "LITERAL_MISMATCH");
}

#[test]
fn integer_literal_may_initialise_a_float() {
    let src = "pub fn main() -> i64 {\n    let f: f64 = 5;\n    let g: i64 = 3;\n    g + 4\n}\n";
    assert_eq!(value("int_f64", src), "7");
}
