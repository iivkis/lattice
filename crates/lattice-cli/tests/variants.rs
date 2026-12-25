//! Enum variants at run time (SPEC §4.1, §3.3, §3.4 `match`).
//!
//! A variant value is `[tag, payload...]`. Construction (`E::B(7)`, `Ok(x)`,
//! `Some(x)`, `None`), `match` on the tag and payload, and `?` on `Result` and
//! `Option` must agree on that one representation (DEVIATIONS D-36).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(name: &str, src: &str) -> (i32, String) {
    let dir = std::env::temp_dir().join(format!("lat-variants-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o: Output = Command::new(BIN)
        .args(["run", "--entry", "main", p.to_str().unwrap()])
        .output()
        .expect("run lat");
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).trim().to_string(),
    )
}

#[test]
fn unit_and_payload_variants_match_by_tag() {
    let src = "pub enum E {\n    A,\n    B(i64),\n}\n\n\
pub fn f(e: E) -> i64 {\n    match e {\n        E::A => 0,\n        E::B(x) => x,\n    }\n}\n\n\
pub fn g(n: i64) -> E {\n    if n > 0 { E::B(n) } else { E::A }\n}\n\n\
pub fn main() -> i64 {\n    f(g(5)) + f(g(0))\n}\n";
    assert_eq!(run("tags", src), (0, "5".to_string()));
}

#[test]
fn payload_is_bound_in_every_arm_position() {
    let src = "pub enum E {\n    A,\n    B(i64),\n}\n\n\
pub fn main() -> i64 {\n    let e = E::B(7);\n    match e {\n        E::B(x) => {\n            let y = if x > 3 { x + 1 } else { 2 };\n            y\n        }\n        E::A => 0,\n    }\n}\n";
    assert_eq!(run("arm_if", src), (0, "8".to_string()));
}

#[test]
fn prelude_result_constructs_and_matches() {
    let src = "pub fn main() -> i64 {\n    let r: Result[i64, i64] = Ok(3);\n    match r {\n        Ok(v) => v,\n        Err(e) => e,\n    }\n}\n";
    assert_eq!(run("result", src), (0, "3".to_string()));
}

#[test]
fn question_mark_propagates_result_and_option() {
    let src = "pub enum AppErr {\n    Bad(i64),\n}\n\n\
pub fn parse(n: i64) -> Result[i64, AppErr] {\n    if n > 0 { Ok(n * 2) } else { Err(AppErr::Bad(n)) }\n}\n\n\
pub fn twice(n: i64) -> Result[i64, AppErr] {\n    let v = parse(n)?;\n    Ok(v + 1)\n}\n\n\
pub fn code(r: Result[i64, AppErr]) -> i64 {\n    match r {\n        Ok(v) => v,\n        Err(AppErr::Bad(k)) => 100 + k,\n    }\n}\n\n\
pub fn opt(n: i64) -> Option[i64] {\n    if n > 5 { Some(n) } else { None }\n}\n\n\
pub fn first(n: i64) -> Option[i64] {\n    let v = opt(n)?;\n    Some(v * 10)\n}\n\n\
pub fn getor(o: Option[i64]) -> i64 {\n    match o {\n        Some(v) => v,\n        None => 77,\n    }\n}\n\n\
pub fn main() -> i64 {\n    code(twice(4)) + code(twice(0)) * 1000 + getor(first(9)) + getor(first(2)) * 10000\n}\n";
    // twice(4) = 9; twice(0) = Err(Bad(0)) -> 100; first(9) = 90; first(2) = None -> 77.
    assert_eq!(run("question", src), (0, "870099".to_string()));
}

#[test]
fn try_else_projects_the_error_payload_at_runtime() {
    let src = "pub fn choice(c: bool) -> Result[i64, i64] {\n    if c { Ok(1) } else { Err(2) }\n}\n\n\
pub fn main() -> i64 {\n    let ok = try choice(true) else |e| { e };\n    let err = try choice(false) else |e| { e };\n    ok + err * 10\n}\n";
    assert_eq!(run("try_payload", src), (0, "21".to_string()));
}

#[test]
fn struct_values_cross_region_boundaries() {
    let src = "pub struct P {\n    x: i64,\n    y: i64,\n}\n\n\
pub fn main() -> i64 {\n    let p = P { x: 4, y: 5 };\n    let v = if p.x > 3 { p.x + p.y } else { 0 };\n    v\n}\n";
    assert_eq!(run("struct_region", src), (0, "9".to_string()));
}
