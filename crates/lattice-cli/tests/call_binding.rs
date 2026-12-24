//! Calls bind their arguments to the right parameters, and trait methods are
//! dispatched (DEVIATIONS D-45, D-46).
//!
//! D-46: a parameter whose value the body never used took the slot of the next
//! parameter, so `f(a: &A, k: i64)` read `k` as 0. `&self` and `self` had the
//! unit type and were erased. D-45: impl methods were lowered under their bare
//! name while calls look for `Type::name`, so `lat run` trapped `no such function`.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(name: &str, src: &str) -> String {
    let dir = std::env::temp_dir().join(format!("lat-binding-{}", std::process::id()));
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
fn unused_reference_parameter_does_not_shift_the_next_one() {
    let src = "pub struct A {\n    pub v: i64,\n}\n\n\
fn f(a: &A, k: i64) -> i64 {\n    k + 1\n}\n\n\
pub fn main() -> i64 {\n    let a = A { v: 10 };\n    let x = f(&a, 5);\n    x + 100\n}\n";
    assert_eq!(run("unused_ref", src), "106");
}

#[test]
fn unused_struct_parameter_does_not_shift_the_next_one() {
    let src = "pub struct A {\n    pub v: i64,\n}\n\n\
fn g(a: A, k: i64) -> i64 {\n    a.v + k\n}\n\n\
pub fn main() -> i64 {\n    let a = A { v: 10 };\n    let y = g(a, 5);\n    y + 100\n}\n";
    assert_eq!(run("struct_param", src), "115");
}

#[test]
fn both_parameters_of_a_struct_and_an_integer_bind() {
    let src = "pub struct A {\n    pub v: i64,\n}\n\n\
fn g(a: A, k: i64) -> i64 {\n    a.v + k\n}\n\n\
pub fn main() -> i64 {\n    let a = A { v: 10 };\n    let r = g(a, 5);\n    r + 1\n}\n";
    assert_eq!(run("both", src), "16");
}

#[test]
fn trait_method_with_self_and_argument_is_dispatched() {
    let src = "pub struct A {\n    pub v: i64,\n}\n\n\
pub trait Get eff() cost(time <= 10, work <= 10, mem = 0) {\n    fn get(&self, k: i64) -> i64;\n}\n\n\
impl Get for A {\n    fn get(&self, k: i64) -> i64 {\n        self.v + k\n    }\n}\n\n\
pub fn main() -> i64 {\n    let a = A { v: 10 };\n    a.get(5)\n}\n";
    assert_eq!(run("dispatch_one", src), "15");
}

#[test]
fn same_method_name_on_two_types_dispatches_to_each() {
    let src = "pub struct A {\n    pub v: i64,\n}\n\n\
pub struct B {\n    pub w: i64,\n}\n\n\
pub trait Get eff() cost(time <= 10, work <= 10, mem = 0) {\n    fn get(&self, k: i64) -> i64;\n}\n\n\
impl Get for A {\n    fn get(&self, k: i64) -> i64 {\n        self.v + k\n    }\n}\n\n\
impl Get for B {\n    fn get(&self, k: i64) -> i64 {\n        self.w * k\n    }\n}\n\n\
pub fn main() -> i64 {\n    let a = A { v: 10 };\n    let b = B { w: 3 };\n    a.get(5) + b.get(4)\n}\n";
    assert_eq!(run("dispatch_two", src), "27");
}

#[test]
fn self_reference_returns_its_value() {
    let src = "pub struct A {\n    pub v: i64,\n}\n\n\
pub trait Get eff() cost(time <= 10, work <= 10, mem = 0) {\n    fn get(&self, k: i64) -> i64;\n}\n\n\
impl Get for A {\n    fn get(&self, k: i64) -> i64 {\n        k + 1\n    }\n}\n\n\
pub fn main() -> i64 {\n    let a = A { v: 10 };\n    a.get(5)\n}\n";
    assert_eq!(run("self_unused", src), "6");
}
