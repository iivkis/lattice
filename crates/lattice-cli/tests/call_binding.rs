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

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-binding-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run(name: &str, src: &str) -> String {
    let p = scratch(name, src);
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

fn check(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = Command::new(BIN)
        .args(["check", p.to_str().unwrap()])
        .output()
        .expect("check lat");
    (
        o.status.code().unwrap_or(-1),
        format!(
            "{}{}",
            String::from_utf8_lossy(&o.stdout),
            String::from_utf8_lossy(&o.stderr)
        ),
    )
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

#[test]
fn ufcs_dispatches_to_the_concrete_impl_signature() {
    let src = "#[derive(Clone, Eq, Ord)]\n\
pub struct P { x: i64 }\n\n\
pub fn main() -> i64 {\n\
  let p = P { x: 3 };\n\
  let q = Clone::clone(&p);\n\
  let e = Eq::eq(&p, &q);\n\
  let o = Ord::cmp(&p, &q);\n\
  let same = match o { Ordering::Equal => true, _ => false };\n\
  if e && same { q.x } else { 0 }\n\
}\n";
    assert_eq!(run("ufcs_concrete", src), "3");
}

#[test]
fn ufcs_rejects_a_by_value_receiver_for_a_borrowing_method() {
    let src = "#[derive(Clone)]\n\
pub struct P { x: i64 }\n\n\
pub fn main() -> i64 {\n\
  let p = P { x: 3 };\n\
  let q = Clone::clone(p);\n\
  q.x\n\
}\n";
    let (code, out) = check("ufcs_bad_receiver", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E2001/TYPE_MISMATCH"), "{out}");
}

#[test]
fn ufcs_scalar_operations_keep_their_scalar_types() {
    let src = "pub fn main() -> i64 {\n\
  let x = 8i64;\n\
  let y = Clone::clone(&x);\n\
  let e = Eq::eq(&x, &y);\n\
  let o = Ord::cmp(&x, &y);\n\
  let same = match o { Ordering::Equal => true, _ => false };\n\
  if e && same { y } else { 0 }\n\
}\n";
    assert_eq!(run("ufcs_scalar", src), "8");
}
