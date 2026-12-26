//! `#[derive(...)]` (SPEC §12.2).
//!
//! The closed derive family is validated with `E2008` subcodes, never with the
//! generic attribute error `E1002`. Derived impls are ordinary items: the
//! accepted forms must pass the full checker, and misuse must produce the
//! specific subcode the specification names.
//!
//! Scope of this file: the generators that exist in this build (`Clone`,
//! `Eq`, `Ord`, `Default`) and the rejections that keep the others honest.
//! The derived and scalar trait operations are also executed through the VM,
//! so a successful check cannot hide a missing primitive runtime symbol.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-derive-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn check(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).to_string(),
    )
}

fn run_vm(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = lat(&["run", p.to_str().unwrap(), "--entry", "main"]);
    let mut output = String::from_utf8_lossy(&o.stdout).to_string();
    output.push_str(&String::from_utf8_lossy(&o.stderr));
    (o.status.code().unwrap_or(-1), output)
}

fn assert_vm(name: &str, src: &str, expected: &str) {
    let (code, out) = check(name, src);
    assert_eq!(code, 0, "{out}");
    let (code, out) = run_vm(name, src);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out.trim(), expected, "{out}");
}

#[test]
fn derived_clone_eq_ord_default_on_a_struct_check_clean() {
    let (code, out) = check(
        "struct_ok",
        "#[derive(Clone, Eq, Ord, Default)]\n\
         struct P {\n    x: i64,\n    y: i64,\n}\n\n\
         fn main() -> i64 {\n    let p = P { x: 1, y: 2 };\n    let q = p.clone();\n    \
         let d = P::default();\n    if q == p { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, 0, "{out}");
}

#[test]
fn derived_eq_ord_clone_on_an_enum_check_clean() {
    let (code, out) = check(
        "enum_ok",
        "#[derive(Clone, Eq, Ord)]\n\
         pub enum Shape {\n    Dot,\n    Pair(i64, i64),\n}\n\n\
         fn main() -> i64 {\n    let s = Shape::Pair(1, 2);\n    let t = Shape::Pair(1, 2);\n    \
         if t.eq(&s) { 0 } else { 1 }\n}\n",
    );
    assert_eq!(code, 0, "{out}");
}

#[test]
fn unknown_derive_name_is_e2008_not_e1002() {
    let (code, out) = check(
        "unknown",
        "#[derive(Frobnicate)]\nstruct K {\n    x: i64,\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_UNKNOWN"), "{out}");
    assert!(!out.contains("E1002"), "{out}");
}

#[test]
fn duplicate_derive_is_rejected() {
    let (code, out) = check(
        "dup",
        "#[derive(Clone, Clone)]\nstruct H {\n    x: i64,\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_DUPLICATE"), "{out}");
}

#[test]
fn derive_on_a_function_is_a_placement_error() {
    let (code, out) = check(
        "placement",
        "#[derive(Clone)]\nfn nope() -> i64 {\n    0\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_PLACEMENT"), "{out}");
}

#[test]
fn float_field_rejects_eq_and_ord() {
    let (code, out) = check(
        "float",
        "#[derive(Eq)]\nstruct F {\n    x: f64,\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_FLOAT_FIELD"), "{out}");
}

#[test]
fn closed_set_names_without_a_generator_are_not_silently_ignored() {
    // `Debug` is in the closed set; its generator is not built yet, so it must
    // be reported rather than dropped.
    let (code, out) = check(
        "debug",
        "#[derive(Debug)]\nstruct G {\n    x: i64,\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_NOT_IMPLEMENTED"), "{out}");
    assert!(!out.contains("E1002"), "{out}");
}

#[test]
fn ser_on_a_type_is_a_placement_error() {
    let (code, out) = check(
        "ser_placement",
        "#[ser(skip)]\nstruct S {\n    x: i64,\n}\n\nfn main() -> i64 { 0 }\n",
    );
    assert_ne!(code, 0);
    assert!(out.contains("E2008/DERIVE_PLACEMENT"), "{out}");
}

#[test]
fn derived_struct_trait_operations_execute_in_the_vm() {
    assert_vm(
        "struct_vm",
        "#[derive(Clone, Eq, Ord, Default)]\n\
         pub struct P { x: i64, y: i64 }\n\n\
         pub fn main() -> i64 {\n\
           let p = P { x: 4, y: 7 };\n\
           let q = p.clone();\n\
           let d = P::default();\n\
           let e = q.eq(&p);\n\
           let o = q.cmp(&p);\n\
           let same = match o { Ordering::Equal => true, _ => false };\n\
           d.x + d.y + if e && same { q.x + q.y } else { 0 }\n\
         }\n",
        "11",
    );
}

#[test]
fn derived_enum_trait_operations_execute_in_the_vm() {
    assert_vm(
        "enum_vm",
        "#[derive(Clone, Eq, Ord)]\n\
         pub enum Shape { Dot, Pair(i64, i64) }\n\n\
         pub fn main() -> i64 {\n\
           let s = Shape::Pair(3, 4);\n\
           let t = s.clone();\n\
           let e = t.eq(&s);\n\
           let o = t.cmp(&s);\n\
           let same = match o { Ordering::Equal => true, _ => false };\n\
           let dot = Shape::Dot.eq(&Shape::Dot);\n\
           if e && same && dot { 5 } else { 0 }\n\
         }\n",
        "5",
    );
}

#[test]
fn scalar_trait_operations_and_default_execute_in_the_vm() {
    assert_vm(
        "scalar_vm",
        "pub fn main() -> i64 {\n\
           let x = 8i64;\n\
           let y = x.clone();\n\
           let e = x.eq(&y);\n\
           let o = x.cmp(&y);\n\
           let same = match o { Ordering::Equal => true, _ => false };\n\
           let d: i64 = Default::default();\n\
           y + d + if e && same { 1i64 } else { 0i64 }\n\
         }\n",
        "9",
    );
}

#[test]
fn trait_default_dispatches_to_the_expected_impl() {
    assert_vm(
        "default_dispatch_vm",
        "pub struct Inner { x: i64 }\n\
         impl Default for Inner {\n\
           fn default() -> Inner { Inner { x: 7 } }\n\
         }\n\
         #[derive(Default)]\n\
         pub struct Outer { inner: Inner, y: i64 }\n\n\
         pub fn main() -> i64 {\n\
           let o = Outer::default();\n\
           let i: Inner = Default::default();\n\
           o.inner.x + i.x + o.y\n\
         }\n",
        "14",
    );
}

#[test]
fn derived_clone_uses_copy_for_a_plain_copy_field() {
    assert_vm(
        "copy_field_clone_vm",
        "pub struct Inner { x: i64 }\n\
         #[derive(Clone)]\n\
         pub struct Outer { inner: Inner, y: i64 }\n\n\
         pub fn main() -> i64 {\n\
           let a = Outer { inner: Inner { x: 2 }, y: 3 };\n\
           let b = a.clone();\n\
           b.inner.x + b.y\n\
         }\n",
        "5",
    );
}
