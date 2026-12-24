//! `#[derive(Clone, Eq, Ord, Default)]` on `i64`/`u64` fields — D-49.
//!
//! Three defects kept derived methods from ever reaching the VM with their
//! receiver:
//!   * `SelfRef` (`&self`) lowered to `()` + `Op::Ghost`, so erasure dropped the
//!     parameter and every `self.field` lost its operand (`E5005/VM`);
//!   * `EraseOptions::default()` carried an empty `LayoutEnv`, so user structs
//!     had no layout and their parameters/rets erased to nothing;
//!   * `-7` lowered as `Neg { ty: U64 }` because unsuffixed literals default to
//!     `u64`, and the VM's checked `fit` trapped with `E5005` on `i64` fields.
//! Plus the parser treated `s.clone()` (empty argument list) as a field
//! projection, so zero-argument derived methods were unreachable by call.
//!
//! Deriving is source-to-source expansion into normal `impl`s, so all of these
//! are tested through the CLI pipeline (`check`, `run`, `test`).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-derive-{}-{}", std::process::id(), name));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join("d1.lat");
    std::fs::write(&p, src).unwrap();
    p
}

fn check(name: &str, src: &str) -> Output {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "check failed: {}", stdout(&o));
    o
}

fn run(name: &str, src: &str, entry: &str, args: &[&str]) -> String {
    let p = scratch(name, src);
    let mut argv = vec!["run", p.to_str().unwrap(), "--entry", entry];
    for a in args {
        argv.push("--arg");
        argv.push(a);
    }
    let o = lat(&argv);
    assert_eq!(
        o.status.code(),
        Some(0),
        "run failed (E5005/E4005 would be a regression): {}",
        stdout(&o)
    );
    stdout(&o).trim().to_string()
}

fn lat_test(name: &str, src: &str) -> String {
    let p = scratch(name, src);
    let o = lat(&["test", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "test failed: {}", stdout(&o));
    stdout(&o).trim().to_string()
}

#[test]
fn derive_clone_alone_on_one_i64_field() {
    let src = r#"
#[derive(Clone)]
pub struct One { x: i64 }

pub fn main() -> i64 {
  let a = One { x: -42 };
  let b = a.clone();
  b.x
}
"#;
    check("clone_i64", src);
    assert_eq!(run("clone_i64", src, "main", &[]), "-42");
}

#[test]
fn derive_eq_alone_on_one_i64_field() {
    let src = r#"
#[derive(Eq)]
pub struct One { x: i64 }

pub fn main() -> bool {
  let a = One { x: -42 };
  let b = One { x: -42 };
  a.eq(b)
}
"#;
    check("eq_i64", src);
    assert_eq!(run("eq_i64", src, "main", &[]), "true");
}

#[test]
fn derive_clone_eq_ord_default_on_i64_runs_and_gives_expected_values() {
    let src = r#"
#[derive(Clone, Eq, Ord, Default)]
pub struct S { x: i64, y: u64, ok: bool }

#[test]
fn cloned_i64_equals_original() -> bool {
  let a = S { x: -42, y: 18446744073709551615, ok: true };
  let b = a.clone();
  a.eq(b) && b.x == -42 && b.y == 18446744073709551615 && b.ok
}

#[test]
fn default_is_zero() -> bool {
  let d = S::default();
  d.eq(S { x: 0, y: 0, ok: false })
}

#[test]
fn ord_compares_lexicographically() -> bool {
  let a = S { x: -7, y: 9, ok: false };
  let b = S { x: 3, y: 1, ok: true };
  let c = S { x: -9, y: 1, ok: true };
  a.cmp(b) == Ordering::Less
    && b.cmp(a) == Ordering::Greater
    && a.cmp(c) == Ordering::Greater
    && a.clone().cmp(a) == Ordering::Equal
}
"#;
    check("all_traits", src);
    let report = lat_test("all_traits", src);
    assert!(report.contains("3 passed, 0 failed"), "{report}");
    assert_eq!(
        run("all_traits", src, "cloned_i64_equals_original", &[]),
        "true"
    );
    assert_eq!(run("all_traits", src, "default_is_zero", &[]), "true");
    assert_eq!(run("all_traits", src, "ord_compares_lexicographically", &[]), "true");
}

#[test]
fn derive_handles_u64_extremes_and_i64_min() {
    let src = r#"
#[derive(Clone, Eq, Ord, Default)]
pub struct U { a: u64, b: i64 }

pub fn check_value(u: u64) -> bool {
  let x = U { a: u, b: -9223372036854775808 };
  let y = U { a: u - 1, b: 0 };
  x.clone().eq(x) && x.cmp(y) == Ordering::Greater && y.cmp(x) == Ordering::Less
}
"#;
    check("extremes", src);
    assert_eq!(
        run("extremes", src, "check_value", &["18446744073709551615"]),
        "true"
    );
}

#[test]
fn two_derived_structs_in_one_module_do_not_collide() {
    let src = r#"
#[derive(Clone, Eq, Default)]
pub struct A { x: i64 }

#[derive(Clone, Eq, Default)]
pub struct B { y: u64 }

pub fn main() -> bool {
  let a = A { x: -1 };
  let b = B { y: 7 };
  a.clone().eq(a) && b.clone().eq(b) && A::default().eq(A { x: 0 })
}
"#;
    check("two_structs", src);
    assert_eq!(run("two_structs", src, "main", &[]), "true");
}

#[test]
fn derive_rejects_unknown_trait() {
    let src = "#[derive(NoSuchTrait)]\npub struct S { x: i64 }\n";
    let p = scratch("unknown", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(1), "{}", stdout(&o));
    assert!(stdout(&o).contains("E1004"), "{}", stdout(&o));
}
