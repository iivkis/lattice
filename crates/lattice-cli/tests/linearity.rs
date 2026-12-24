//! Ownership (§4.2): what is `Copy` is not consumed, what is owned is.
//!
//! The checker decides linearity from `TypeTable::is_linear`, which is
//! `!holds(ty, "Copy")`. Three things made that answer wrong for ordinary code:
//!
//!   * a call's result was typed by the *callee's name* (`let x = g();` made `x`
//!     a value of type `g`), so every call result looked like an owned capability;
//!   * a tuple pattern bound every element to the *tuple's* type, so
//!     `let (rc, st, db) = f();` made the `c_int` `rc` carry `db`'s ownership;
//!   * an enum payload was bound to the *enum's* type, so `Some(st)` made `st` an
//!     `Option[…]`.
//!
//! The positives below are the shapes those three defects rejected; the negatives
//! are the rules that must keep rejecting.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-linear-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn check(name: &str, src: &str) -> Output {
    let p = scratch(name, src);
    Command::new(BIN)
        .args(["check", p.to_str().unwrap()])
        .output()
        .expect("run lat check")
}

fn assert_accepted(name: &str, src: &str) {
    let o = check(name, src);
    assert_eq!(
        o.status.code(),
        Some(0),
        "{name} should be accepted:\n{}",
        String::from_utf8_lossy(&o.stdout)
    );
}

/// Assert the first diagnostic is `code` (and say what it was if not).
fn assert_rejected(name: &str, src: &str, code: &str) {
    let o = check(name, src);
    let text = String::from_utf8_lossy(&o.stdout).to_string();
    assert_ne!(o.status.code(), Some(0), "{name} should be rejected");
    assert!(text.contains(code), "{name}: expected {code}, got:\n{text}");
}

// ------------------------------------------------------------------ positives

#[test]
fn a_copy_scalar_from_a_call_is_not_consumed() {
    assert_accepted(
        "copy_scalar",
        r#"
pub fn g() -> u64
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  7
}

pub fn twice() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let x = g();
  x + x
}
"#,
    );
}

#[test]
fn a_copy_tuple_from_a_call_is_not_consumed() {
    assert_accepted(
        "copy_tuple",
        r#"
pub fn pair() -> (u64, u64)
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  (1, 2)
}

pub fn both() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let (a, b) = pair();
  a + b + a
}
"#,
    );
}

/// §4.2: `Result[T,E]` is linear exactly when `T` or `E` is, so a `Result` of
/// scalars is `Copy` and may be read twice.
#[test]
fn a_result_of_copy_values_is_not_consumed() {
    assert_accepted(
        "copy_result",
        r#"
pub fn pick(n: u64) -> Result[u64, u64]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  if n > 3 { Err(n) } else { Ok(n + 1) }
}

pub fn both(n: u64) -> u64
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  let r = pick(n);
  let x = match r { Ok(v) => v, Err(e) => e };
  let y = match r { Ok(v) => v, Err(e) => e };
  x + y
}
"#,
    );
}

#[test]
fn a_struct_of_copy_fields_is_not_consumed() {
    assert_accepted(
        "copy_struct",
        r#"
pub struct P { a: u64 }

pub fn mk() -> P
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  P { a: 1 }
}

pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let p = mk();
  p.a + p.a
}
"#,
    );
}

/// A tuple whose components are not `Copy` stays linear: only *all*-`Copy`
/// aggregates are `Copy`.
#[test]
fn a_tuple_with_an_owned_component_is_read_once() {
    assert_accepted(
        "mixed_tuple",
        r#"
pub fn mk() -> (own StringBuf[16], u64)
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  (StringBuf::new(), 3)
}

pub fn take() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let (s, n) = mk();
  s.free();
  n
}
"#,
    );
}

// ------------------------------------------------------------------ negatives

#[test]
fn an_owned_value_is_consumed_on_use() {
    assert_rejected(
        "own_twice",
        r#"
pub fn f(v: own StringBuf[16]) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  v.free();
  v.free();
  1
}
"#,
        "E3001",
    );
}

#[test]
fn an_owned_tuple_component_is_consumed_on_use() {
    assert_rejected(
        "own_component_twice",
        r#"
pub fn mk() -> (own StringBuf[16], u64)
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  (StringBuf::new(), 3)
}

pub fn take() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let (s, n) = mk();
  s.free();
  s.free();
  n
}
"#,
        "E3001",
    );
}

/// Overwriting a live owned binding drops its `Free`/`Close` obligation (§4.2):
/// `E3003/LEAK`, not a silent rebind.
#[test]
fn overwriting_a_live_owned_binding_is_a_leak() {
    assert_rejected(
        "leak_overwrite",
        r#"
pub fn f(v: own StringBuf[16]) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut w = v;
  w = StringBuf::new();
  1
}
"#,
        "E3003",
    );
}

/// The `Copy` rule must not swallow genuine linearity: a `Result` that carries
/// an owned value is linear, so reading it twice is a double consume.
#[test]
fn a_result_of_owned_values_is_consumed_on_use() {
    assert_rejected(
        "own_result",
        r#"
pub fn open() -> Result[own StringBuf[16], u64]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  Err(1)
}

pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let r = open();
  let a = match r { Ok(s) => { s.free(); 0 }, Err(e) => e };
  let b = match r { Ok(s) => { s.free(); 0 }, Err(e) => e };
  a + b
}
"#,
        "E3001",
    );
}
