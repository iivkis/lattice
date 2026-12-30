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
    let dir = lattice_tool::scratch::base().join(format!("lat-linear-{}", std::process::id()));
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
  eff() cost(time <= 4, work <= 4, mem = 0)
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
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  (StringBuf::new(), 3)
}

pub fn take() -> u64
  eff() cost(time <= 16, work <= 16, mem = 0)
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

/// A trait method's result is typed by its signature, not by the method's name:
/// trait and `impl` declarations feed `TypeTable.sigs` too.
#[test]
fn a_trait_method_result_is_not_consumed() {
    assert_accepted(
        "trait_method",
        r#"
pub trait Counter {
  fn total(&self) -> u64
    eff() cost(time <= 2, work <= 2, mem = 0);
}

pub struct C { n: u64 }

impl Counter for C {
  fn total(&self) -> u64
    eff() cost(time <= 2, work <= 2, mem = 0)
  {
    self.n
  }
}

pub fn twice(c: &C) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let v = c.total();
  v + v
}
"#,
    );
}

/// Builtin results carry the table's type (§5 `abs`/`mid`/`min`/`max`), so they
/// are `Copy` like any other scalar.
#[test]
fn a_builtin_result_is_not_consumed() {
    assert_accepted(
        "builtin_result",
        r#"
pub fn twice(a: u64, b: u64) -> u64
  requires a <= b
  eff() cost(time <= 16, work <= 16, mem = 0)
{
  let m = mid(a, b);
  let d = m - a;
  m + d
}
"#,
    );
}

/// A pattern binds the *payload* type (`Some(v)` gives a `u64`, not an
/// `Option[u64]`), so the payload may be read twice in its arm.
#[test]
fn an_option_payload_is_typed_by_the_variant() {
    assert_accepted(
        "option_payload",
        r#"
pub fn maybe(n: u64) -> Option[u64]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  if n > 0 { Some(n) } else { None }
}

pub fn use_it(n: u64) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  match maybe(n) {
    Some(v) => v + v,
    None => 0,
  }
}
"#,
    );
}

#[test]
fn an_either_payload_is_typed_by_the_variant() {
    assert_accepted(
        "either_payload",
        r#"
pub fn pick(n: u64) -> Either[u64, u64]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  if n > 0 { Left(n) } else { Right(n) }
}

pub fn use_it(n: u64) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  match pick(n) {
    Left(v) => v + v,
    Right(e) => e + e,
  }
}
"#,
    );
}

/// Overwriting a binding is a `Copy` rebind, not a dropped obligation: only an
/// owned value loses something when replaced (§4.2, `E3003`).
#[test]
fn overwriting_a_copy_binding_is_allowed() {
    assert_accepted(
        "copy_overwrite",
        r#"
pub fn g(n: u64) -> u64
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  n + 1
}

pub fn f(n: u64) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut x = g(n);
  x = g(x);
  x + x
}
"#,
    );
}

/// Reading a `Copy` field copies it, even when a sibling field owns a value
/// (DEVIATIONS D-120): whether a field read consumes the owner is decided by
/// the field's type, not the receiver's. This used to reject the second read
/// as a double consume (`E3001`), which forced `std::sim::fs::Entry` readers
/// onto a method just to look at a `bool`.
#[test]
fn a_copy_field_of_a_struct_with_an_owned_field_copies() {
    assert_accepted(
        "copy_field_of_owning_struct",
        r#"
#[derive(Free)]
pub struct Q { pub flag: bool, pub n: u64, pub data: own Vec[u8] }

pub fn f() -> i64
  eff() cost(time <= 32, work <= 32, mem <= 32)
{
  let mut d: own Vec[u8] = Vec::new();
  d.push(3u8);
  let q = Q { flag: true, n: 41u64, data: d };
  let a = q.n;
  let b = q.n;
  let fl = q.flag;
  let len = q.data.len();
  q.free();
  if fl && a + b + len == 83u64 { 1 } else { 0 }
}
"#,
    );
}

/// The whole owner is still spent by a whole use: freeing twice rejects, even
/// after a `Copy` field was read in between (D-120 changes field reads, not
/// whole-value consumption).
#[test]
fn using_the_whole_owning_struct_twice_still_rejects() {
    assert_rejected(
        "owning_struct_twice",
        r#"
#[derive(Free)]
pub struct Q { pub flag: bool, pub data: own Vec[u8] }

pub fn f() -> i64
  eff() cost(time <= 32, work <= 32, mem <= 32)
{
  let mut d: own Vec[u8] = Vec::new();
  d.push(3u8);
  let q = Q { flag: true, data: d };
  let fl = q.flag;
  q.free();
  q.free();
  if fl { 1 } else { 0 }
}
"#,
        "E3001",
    );
}

/// Moving an owned field out is a partial move and still spends the owner:
/// after `let d = q.data` the aggregate no longer exists as a whole (D-120
/// does not relax this — no disjoint-field tracking, reject-only).
#[test]
fn moving_an_owned_field_out_still_spends_the_owner() {
    assert_rejected(
        "partial_move_spends_owner",
        r#"
#[derive(Free)]
pub struct Q { pub flag: bool, pub data: own Vec[u8] }

pub fn f() -> i64
  eff() cost(time <= 32, work <= 32, mem <= 32)
{
  let mut d: own Vec[u8] = Vec::new();
  d.push(3u8);
  let q = Q { flag: true, data: d };
  let moved = q.data;
  q.free();
  let _ = moved;
  0
}
"#,
        "E3001",
    );
}

/// A view field copies like any `Copy` field, but it is still a view: freeing
/// the owner expires it (D-67, unchanged by D-120).
#[test]
fn a_view_field_read_still_expires_with_its_owner() {
    assert_rejected(
        "view_field_expiry",
        r#"
#[derive(Free)]
pub struct Named { pub name: &str, pub data: own Vec[u8] }

pub fn f() -> i64
  eff() cost(time <= 32, work <= 32, mem <= 32)
{
  let mut d: own Vec[u8] = Vec::new();
  d.push(3u8);
  let q = Named { name: "hi", data: d };
  let nm = q.name;
  q.free();
  if nm == "hi" { 1 } else { 0 }
}
"#,
        "VIEW_EXPIRY",
    );
}

#[test]
fn a_mutating_method_on_a_field_updates_the_field() {
    // The receiver of `self.inner.bump(..)` is a projection of `self`: the
    // callee's exit writeback lands in the projected copy's slot, so without
    // a rebuild the parent aggregate keeps the old field and the mutation
    // vanishes — on the VM, while native (which can address the field)
    // kept it. The rebuild makes the call reach the value the source
    // denotes on every executor (D-79's receiver half).
    let src = r#"
pub struct C { pub at: u64 }

pub trait B {
  fn bump(&mut self, by: u64) -> u64
    eff() cost(time <= 16, work <= 16, mem = 0);
}

impl B for C {
  fn bump(&mut self, by: u64) -> u64
    eff() cost(time <= 8, work <= 8, mem = 0)
  {
    self.at = self.at + by;
    self.at
  }
}

#[derive(Free)]
pub struct Wrap { pub inner: C }

impl B for Wrap {
  fn bump(&mut self, by: u64) -> u64
    eff() cost(time <= 16, work <= 16, mem = 0)
  {
    self.inner.bump(by)
  }
}

pub fn main() -> i64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  let mut w = Wrap { inner: C { at: 10u64 } };
  let n = w.bump(5u64);
  if n == 15u64 && w.inner.at == 15u64 { 0 } else { 1 }
}
"#;
    let p = scratch("field_receiver", src);
    let o = Command::new(BIN)
        .args(["check", p.to_str().unwrap()])
        .output()
        .expect("run lat check");
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&o.stdout)
    );
    let run = Command::new(BIN)
        .args(["run", p.to_str().unwrap()])
        .output()
        .expect("run lat");
    assert_eq!(
        run.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&run.stdout)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "0");
}
