//! Regression tests for D-20, D-26, D-27 and D-47.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(command: &str, name: &str, src: &str) -> (i32, String) {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-ownership-types-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o: Output = Command::new(BIN)
        .args([command, p.to_str().unwrap()])
        .output()
        .expect("run lat");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code().unwrap_or(-1), text)
}

fn clean(name: &str, src: &str) {
    let (code, text) = run("check", name, src);
    assert_eq!(code, 0, "{text}");
}

fn rejected(name: &str, src: &str, diagnostic: &str) {
    let (code, text) = run("check", name, src);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains(diagnostic), "{text}");
}

#[test]
fn divergent_if_and_try_paths_do_not_consume_the_continuing_path() {
    clean(
        "if_return",
        r#"
pub fn take(v: own StringBuf[16], n: u64) -> u64 {
  if n > 3 { v.free(); return 0; }
  v.free();
  1
}
"#,
    );
    clean(
        "try_return",
        r#"
pub fn choice(ok: bool) -> Result[u64, u64] {
  if ok { Ok(1) } else { Err(2) }
}
pub fn take(v: own StringBuf[16], ok: bool) -> u64 {
  let n = try choice(ok) else |e| { v.free(); return e; };
  v.free();
  n
}
"#,
    );
}

#[test]
fn an_open_path_still_contributes_moves_and_leaks() {
    rejected(
        "open_move",
        r#"
pub fn take(v: own StringBuf[16], c: bool) -> u64 {
  if c { v.free(); }
  v.free();
  1
}
"#,
        "E3001/DOUBLE_CONSUME",
    );
    rejected(
        "open_leak",
        r#"
pub fn take(v: own StringBuf[16], c: bool) -> u64 {
  if c { v.free(); }
  1
}
"#,
        "E3003/LEAK",
    );
}

#[test]
fn unused_and_shadowed_owned_values_are_rejected() {
    rejected(
        "parameter_leak",
        r#"
pub fn take(v: own StringBuf[16]) -> u64 { 1 }
"#,
        "E3003/LEAK",
    );
    rejected(
        "local_leak",
        r#"
pub fn take() -> u64 {
  let v: own StringBuf[16] = StringBuf::new();
  1
}
"#,
        "E3003/LEAK",
    );
    rejected(
        "shadow_leak",
        r#"
pub fn take(v: own StringBuf[16]) -> u64 {
  let v = 2;
  v
}
"#,
        "E3003/LEAK",
    );
    clean(
        "consumed",
        r#"
pub fn take(v: own StringBuf[16]) -> u64 { v.free(); 1 }
"#,
    );
}

#[test]
fn undeclared_calls_are_rejected_but_real_call_classes_resolve() {
    rejected(
        "unknown_call",
        r#"
pub fn main() -> u64 { nonexistent(3) + 1 }
"#,
        "E1004/UNKNOWN_NAME",
    );
    rejected(
        "unknown_qualified",
        r#"
pub fn main() -> u64 { absent::function(3) }
"#,
        "E1004/UNKNOWN_NAME",
    );
    clean(
        "known_calls",
        r#"
use core::numeric::{is_even};
fn helper(x: u64) -> u64 { x }
pub struct S { x: u64 }
impl S { fn value(&self) -> u64 { self.x } }
pub fn main() -> u64 {
  let s = S { x: 3 };
  let opt: Option[u64] = Some(helper(s.value()));
  if is_even(4) && core::numeric::is_odd(3) { 1 } else { 0 }
}
"#,
    );
}

#[test]
fn arithmetic_branches_methods_and_generics_retain_known_types() {
    rejected(
        "arithmetic",
        r#"
pub fn main() -> bool { 1 + 2 }
"#,
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "if_branches",
        r#"
pub fn main(c: bool) -> u64 { if c { 1 } else { true } }
"#,
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "match_branches",
        r#"
pub fn main(c: bool) -> u64 { match c { true => 1, false => false } }
"#,
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "generic_result",
        r#"
fn identity[T](x: T) -> T { x }
pub fn main() -> bool { identity(3u8) }
"#,
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "method_result",
        r#"
pub struct S { x: u64 }
impl S { fn value(&self) -> u64 { self.x } }
pub fn main() -> bool { let s = S { x: 3 }; s.value() }
"#,
        "E2001/TYPE_MISMATCH",
    );
}

/// A borrow of a `Copy` scalar is read as the scalar at a use site: §3.1 has no
/// `*` operator, and `&u64` is represented by the value itself, so the read
/// emits no instruction and both executors see the same number (DEVIATIONS
/// D-79). The direction is one-way — the `borrow` case below still rejects a
/// value where a borrow is declared, because that borrow was never taken.
#[test]
fn a_borrow_of_a_scalar_is_read_as_its_value() {
    clean(
        "read_through",
        r#"
fn plus_one(x: &u64) -> u64 { x + 1u64 }
pub fn main() -> u64 { let n = 41u64; let y = plus_one(&n); y * 2u64 }
"#,
    );
}

#[test]
fn conditions_fields_tuples_and_references_are_checked() {
    rejected(
        "condition",
        r#"
pub fn main() -> u64 { if 1 { 2 } else { 3 } }
"#,
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "field",
        r#"
pub struct S { x: u64 }
pub fn main() -> u64 { let s = S { x: 3 }; s.missing }
"#,
        "E1004/UNKNOWN_NAME",
    );
    rejected(
        "tuple_index",
        r#"
pub fn main() -> u64 { let t = (1, 2); t.2 }
"#,
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "non_tuple_index",
        "pub fn main() -> u64 { let t = 1; t.0 }",
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "scalar_field",
        "pub fn main() -> u64 { let t = 1; t.missing }",
        "E1004/UNKNOWN_NAME",
    );
    rejected(
        "if_missing_else",
        "pub fn main(c: bool) -> u64 { if c { 1 } 0 }",
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "try_scalar",
        "pub fn main() -> u64 { try 3 else { 1 } }",
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "borrow",
        r#"
fn take(x: &u64) -> u64 { 1 }
pub fn main() -> u64 { let x = 3; take(x) }
"#,
        "E2001/TYPE_MISMATCH",
    );
    clean(
        "reference",
        r#"
fn take(x: &u64) -> u64 { 1 }
pub fn main() -> u64 { let x = 3; let y = take(&x); y + 1 }
"#,
    );
    clean(
        "field_borrow",
        r#"
pub struct Holder { buf: own StringBuf[16], n: u64 }
pub fn take(h: own Holder) -> u64 {
  let n = &h.n;
  let x = h.buf.len();
  let Holder { buf, n } = h;
  buf.free();
  n + x
}
"#,
    );
    rejected(
        "generic_arg",
        r#"
pub struct Box[T] { value: T }
fn take(x: Box[u64]) -> u64 { 1 }
pub fn main(x: Box[i64]) -> u64 { take(x) }
"#,
        "E2001/TYPE_MISMATCH",
    );
    rejected(
        "array_length",
        r#"
fn take(a: Arr[u64, 2]) -> u64 { 1 }
pub fn main(a: Arr[u64, 3]) -> u64 { take(a) }
"#,
        "E2001/TYPE_MISMATCH",
    );
}

#[test]
fn unsuffixed_float_literals_use_the_declared_context() {
    clean(
        "float_context",
        r#"
pub fn main() -> f32 { let x: f32 = 2.5; x }
"#,
    );
    clean(
        "float_if",
        r#"
pub fn main(c: bool, x: f32) -> f32 { if c { 2.5 } else { x } }
"#,
    );
    rejected(
        "float_suffix",
        r#"
pub fn main() -> f32 { 2.5f64 }
"#,
        "E2001/LITERAL_MISMATCH",
    );
}

/// A mode is a use discipline, not part of the type's identity: `own u64` and
/// `own P` (a struct with no owned resources) are the same types as `u64` and
/// `P`. Treating them as distinct rejected `fn f(x: own u64) -> u64 { x }` and
/// `let q: P = take(P { .. })`, and made `Result[own T, E]` from a stdlib
/// generic unusable against a `Result[T, E]` binding.
#[test]
fn own_mode_of_a_resource_free_type_is_the_same_type() {
    clean(
        "own_scalar",
        r#"
pub fn take(x: own u64) -> u64 { x }
pub fn main() -> u64 { let y: u64 = take(3u64); y }
"#,
    );
    clean(
        "own_copy_struct",
        r#"
pub struct P { x: u64 }
pub fn take(p: own P) -> P { p }
pub fn main() -> u64 { let q: P = take(P { x: 3 }); q.x }
"#,
    );
    // A linear type still distinguishes the modes: `&T` is not `own T`.
    let (code, text) = run(
        "check",
        "borrowed_vs_own",
        r#"
pub struct P { x: u64 }
pub fn take(p: own P) -> u64 { p.x }
pub fn main() -> u64 { let q = P { x: 3 }; take(&q) }
"#,
    );
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("E2001"), "{text}");
}
