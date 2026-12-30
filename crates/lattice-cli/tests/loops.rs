//! `for` and `while` (SPEC §3.3).
//!
//! Two things are under test here. First the *contract* of a loop: the state
//! tuple, an invariant that must hold at entry and survive every assignment, and
//! an index that the body may not assign. Second that the loop *runs*.
//!
//! Both halves are now exercised: region capture is threaded by
//! `lattice_expand::sew` (see `DEVIATIONS.md` D-15 and `tests/regions.rs`), so a
//! loop that reads an outer value runs and must produce the value the arithmetic
//! says. Nothing here asserts a wrong answer.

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
    let dir = lattice_tool::scratch::base().join(format!("lat-loops-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

fn run(name: &str, src: &str, entry: &str, args: &[&str]) -> String {
    let p = scratch(name, src);
    let mut argv = vec!["run", p.to_str().unwrap(), "--entry", entry];
    for a in args {
        argv.push("--arg");
        argv.push(a);
    }
    let o = lat(&argv);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    stdout(&o).trim().to_string()
}

fn check(name: &str, src: &str) -> (i32, String) {
    let p = scratch(name, src);
    let o = lat(&["check", p.to_str().unwrap()]);
    (o.status.code().unwrap_or(-1), stdout(&o))
}

/// `for i in 0..n with (acc = 0)`: the guard `i < n` is what makes the read
/// `a[i]` provable, and it is available to the body's indexing obligations.
#[test]
fn a_for_loop_guard_makes_an_index_provable() {
    let src = r#"
pub fn total(a: Arr[u32, n], n: usize) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) {
    if i < n { acc = acc + a[i]; }
  };
  s
}
"#;
    let (code, out) = check("for_guard", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn a_for_loop_invariant_is_checked_at_each_assignment() {
    // `acc <= 0` holds at entry and is destroyed by `acc = acc + 1`, so the step
    // obligation is what rejects this — the assignment is where the path
    // conditions (the guard) live.
    let src = r#"
pub fn total(n: u64) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) inv(acc <= 0) { acc = acc + 1; };
  s
}
"#;
    let (code, out) = check("for_inv_step", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("for invariant is preserved"), "{out}");
}

#[test]
fn a_for_loop_state_keeps_its_type_bounds() {
    // The accumulator and induction variable are unsigned loop parameters.
    // Their ranges are needed to prove both the checked increment and the
    // inductive invariant; without them the solver can choose negative values.
    let src = r#"
pub fn count(n: u64) -> u64
  requires n <= 8
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) inv(acc == i) {
    acc = acc + 1;
  };
  s
}
"#;
    let (code, out) = check("for_state_ranges", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn a_for_loop_index_is_not_assignable() {
    let src = r#"
pub fn total(n: u64) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let s = for i in 0..n with (acc = 0) { i = i + 2; acc = acc + 1; };
  s
}
"#;
    let (code, out) = check("for_index", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("E3002"), "{out}");
    assert!(out.contains("not assignable"), "{out}");
}

/// §3.3 evaluates `lo`/`hi` once, so a loop whose bounds are expressions over
/// the state it also mutates must not re-evaluate them.
#[test]
fn a_for_loop_bound_is_evaluated_once() {
    let src = r#"
pub fn upto(n: u64) -> u64
  eff() cost(time <= 8 * (n + 1), work <= 8 * (n + 1), mem = 0)
{
  let (_, s) = for i in 0..n with (n0 = n, acc = 0) inv(n0 == n) { acc = acc + 1; };
  s
}
"#;
    let (code, out) = check("for_bound", src);
    assert_eq!(code, 0, "{out}");
}

/// `while (c) with (state) meas(m, LINEAR)` keeps the same contract.
#[test]
fn a_while_loop_invariant_is_checked_at_each_assignment() {
    let src = r#"
pub fn count(n: u64) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  let r = while (k > 0) with (k = n, i = 0) meas(k, LINEAR) inv(i == 0) {
    i = i + 1;
    k = k - 1;
  };
  i
}
"#;
    let (code, out) = check("while_inv", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("while invariant is preserved"), "{out}");
}

/// A `while` whose measure decreases is accepted. `count` also pins two defects
/// that used to make this fail: the state update recorded inside the body block
/// must survive the block's scope closing (otherwise the measure after the step
/// is the measure before it, and the loop is rejected as non-decreasing), and the
/// step is checked as a whole, so `i = i + 1; k = k - 1;` preserves `i + k == n`
/// even though the first assignment on its own does not.
#[test]
fn a_while_loop_with_a_decreasing_measure_is_accepted() {
    let src = r#"
pub fn count(n: u64) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  let r = while (k > 0) with (k = n, i = 0) meas(k, LINEAR) inv(i + k == n) {
    i = i + 1;
    k = k - 1;
  };
  i
}
"#;
    let (code, out) = check("while_count", src);
    assert_eq!(code, 0, "{out}");
}

/// A measure that grows is not a measure.
#[test]
fn a_while_measure_that_grows_is_rejected() {
    let src = r#"
pub fn spin(n: u64) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  while (k > 0) with (k = n) meas(k, LINEAR) inv(k >= 0) { k = k + 1; }
}
"#;
    let (code, out) = check("while_spin", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("while measure decreases"), "{out}");
}

/// A `fold` executes end to end: the exit value is typed by `done`, and the back
/// edge carries the state slots.
#[test]
fn a_fold_returns_its_done_value() {
    let src = r#"
pub fn pow10(n: u32) -> u64
  requires n <= 19
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (acc = 1, i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
    if i < n { next acc = acc * 10, i = i + 1; }
    else { done acc; }
  }
}
"#;
    assert_eq!(run("pow10", src, "pow10", &["3"]), "1000");
}

/// An `else if` chain installs its own terminator in the else region; the outer
/// `if` must not overwrite it with the join edge.
#[test]
fn an_else_if_chain_inside_a_fold_runs() {
    let src = r#"
pub fn gcd(x: u64, y: u64) -> u64
  requires x >= 1
  requires y >= 1
  eff() cost(time <= 8 * (x + y), work <= 8 * (x + y), mem = 0)
{
  fold (a = x, b = y) meas(a + b, LINEAR) inv(a >= 1 && b >= 1) init by lia {
    if a > b { next a = a - b, b = b; }
    else if b > a { next a = a, b = b - a; }
    else { done a; }
  }
}
"#;
    assert_eq!(run("gcd", src, "gcd", &["12", "18"]), "6");
    assert_eq!(run("gcd", src, "gcd", &["17", "5"]), "1");
}

/// `if`/`else` in value position: the join takes the selected arm's value.
#[test]
fn an_if_expression_returns_the_selected_arm() {
    let src = r#"
pub fn f(x: u64) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  if x > 3 { x + 1 } else { x }
}
"#;
    assert_eq!(run("if_expr", src, "f", &["5"]), "6");
}

/// §3.3 WhileExpr: `while (Expr)` and `while Expr` are the same production.
/// The §14.11 example `while true { … }` must parse as written.
#[test]
fn bare_and_parenthesised_while_conditions_are_identical() {
    let body = "  let mut i: u64 = 0;\n  while {COND} with (i = 0) meas (n - i, i) inv (i <= n) {\n    i = i + 1;\n  }\n  i\n";
    for cond in ["i < n", "(i < n)", "(i < n) && (n > 0)"] {
        let src = format!(
            "pub fn s(n: u64) -> u64\n  eff() cost(time <= 4 * (n + 1), work <= 4 * (n + 1), \
             mem = 0)\n{{\n{}}}\n",
            body.replace("{COND}", cond)
        );
        let p = scratch(&format!("while-{}", cond.len()), &src);
        let o = lat(&["check", p.to_str().unwrap()]);
        assert_eq!(o.status.code(), Some(0), "`while {cond}`: {}", stdout(&o));
    }
}

/// §2: `r"…"` and `r#"…"#` are verbatim `&'static str` literals.
#[test]
fn raw_strings_are_accepted_verbatim() {
    let src = "pub fn s() -> u64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  let x = r#\"a\"b\\n\"#;\n  1\n}\n";
    let p = scratch("raw-string", src);
    let o = lat(&["check", p.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
}

// ---------------------------------------------------------------------------
// D-64: an assignment to a local inside a branch or a loop body is state.
//
// The value the body wrote has to reach the join (`if`) or the next iteration
// (`while`/`for`). These tests never assert a wrong answer: each program's
// result is the one the source arithmetic gives, so a regression in the join or
// in the loop's carried parameters shows up as a wrong number, not as a pass.
// ---------------------------------------------------------------------------

/// The join of an `if` takes both arms' value for a local the branch assigns.
#[test]
fn an_assignment_inside_a_branch_reaches_the_join() {
    let src = r#"
pub fn f(x: u64) -> u64
  eff() cost(time <= 32, work <= 32, mem = 0)
{
  let mut n: u64 = 0;
  if x > 1 { n = n + 1; }
  let mut m: u64 = 0;
  if x > 2 { m = m + 10; } else { m = m + 1; }
  n * 10 + m
}
"#;
    assert_eq!(run("d64_if", src, "f", &["5"]), "20");
    assert_eq!(run("d64_if", src, "f", &["1"]), "1");
}

/// A `while` body's assignment is the next iteration's value: the head carries
/// it as a region parameter, so the guard and the code after the loop both see
/// what the body wrote.
#[test]
fn a_while_body_assignment_reaches_the_next_iteration() {
    let src = r#"
pub fn f(k: u64) -> u64
  eff() cost(time <= 16 * (k + 1), work <= 16 * (k + 1), mem = 0)
{
  let mut n: u64 = 0;
  while n < k {
    n = n + 1;
  }
  n
}
"#;
    assert_eq!(run("d64_while", src, "f", &["0"]), "0");
    assert_eq!(run("d64_while", src, "f", &["3"]), "3");
}

/// The same for `for`, including the loop's own `with (…)` slots: the carried
/// local and the declared slot advance together.
#[test]
fn a_for_body_assignment_is_loop_state() {
    let src = r#"
pub fn f(k: u64) -> u64
  eff() cost(time <= 16 * (k + 1), work <= 16 * (k + 1), mem = 0)
{
  let mut acc: u64 = 0;
  let c = for i in 0..k with (c = 0) {
    acc = acc + i;
    c = c + 1;
  };
  acc * 10 + c
}
"#;
    assert_eq!(run("d64_for", src, "f", &["4"]), "64");
}

/// A local assigned from *inside* an inner loop is still outer loop state: the
/// inner loop's exit parameter is what the outer back edge passes.
#[test]
fn an_inner_loop_writes_an_outer_accumulator() {
    let src = r#"
pub fn f(k: u64) -> u64
  eff() cost(time <= 64 * (k + 1), work <= 64 * (k + 1), mem = 0)
{
  let mut total: u64 = 0;
  for i in 0..k {
    let mut j: u64 = 0;
    while j < 2 {
      j = j + 1;
      total = total + 1;
    }
  }
  total
}
"#;
    assert_eq!(run("d64_nested", src, "f", &["3"]), "6");
}

/// The carried value is not always a scalar: a struct-valued local is copied
/// through the head parameter and the back edge.
#[test]
fn a_carried_local_may_be_an_aggregate() {
    let src = r#"
pub struct P { x: u64, y: u64 }

pub fn f(k: u64) -> u64
  eff() cost(time <= 32 * (k + 1), work <= 32 * (k + 1), mem = 0)
{
  let mut p = P { x: 0, y: 0 };
  let mut i: u64 = 0;
  while i < k {
    p = P { x: p.x + 1, y: p.y + 2 };
    i = i + 1;
  }
  p.x * 10 + p.y
}
"#;
    assert_eq!(run("d64_struct", src, "f", &["3"]), "36");
}

/// A body that re-declares the name with `let` is iteration-local, not state.
#[test]
fn a_shadowing_let_is_not_carried() {
    let src = r#"
pub fn f(k: u64) -> u64
  eff() cost(time <= 16 * (k + 1), work <= 16 * (k + 1), mem = 0)
{
  let mut n: u64 = 0;
  for i in 0..k {
    let n2: u64 = 5;
    n = n + n2;
  }
  n
}
"#;
    assert_eq!(run("d64_shadow", src, "f", &["3"]), "15");
}

/// `break`/`continue` are not supported in a `while`/`for` body at all (they
/// belong to `fold`'s `next` today), and that stays a rejection rather than a
/// silently mis-lowered loop: the exit edge would otherwise carry no state.
#[test]
fn loop_control_in_a_while_or_for_body_is_rejected() {
    let src = r#"
pub fn f(k: u64) -> u64
  eff() cost(time <= 16 * (k + 1), work <= 16 * (k + 1), mem = 0)
{
  let mut n: u64 = 0;
  for i in 0..k {
    if i == 1 { break; }
    n = n + 1;
  }
  n
}
"#;
    let (_, out) = check("d64_break", src);
    assert!(out.contains("outside a loop"), "{out}");
}

// -- The iterate form `for x in coll` (SPEC §3.3, DEVIATIONS D-119 Block 6).
//
// The parser desugars the form to the range fold
// `for __iter in 0..coll.len() { let x = coll[__iter]; … }`, so everything
// below is the range loop's behaviour wearing the iterate spelling: the
// canonical invariant discharges the index obligations, `len` is read once
// at entry, and the item binding is whatever an index expression binds.

#[test]
fn an_iterate_loop_sums_a_borrowed_vec() {
    let src = r#"
pub fn sum(data: &Vec[u8]) -> u64
  eff() cost(time <= 8 * (data.len() + 4), work <= 8 * (data.len() + 4), mem = 0)
{
  let mut s: u64 = 0;
  for x in data {
    s = s + x as u64;
  }
  s
}
"#;
    let (code, out) = check("iterate_vec_param", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn an_iterate_loop_runs_over_an_owned_vec_without_consuming_it() {
    // An `own` container is implicitly borrowed (§3.3): after the loop the
    // vector is still there to be measured and freed.
    let src = r#"
pub fn main() -> i64
  eff() cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut v: own Vec[u8] = Vec::new();
  v.push(5u8);
  v.push(7u8);
  let mut s: u64 = 0;
  for x in v {
    s = s + x as u64;
  }
  let n = v.len();
  v.free();
  if s == 12u64 && n == 2u64 { 0 } else { 1 }
}
"#;
    assert_eq!(run("iterate_own_local", src, "main", &[]), "0");
}

#[test]
fn an_iterate_loop_runs_over_a_borrowed_owned_vec() {
    // The leading `&` is dropped by the desugar: indexing already reads
    // through the borrow, so `for x in &v` and `for x in v` coincide.
    let src = r#"
pub fn main() -> i64
  eff() cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut v: own Vec[u8] = Vec::new();
  v.push(80u8);
  v.push(75u8);
  v.push(3u8);
  v.push(4u8);
  let mut s: u64 = 0;
  for x in &v {
    s = s + x as u64;
  }
  v.free();
  if s == 162u64 { 0 } else { 1 }
}
"#;
    assert_eq!(run("iterate_borrowed_local", src, "main", &[]), "0");
}

#[test]
fn an_iterate_loop_over_a_slice_parameter() {
    let src = r#"
pub fn sum(data: &[u8]) -> u64
  eff() cost(time <= 8 * (data.len() + 4), work <= 8 * (data.len() + 4), mem = 0)
{
  let mut s: u64 = 0;
  for x in data {
    s = s + x as u64;
  }
  s
}
"#;
    let (code, out) = check("iterate_slice_param", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn an_iterate_loop_over_an_arr_parameter() {
    let src = r#"
pub fn sum(data: &Arr[u8, 4]) -> u64
  eff() cost(time <= 8 * (data.len() + 4), work <= 8 * (data.len() + 4), mem = 0)
{
  let mut s: u64 = 0;
  for x in data {
    s = s + x as u64;
  }
  s
}
"#;
    let (code, out) = check("iterate_arr_param", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn an_iterate_loop_over_text_yields_chars() {
    // §3.3: text items are `char` — the typed binding is what pins it. (The
    // byte form this replaced was the D-119 gap, closed in Block 9.)
    let src = r#"
pub fn probe(s: &str) -> u64
  eff() cost(time <= 8 * (s.len() + 4), work <= 8 * (s.len() + 4), mem = 0)
{
  let mut t: u64 = 0;
  for c in s {
    let ch: char = c;
    t = t + ch as u32 as u64;
  }
  t
}
"#;
    let (code, out) = check("iterate_text_chars", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn text_items_are_codepoints_not_bytes() {
    // "héllo" is five chars and six bytes: the count is 5 and the sum is over
    // code points (104 + 233 + 108 + 108 + 111), so the bound the loop counts
    // against is the codepoint count, not `len()`.
    let src = r#"
pub fn main() -> u64
  eff() cost(time <= 65536, work <= 65536, mem = 0)
{
  let s: &str = "héllo";
  let mut n: u64 = 0;
  let mut sum: u64 = 0;
  for c in s {
    n = n + 1;
    sum = sum + c as u32 as u64;
  }
  n * 10000 + sum
}
"#;
    assert_eq!(run("text_codepoints", src, "main", &[]), "50664");
}

#[test]
fn an_empty_text_iterates_never() {
    let src = r#"
pub fn main() -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  let s: &str = "";
  let mut n: u64 = 0;
  for c in s {
    n = n + 1;
  }
  n
}
"#;
    assert_eq!(run("text_empty", src, "main", &[]), "0");
}

#[test]
fn an_owned_string_iterates_its_chars() {
    // An `own String` head is borrowed for the loop (never consumed), and its
    // items are codepoints: "aé€" — 97 + 233 + 8364 over three chars.
    let src = r#"
pub fn main() -> u64
  eff() cost(time <= 65536, work <= 65536, mem <= 1024)
{
  let text: own String = String::from_str("aé€");
  let mut n: u64 = 0;
  let mut sum: u64 = 0;
  for c in text {
    n = n + 1;
    sum = sum + c as u32 as u64;
  }
  text.free();
  n * 100000 + sum
}
"#;
    assert_eq!(run("text_owned_string", src, "main", &[]), "308694");
}

#[test]
fn a_byte_index_in_a_text_loop_still_reads_bytes() {
    // Indexing text is still by byte (§3.3/§4.3): inside a char loop `s[0]`
    // is the first *byte* (0xC3 of é), and the obligation is discharged from
    // the guard through `#chars(s) <= #len(s)`.
    let src = r#"
pub fn main() -> u64
  eff() cost(time <= 65536, work <= 65536, mem = 0)
{
  let s: &str = "é€";
  let mut n: u64 = 0;
  for c in s {
    let b: u8 = s[0];
    n = n + b as u64;
  }
  n
}
"#;
    assert_eq!(run("text_byte_index", src, "main", &[]), "390");
}

#[test]
fn a_text_loop_carries_with_state_and_an_invariant() {
    let src = r#"
pub fn main() -> u64
  eff() cost(time <= 65536, work <= 65536, mem = 0)
{
  let s: &str = "é€x";
  let r = for c in s with (acc = 0u64, k = 0u64) inv(acc == k) {
    acc = acc + 1;
    k = k + 1;
  };
  let (a, _b) = r;
  a
}
"#;
    assert_eq!(run("text_with_state", src, "main", &[]), "3");
}

#[test]
fn text_loops_nest_independently() {
    // The inner text loop's cursor is its own slot; the outer item binding
    // must not be disturbed by it (two chars, two chars: four bodies).
    let src = r#"
pub fn main() -> u64
  eff() cost(time <= 65536, work <= 65536, mem = 0)
{
  let s: &str = "é€";
  let mut total: u64 = 0;
  for a in s {
    for b in s {
      total = total + 1;
    }
  }
  total
}
"#;
    assert_eq!(run("text_nested", src, "main", &[]), "4");
}

#[test]
fn a_string_buf_still_iterates_bytes() {
    // `StringBuf` holds bytes (§3.3): its items stay `u8` — only
    // `&str`/`&String` iterate codepoints. The five-byte text therefore
    // takes five steps (char iteration would take two, and the `u8`
    // binding would not type-check against a `char` item).
    let src = r#"
pub fn main() -> u64
  eff() cost(time <= 65536, work <= 65536, mem <= 1024)
{
  let made: Result[own StringBuf[16], u64] = StringBuf::from_str("é€");
  match made {
    Ok(buf) => {
      let mut steps: u64 = 0;
      for byte in buf {
        let b: u8 = byte;
        steps = steps + 1;
      }
      buf.free();
      steps
    },
    Err(_) => 0u64,
  }
}
"#;
    assert_eq!(run("text_stringbuf_bytes", src, "main", &[]), "5");
}

#[test]
fn an_iterate_loop_binds_owned_elements_the_body_must_consume() {
    // The item binding is the index expression's binding: an `own` element
    // binds own, so the body frees it each iteration.
    let src = r#"
pub fn probe(v: &Vec[own Vec[u8]]) -> u64
  eff() cost(time <= 16 * (v.len() + 4), work <= 16 * (v.len() + 4), mem = 0)
{
  let mut s: u64 = 0;
  for a in v {
    let n = a.len();
    a.free();
    s = s + n as u64;
  }
  s
}
"#;
    let (code, out) = check("iterate_own_elements", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn an_iterate_loop_owned_element_left_unconsumed_is_a_leak() {
    let src = r#"
pub fn probe(v: &Vec[own Vec[u8]]) -> u64
  eff() cost(time <= 16 * (v.len() + 4), work <= 16 * (v.len() + 4), mem = 0)
{
  let mut s: u64 = 0;
  for a in v {
    let n = a.len();
    s = s + n as u64;
  }
  s
}
"#;
    let (code, out) = check("iterate_own_element_leak", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("LEAK"), "{out}");
}

#[test]
fn an_iterate_loop_carries_with_state_and_an_invariant() {
    let src = r#"
pub fn probe(data: &Vec[u8]) -> u64
  eff() cost(time <= 8 * (data.len() + 4), work <= 8 * (data.len() + 4), mem = 0)
{
  let s = for x in data with (acc = 0u64, k = 0u64) inv(acc == k) {
    acc = acc + 1;
    k = k + 1;
  };
  let (a, _b) = s;
  a
}
"#;
    let (code, out) = check("iterate_with_inv", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn the_iterate_element_is_not_in_scope_after_the_loop() {
    let src = r#"
pub fn probe(data: &Vec[u8]) -> u64
  eff() cost(time <= 8 * (data.len() + 4), work <= 8 * (data.len() + 4), mem = 0)
{
  let mut s: u64 = 0;
  for x in data {
    s = s + x as u64;
  }
  s + x as u64
}
"#;
    let (code, out) = check("iterate_element_scope", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("unknown name `x`"), "{out}");
}

#[test]
fn the_iterate_form_rejects_a_computed_collection() {
    // The desugar re-reads the head each iteration, so a call result would
    // re-evaluate; the refusal names the fix.
    let src = r#"
pub fn make() -> own Vec[u8]
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let mut v: own Vec[u8] = Vec::new();
  v.push(1u8);
  v
}

pub fn probe() -> u64
  eff() cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut s: u64 = 0;
  for x in make() {
    s = s + x as u64;
  }
  s
}
"#;
    let (code, out) = check("iterate_computed_head", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("needs a place"), "{out}");
}

#[test]
fn the_iterate_form_rejects_a_literal_head() {
    let src = r#"
pub fn probe() -> u64
  eff() cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let mut s: u64 = 0;
  for x in 42u64 {
    s = s + x;
  }
  s
}
"#;
    let (code, out) = check("iterate_literal_head", src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("needs a place"), "{out}");
}

#[test]
fn nested_iterate_loops_bind_their_own_elements() {
    // Each desugared index is fresh (keyed by the `for` span), so the inner
    // loop never captures the outer element or its index.
    let src = r#"
pub fn probe(grid: &Vec[&[u8]]) -> u64
  eff() cost(time <= 24 * (grid.len() + 4), work <= 24 * (grid.len() + 4), mem = 0)
{
  let mut s: u64 = 0;
  for row in grid {
    for x in row {
      s = s + x as u64;
    }
  }
  s
}
"#;
    let (code, out) = check("iterate_nested", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn an_iterate_loop_over_a_field_chain() {
    let src = r#"
pub struct Bag {
  pub items: own Vec[u8],
}

pub fn probe(b: &Bag) -> u64
  eff() cost(time <= 8 * (b.items.len() + 4), work <= 8 * (b.items.len() + 4), mem = 0)
{
  let mut s: u64 = 0;
  for x in b.items {
    s = s + x as u64;
  }
  s
}
"#;
    let (code, out) = check("iterate_field_chain", src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn an_iterate_loop_over_an_empty_collection_never_runs_its_body() {
    let src = r#"
pub fn main() -> i64
  eff() cost(time <= 65536, work <= 65536, mem <= 65536)
{
  let mut v: own Vec[u8] = Vec::new();
  let mut s: u64 = 0;
  for x in &v {
    s = s + x as u64;
  }
  v.free();
  if s == 0u64 { 0 } else { 1 }
}
"#;
    assert_eq!(run("iterate_empty", src, "main", &[]), "0");
}

#[test]
fn an_iterate_loop_over_a_mut_borrow_reads_its_elements() {
    let src = r#"
pub fn probe(v: &mut Vec[u8]) -> u64
  eff() cost(time <= 8 * (v.len() + 4), work <= 8 * (v.len() + 4), mem = 0)
{
  let mut t: u64 = 0;
  for c in v {
    t = t + c as u64;
  }
  t
}
"#;
    let (code, out) = check("iterate_mut_borrow", src);
    assert_eq!(code, 0, "{out}");
}

/// D-121: a `while` condition built from `&&` short-circuits through
/// its own eval/join regions. The loop branch must land on the region
/// the condition finished in; stamping it onto the head overwrote the
/// short-circuit branch and stranded the join value (`E5006` undefined
/// in the head, or a silently wrong answer for `cmp && bool`). Both
/// operand orders, plain and with a suspending op in the body.
#[test]
fn while_conjunction_conditions_run() {
    let plain = r#"pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  let mut i = 0u64;
  let mut ok = true;
  while ok && i < 3u64 {
    i += 1u64;
    if i == 2u64 { ok = false; }
  }
  if i == 2u64 { 7 } else { 3 }
}
"#;
    let p = scratch("while-and-plain", plain);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert!(o.status.success(), "VM run failed: {}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "7");

    let reversed_sleep = r#"pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  let mut i = 0u64;
  let mut ok = true;
  while i < 3u64 && ok {
    task::sleep(1000u64);
    i += 1u64;
    if i == 2u64 { ok = false; }
  }
  if i == 2u64 { 7 } else { 3 }
}
"#;
    let p = scratch("while-and-sleep", reversed_sleep);
    let o = lat(&["run", p.to_str().unwrap()]);
    assert!(o.status.success(), "VM run failed: {}", stdout(&o));
    assert_eq!(stdout(&o).trim(), "7");

    let exe = p.with_file_name("while-and-sleep-native");
    let o = lat(&[
        "build",
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
        p.to_str().unwrap(),
    ]);
    assert!(o.status.success(), "native build failed: {}", stdout(&o));
    let ran = Command::new(&exe).output().expect("run native");
    assert_eq!(ran.status.code(), Some(7), "native exit: {ran:?}");
}
