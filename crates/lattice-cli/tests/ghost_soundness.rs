//! Ghost-fact soundness across lexical shadowing, branches, loops and contracts.
//!
//! These are negative controls as well as positive ones: a valid postcondition
//! must not be used to hide a stale fact that would also prove a false one.

use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn check(name: &str, src: &str) -> (i32, String) {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-ghost-soundness-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    let out = lat(&["check", path.to_str().unwrap(), "--json"]);
    (out.status.code().unwrap_or(-1), stdout(&out))
}

fn clean(name: &str, src: &str) {
    let (code, out) = check(name, src);
    assert_eq!(code, 0, "{out}");
}

/// How many operational checks the emitted IR guards with a runtime trap
/// (`lat build --target llvm-ir`, counting `call …@lat_trap_…`).
fn trap_sites(name: &str, src: &str) -> usize {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-ghost-soundness-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    let ir = path.with_extension("ll");
    std::fs::write(&path, src).unwrap();
    let out = lat(&[
        "build",
        path.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        ir.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
    std::fs::read_to_string(&ir)
        .expect("read IR")
        .lines()
        .filter(|line| line.contains("= call ") && line.contains("@lat_trap_"))
        .count()
}

fn rejected(name: &str, src: &str, diagnostic: &str) {
    let (code, out) = check(name, src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains(diagnostic), "{out}");
}

fn run_entry(name: &str, src: &str, entry: &str, args: &[&str]) -> (i32, String) {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-ghost-soundness-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    let mut argv: Vec<String> = vec![
        "run".to_string(),
        "--entry".to_string(),
        entry.to_string(),
        path.to_str().unwrap().to_string(),
    ];
    for arg in args {
        argv.push(format!("--arg={arg}"));
    }
    let argv: Vec<&str> = argv.iter().map(|a| a.as_str()).collect();
    let out = lattice_tool::driver::with_driver(BIN, |d| {
        d.run(&argv, &[], None).into_output()
    });
    (
        out.status.code().unwrap_or(-1),
        format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        ),
    )
}

fn run_main(name: &str, src: &str) -> (i32, String) {
    run_entry(name, src, "main", &[])
}

fn assert_runtime_trap(name: &str, src: &str, entry: &str, args: &[&str]) {
    let (code, out) = run_entry(name, src, entry, args);
    assert_ne!(code, 0, "{out}");
    assert!(out.contains("checked arithmetic"), "{out}");
}

#[test]
fn shadow_initializers_do_not_make_circular_equalities() {
    let good = r#"
pub fn good() -> ret: u64
  ensures ret == 1
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let x = 0;
  let x = x + 1;
  x
}
"#;
    let bad = good
        .replace("ensures ret == 1", "ensures ret == 0")
        .replace("fn good", "fn bad");
    clean("self-init-good", good);
    rejected("self-init-bad", &bad, "E2002");
}

#[test]
fn repeated_shadowing_keeps_each_binding_distinct() {
    let good = r#"
pub fn good() -> ret: u64
  ensures ret == 2
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let x = 0;
  let x = x + 1;
  let x = x + 1;
  x
}
"#;
    let bad = good
        .replace("ensures ret == 2", "ensures ret == 1")
        .replace("fn good", "fn bad");
    clean("repeat-good", good);
    rejected("repeat-bad", &bad, "E2002");
}

#[test]
fn a_nested_block_assignment_replaces_the_old_fact() {
    let good = r#"
pub fn good() -> ret: u64
  ensures ret == 1
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut x = 0;
  { x = 1; }
  x
}
"#;
    let bad = good
        .replace("ensures ret == 1", "ensures ret == 0")
        .replace("fn good", "fn bad");
    clean("nested-assign-good", good);
    rejected("nested-assign-bad", &bad, "E2002");
}

#[test]
fn branch_joins_use_only_facts_on_continuing_paths() {
    let good = r#"
pub fn good() -> ret: u64
  ensures ret == 1
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut x = 0;
  if true { x = 1; }
  x
}
"#;
    let bad = good
        .replace("ensures ret == 1", "ensures ret == 0")
        .replace("fn good", "fn bad");
    clean("branch-literal-good", good);
    rejected("branch-literal-bad", &bad, "E2002");

    let both = r#"
pub fn good(c: bool) -> ret: u64
  ensures ret == 1
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut x = 0;
  if c { x = 1; } else { x = 1; }
  x
}
"#;
    clean("branch-common-good", both);
    rejected(
        "branch-common-bad",
        &both
            .replace("ensures ret == 1", "ensures ret == 0")
            .replace("fn good", "fn bad"),
        "E2002",
    );

    let one_arm = both.replace(" else { x = 1; }", "");
    rejected(
        "branch-one-arm-bad",
        &one_arm
            .replace("ensures ret == 1", "ensures ret == 0")
            .replace("fn good", "fn bad"),
        "E2002",
    );
}

#[test]
fn ensures_parameters_denote_entry_values_when_shadowed() {
    let bad = r#"
pub fn f(x: u64) -> ret: u64
  ensures ret == x
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let x = 1;
  1
}
"#;
    rejected("contract-shadow-bad", bad, "E2002");

    let good = r#"
pub fn f(x: u64) -> ret: u64
  requires x == 1
  ensures ret == x
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  {
    let x = 2;
  }
  1
}
"#;
    clean("contract-shadow-good", good);
}

#[test]
fn entry_ensures_array_lengths_survive_assignment_joins() {
    let straight = r#"
pub fn f(a: &Arr[u8, 2]) -> ret: u64
  requires forall(i: Nat, j: Nat) => i <= j && j < 2 -> a[i] <= a[j]
  ensures ret == a.len()
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  a = &Arr::from_static("ba");
  a.len()
}
"#;
    clean("entry-ensures-array-straight-good", straight);
    rejected(
        "entry-ensures-array-straight-bad",
        &straight.replace("  a.len()\n}", "  0\n}"),
        "E2002",
    );

    let branch = straight
        .replace(
            "pub fn f(a: &Arr[u8, 2])",
            "pub fn f(a: &Arr[u8, 2], flag: bool)",
        )
        .replace(
            "  a = &Arr::from_static(\"ba\");",
            "  if flag { a = &Arr::from_static(\"ba\"); } else { };",
        );
    clean("entry-ensures-array-branch-good", &branch);
    rejected(
        "entry-ensures-array-branch-bad",
        &branch.replace("  a.len()\n}", "  0\n}"),
        "E2002",
    );

    let matched = branch.replace(
        "  if flag { a = &Arr::from_static(\"ba\"); } else { };",
        "  match flag {\n    true => { a = &Arr::from_static(\"ba\"); },\n    false => {},\n  }",
    );
    clean("entry-ensures-array-match-good", &matched);
    rejected(
        "entry-ensures-array-match-bad",
        &matched.replace("  a.len()\n}", "  0\n}"),
        "E2002",
    );
}

#[test]
fn entry_ensures_survives_handler_assignment_join() {
    let source = r#"
pub fn choice(c: bool) -> Result[u64, u64]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  if c { Ok(1) } else { Err(0) }
}
pub fn f(x: u64, c: bool) -> ret: u64
  requires x == 1
  ensures ret == x
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let y = try choice(c) else |e| { x = 2; 1 };
  1
}
"#;
    clean("entry-ensures-try-good", source);
    rejected(
        "entry-ensures-try-bad",
        &source.replace("  requires x == 1\n", ""),
        "E2002",
    );
    rejected(
        "entry-ensures-try-false-bad",
        &source.replace("ensures ret == x", "ensures ret == 2"),
        "E2002",
    );
}

#[test]
fn assignments_do_not_reuse_entry_contract_identities() {
    let good = r#"
pub fn f(x: u64) -> ret: u64
  requires x == 1
  ensures ret == x
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  x = 1;
  1
}
"#;
    clean("assign-entry-contract-good", good);
    rejected(
        "assign-entry-contract-bad",
        &good.replace("  requires x == 1\n", ""),
        "E2002",
    );

    let quantified = r#"
pub fn ordered[const n: Nat](a: &Arr[u8, n]) -> ret: u64
  requires forall(i: Nat, j: Nat) => i <= j && j < n -> a[i] <= a[j]
  ensures ret == a.len()
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a.len()
}
pub fn g(a: &Arr[u8, 2], b: &Arr[u8, 2]) -> u64
  requires forall(i: Nat, j: Nat) => i <= j && j < 2 -> a[i] <= a[j]
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  a = b;
  ordered(a)
}
"#;
    rejected("assign-quantified-contract-bad", quantified, "E2002");
    let quantified_good = quantified.replace(
        "  requires forall(i: Nat, j: Nat) => i <= j && j < 2 -> a[i] <= a[j]\n",
        "  requires forall(i: Nat, j: Nat) => i <= j && j < 2 -> a[i] <= a[j]\n  requires forall(i: Nat, j: Nat) => i <= j && j < 2 -> b[i] <= b[j]\n",
    );
    clean("assign-quantified-contract-good", &quantified_good);
    rejected(
        "assign-quantified-after-shadow-bad",
        &quantified.replace(
            "  a = b;\n",
            "  { let a = &Arr::from_static(\"ab\"); }\n  a = b;\n",
        ),
        "E2002",
    );

    let branch = |src: &str| {
        src.replace(
            "pub fn g(a: &Arr[u8, 2], b: &Arr[u8, 2])",
            "pub fn g(a: &Arr[u8, 2], b: &Arr[u8, 2], flag: bool)",
        )
        .replace("  a = b;\n", "  if flag { a = b; } else { };\n")
    };
    rejected("assign-quantified-branch-bad", &branch(quantified), "E2002");
    let common = quantified_good
        .replace(
            "pub fn g(a: &Arr[u8, 2], b: &Arr[u8, 2])",
            "pub fn g(a: &Arr[u8, 2], b: &Arr[u8, 2], flag: bool)",
        )
        .replace("  a = b;\n", "  if flag { a = b; } else { a = b; };\n");
    clean("assign-quantified-branch-good", &common);

    let mixed = quantified_good
        .replace("b: &Arr[u8, 2])", "b: &Arr[u8, 2], c: &Arr[u8, 2])")
        .replace("b[i] <= b[j]", "c[i] <= c[j]")
        .replace(
            "  a = b;\n",
            "  a = c;\n  {\n    a = b;\n    let a = &Arr::from_static(\"ba\");\n  }\n",
        );
    rejected("assign-quantified-mixed-scope-bad", &mixed, "E2002");
    clean(
        "assign-quantified-mixed-scope-good",
        &mixed.replace("c[i] <= c[j]", "b[i] <= b[j]"),
    );
}

#[test]
fn assignment_definitions_do_not_escape_loop_bodies() {
    let bad = r#"
pub fn ordered[const n: Nat](a: &Arr[u8, n]) -> ret: u64
  requires forall(i: Nat, j: Nat) => i <= j && j < n -> a[i] <= a[j]
  ensures ret == a.len()
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a.len()
}
pub fn g() -> u64
  eff() cost(time <= 100, work <= 100, mem = 0)
{
  let mut a = &Arr::from_static("ba");
  let b = &Arr::from_static("ab");
  let r = for i in 0..0 with (acc = 0) {
    a = b;
    acc = acc + 1;
  };
  ordered(a)
}
"#;
    rejected("assign-loop-static-alias-bad", bad, "E2002");
    let good = bad
        .replace("  let r = for", "  a = b;\n  let r = for")
        .replace("    a = b;\n", "");
    clean("assign-loop-static-alias-good", &good);
}

#[test]
fn loop_state_updates_do_not_use_shadowed_local_names() {
    let src = r#"
pub fn spin(n: u64) -> u64
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{
  while (k > 1) with (k = n) meas(k, LINEAR) inv(true) {
    let mut k = k + 1;
    k = k - 2;
  }
  0
}
"#;
    rejected("loop-shadow-bad", src, "while measure decreases");
}

#[test]
fn assertions_are_proved_before_their_facts_are_assumed() {
    let false_assert = r#"
pub fn f() -> ret: u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  assert false;
  0
}
"#;
    rejected("assert-false", false_assert, "E2002");

    let nonlinear = r#"
pub fn f(x: u64) -> ret: u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  assert x * x == 1;
  x
}
"#;
    rejected("assert-nonlinear", nonlinear, "E4003");

    let true_assert = false_assert.replace("assert false", "assert true");
    clean("assert-true", &true_assert);
}

#[test]
fn a_shadowed_next_target_is_not_silently_ignored() {
    let src = r#"
pub fn f(n: u32) -> u32
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  fold (i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
    let i = i + 1;
    next i = i + 1;
  }
}
"#;
    rejected("fold-next-shadow", src, "NOT_STATE");
}

#[test]
fn match_joins_keep_common_facts_and_execute_phis() {
    let good = r#"
pub fn f(c: bool) -> ret: u64
  ensures ret == 1
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut x = 0;
  match c {
    true => { x = 1; },
    false => { x = 1; },
  }
  x
}
"#;
    clean("match-common-good", good);
    rejected(
        "match-one-arm-bad",
        &good
            .replace("false => { x = 1; },", "false => {},")
            .replace("ensures ret == 1", "ensures ret == 0"),
        "E2002",
    );
    rejected(
        "match-conflicting-bad",
        &good.replace("false => { x = 1; },", "false => { x = 2; },"),
        "E2002",
    );

    let runtime = r#"
pub fn main() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let c = false;
  let mut x = 0;
  match c {
    true => { x = 1; },
    false => { x = 2; },
  }
  x
}
"#;
    let (code, out) = run_main("match-phi-runtime", runtime);
    assert_eq!(code, 0, "{out}");
    assert_eq!(out.trim(), "2", "{out}");
}

#[test]
fn try_joins_do_not_inherit_handler_facts() {
    let bad = r#"
pub fn choice(c: bool) -> Result[u64, u64]
  eff() cost(time <= 4, work <= 4, mem = 0)
{
  if c { Ok(1) } else { Err(2) }
}
pub fn f(c: bool) -> ret: u64
  ensures ret == 1
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut x = 0;
  let y = try choice(c) else |e| { x = 1; 1 };
  x
}
"#;
    // The success path still has x = 0; the handler's x = 1 must not be
    // inherited by that path.
    rejected("try-handler-fact-bad", bad, "E2002");
    clean(
        "try-common-fact-good",
        &bad.replace("let mut x = 0", "let mut x = 1"),
    );
}

#[test]
fn unsupported_function_contracts_fail_closed() {
    let nonlinear_ensures = r#"
pub fn f(x: u64) -> ret: u64
  ensures ret == x * x
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  x
}
"#;
    rejected("nonlinear-ensures", nonlinear_ensures, "E2002");
    let nonlinear_requires = nonlinear_ensures.replace(
        "ensures ret == x * x",
        "requires x * x >= 0\n  ensures ret == x",
    );
    rejected("nonlinear-requires", &nonlinear_requires, "E2002");

    let linear = r#"
pub fn f(x: u64) -> ret: u64
  requires x >= 0
  ensures ret == x
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  x
}
"#;
    clean("linear-contracts-good", linear);
}

#[test]
fn unsupported_runtime_proof_expressions_fail_closed() {
    for (name, condition) in [
        ("runtime-forall", "forall(x: Nat) => x == x"),
        ("runtime-implication", "(true -> false)"),
    ] {
        let source = format!(
            r#"
pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{{
  assert {condition};
  0
}}
pub fn main() -> i64 {{ 0 }}
"#
        );
        rejected(name, &source, "UNPROVABLE");
    }
}

#[test]
fn negated_contract_connectives_require_an_actual_proof() {
    let source = |ensures: &str| {
        format!(
            r#"
pub fn f() -> ret: u64
  ensures {ensures}
  eff() cost(time <= 8, work <= 8, mem = 0)
{{
  0
}}
"#
        )
    };
    clean("iff-true-good", &source("false <-> false"));
    clean("iff-negated-good", &source("!(true <-> false)"));
    rejected("iff-false-bad", &source("true <-> false"), "E2002");
    rejected(
        "iff-negated-false-bad",
        &source("!(false <-> false)"),
        "E2002",
    );
    clean("ne-negated-good", &source("!(1 != 1)"));
    rejected("ne-false-bad", &source("1 != 1"), "E2002");
    rejected("eq-negated-false-bad", &source("!(1 == 1)"), "E2002");

    let bad_swap = include_str!("../../../corpus/suite1_4/swap.lat").replace(
        "ensures ret[i] == arr[j] && ret[j] == arr[i]",
        "ensures ret[i] == arr[i]",
    );
    rejected("false-swap-ensures", &bad_swap, "E2002");
}

#[test]
fn unsupported_loop_clauses_fail_closed() {
    let nonlinear_measure = r#"
pub fn f(n: u32) -> u32
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  fold (i = 0) meas(i * i, LINEAR) inv(true) init by lia {
    done i;
  }
}
"#;
    rejected(
        "nonlinear-loop-measure",
        nonlinear_measure,
        "fold measure is not linear",
    );
    let nonlinear_invariant = nonlinear_measure
        .replace("meas(i * i, LINEAR)", "meas(1, LINEAR)")
        .replace("inv(true)", "inv(i * i < 0)");
    rejected(
        "nonlinear-loop-invariant",
        &nonlinear_invariant,
        "fold invariant is not in the linear fragment",
    );
    let nonlinear_update = r#"
pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  fold (acc = 2, i = 0) inv(acc >= 1) init by lia {
    next acc = acc * i, i = i + 1;
    done acc;
  }
}
"#;
    // The product-aware `cong` path reaches this false update and rejects it
    // with the more precise nonlinear diagnostic rather than skipping it.
    rejected("nonlinear-loop-update", nonlinear_update, "NONLINEAR");

    let linear = r#"
pub fn count(n: u32) -> u32
  eff() cost(time <= 2 * (n + 1), work <= 2 * (n + 1), mem = 0)
{
  fold (i = 0) meas(n - i, LINEAR) inv(i <= n) init by lia {
    if i < n { next i = i + 1; } else { done i; }
  }
}
"#;
    clean("linear-loop-good", linear);
}

#[test]
fn checked_arithmetic_uses_operand_bounds_not_its_own_range() {
    let false_add = r#"
pub fn f(a: u64) -> u64
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a + 1
}
"#;
    clean("checked-false-add", false_add);
    assert_runtime_trap(
        "checked-false-add-trap",
        false_add,
        "f",
        &["18446744073709551615"],
    );

    let guarded_add = false_add.replace(
        "pub fn f(a: u64) -> u64\n",
        "pub fn f(a: u64) -> u64\n  requires a < 10\n",
    );
    clean("checked-guarded-add", &guarded_add);

    let false_multiply = r#"
pub fn f(a: u64, b: u64) -> u64
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a * b
}
"#;
    clean("checked-false-multiply", false_multiply);
    assert_runtime_trap(
        "checked-false-multiply-trap",
        false_multiply,
        "f",
        &["18446744073709551615", "2"],
    );

    let guarded_multiply = r#"
pub fn f(a: u64) -> u64
  requires a < 10
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a * 2
}
"#;
    clean("checked-guarded-multiply", guarded_multiply);

    let signed_underflow = r#"
pub fn f(a: i64) -> i64
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a - 1
}
"#;
    clean("checked-signed-underflow", signed_underflow);
    assert_runtime_trap(
        "checked-signed-underflow-trap",
        signed_underflow,
        "f",
        &["-9223372036854775808"],
    );

    let negation = r#"
pub fn f(a: i64) -> i64
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  -a
}
"#;
    clean("checked-negation-min", negation);
    assert_runtime_trap(
        "checked-negation-min-trap",
        negation,
        "f",
        &["-9223372036854775808"],
    );
    let guarded_negation = negation.replace(
        "pub fn f(a: i64) -> i64\n",
        "pub fn f(a: i64) -> i64\n  requires a > i64::MIN\n",
    );
    clean("checked-guarded-negation", &guarded_negation);
}

#[test]
fn midpoint_checked_add_has_a_sound_regression() {
    let source = |update: &str| {
        format!(
            r#"
pub fn f(n: usize) -> usize
  requires n <= 100
  eff() cost(time <= 16 * (n + 1), work <= 16 * (n + 1), mem = 0)
{{
  fold (lo = 0, hi = n) meas(hi - lo, HALF) inv(lo <= hi && hi <= n) init by lia {{
    if lo < hi {{
      let m = lo + (hi - lo) / 2;
      next lo = {update}, hi = hi;
    }} else {{ done n; }}
  }}
}}
"#
        )
    };
    clean("midpoint-checked-add-good", &source("m + 1"));
    rejected(
        "midpoint-checked-add-bad",
        &source("m + 2"),
        "fold invariant is preserved",
    );
}

#[test]
fn sum_to_linear_invariant_rejects_an_unbounded_update() {
    let source = |update: &str| {
        format!(
            r#"
pub fn sum_to(n: u32) -> u64
  eff() cost(time <= 4 * (n + 1), work <= 4 * (n + 1), mem = 0)
{{
  fold (acc = 0, i = 0) meas(n - i, LINEAR) inv(i <= n && acc <= 4294967295 * i) init by lia {{
    if i < n {{ next acc = {update}, i = i + 1; }}
    else {{ done acc; }}
  }}
}}
"#
        )
    };
    clean("sum-to-invariant-good", &source("acc + i"));
    rejected(
        "sum-to-invariant-bad",
        &source("acc + i + 4294967295"),
        "fold invariant is preserved",
    );
}

#[test]
fn literal_division_uses_the_actual_truncating_sign() {
    let signed = |name: &str, expected: &str| {
        format!(
            r#"
pub fn {name}() -> ret: i64
  ensures ret == {expected}
  eff() cost(time <= 2, work <= 2, mem = 0)
{{
  let a: i64 = -3;
  a / 2
}}
"#
        )
    };
    clean("literal-negative-division-good", &signed("good", "-1"));
    rejected(
        "literal-negative-division-floor-bad",
        &signed("bad", "-2"),
        "E2002",
    );

    let unsigned = |name: &str, expected: &str| {
        format!(
            r#"
pub fn {name}() -> ret: u64
  ensures ret == {expected}
  eff() cost(time <= 2, work <= 2, mem = 0)
{{
  let a: u64 = 3;
  a / 2
}}
"#
        )
    };
    clean("literal-positive-division-good", &unsigned("good", "1"));
    rejected(
        "literal-positive-division-floor-bad",
        &unsigned("bad", "2"),
        "E2002",
    );
}

#[test]
fn division_facts_respect_the_numerator_sign() {
    let unsigned_false = r#"
pub fn bad(a: u64) -> ret: u64
  requires a >= 0
  ensures ret == 100
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a / 2
}
"#;
    rejected("division-false-unsigned", unsigned_false, "E2002");

    let signed_false = r#"
pub fn bad(a: i64) -> ret: i64
  requires a == -1
  ensures ret == -1
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a / 2
}
"#;
    rejected("division-false-signed", signed_false, "E2002");

    let signed_true = signed_false
        .replace("fn bad", "fn good")
        .replace("ensures ret == -1", "ensures ret == 0");
    clean("division-true-signed", &signed_true);

    let min_true = signed_true
        .replace("a == -1", "a == i64::MIN")
        .replace("ensures ret == 0", "ensures ret == -4611686018427387904");
    clean("division-true-signed-min", &min_true);
    let min_false = min_true.replace("ensures ret == -4611686018427387904", "ensures ret == 0");
    rejected("division-false-signed-min", &min_false, "E2002");

    let unknown_sign = r#"
pub fn bad(a: i64) -> ret: i64
  ensures ret == 0
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a / 2
}
"#;
    rejected("division-false-unknown-sign", unknown_sign, "E2002");
}

#[test]
fn direct_call_contracts_cover_scalar_tuple_and_struct_results() {
    clean(
        "direct-call-scalar",
        r#"
pub fn g() -> ret: u64
  ensures ret == 7
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  7
}
pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let x = g();
  x + x
}
"#,
    );
    clean(
        "direct-call-tuple",
        r#"
pub fn pair() -> (u64, u64)
  ensures ret.0 == 1 && ret.1 == 2
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  (1, 2)
}
pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let (a, b) = pair();
  a + b + a
}
"#,
    );
    clean(
        "direct-call-struct",
        r#"
pub struct P { a: u64 }
pub fn mk() -> P
  ensures ret.a == 1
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

#[test]
fn direct_call_contracts_keep_preconditions_and_overflow_checks() {
    let source = r#"
pub fn id(x: u64) -> ret: u64
  requires x == 7
  ensures ret == x
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  x
}
pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let y = id(7);
  y + y
}
"#;
    clean("direct-call-requires-good", source);
    rejected(
        "direct-call-requires-bad",
        &source.replace("id(7)", "id(8)"),
        "requires of id",
    );

    let overflow = r#"
pub fn g() -> ret: u64
  ensures ret == u64::MAX
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  18446744073709551615
}
pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let x = g();
  x + x
}
"#;
    clean("direct-call-overflow-bad", overflow);
    assert_runtime_trap("direct-call-overflow-trap", overflow, "f", &[]);
}

#[test]
fn direct_call_contracts_cover_immediate_arithmetic_operands() {
    let source = r#"
pub fn id(x: u64) -> ret: u64
  requires x == 7
  ensures ret == x
  eff() cost(time <= 2, work <= 2, mem = 0)
{ x }
pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  id(7) + id(7) + 28
}
"#;
    clean("direct-call-immediate-good", source);
    rejected(
        "direct-call-immediate-requires-bad",
        &source.replace("id(7)", "id(8)"),
        "requires of id",
    );
    let immediate_overflow = source.replace("+ 28", "+ 18446744073709551615");
    clean("direct-call-immediate-overflow-bad", &immediate_overflow);
    assert_runtime_trap(
        "direct-call-immediate-overflow-trap",
        &immediate_overflow,
        "f",
        &[],
    );
}

#[test]
fn direct_call_contracts_substitute_inferred_const_generics() {
    let source = r#"
pub fn len_is_n[const n: Nat](a: &Arr[u8, n]) -> ret: u64
  requires n >= 1
  ensures ret == n
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a.len()
}
pub fn f() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let x = len_is_n(&Arr::from_static("abcd"));
  x + x
}
"#;
    clean("direct-call-const-generic", source);
    rejected(
        "direct-call-const-generic-bad",
        &source.replace("\"abcd\"", "\"\""),
        "requires of len_is_n",
    );
}

#[test]
fn direct_call_static_array_requirements_use_actual_contents() {
    let direct = r#"
pub fn ordered[const n: Nat](a: &Arr[u8, n]) -> ret: u64
  requires forall(i: Nat, j: Nat) => i <= j && j < n -> a[i] <= a[j]
  ensures ret == a.len()
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a.len()
}
pub fn g() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  ordered(&Arr::from_static(@)) + 1
}
"#
    .replace("@", "\"ab\"");
    clean("direct-call-static-array-good", &direct);
    rejected(
        "direct-call-static-array-bad",
        &direct.replace("\"ab\"", "\"ba\""),
        "E2002",
    );

    let local = r#"
pub fn ordered[const n: Nat](a: &Arr[u8, n]) -> ret: u64
  requires forall(i: Nat, j: Nat) => i <= j && j < n -> a[i] <= a[j]
  ensures ret == a.len()
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a.len()
}
pub fn g() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let a = &Arr::from_static("ab");
  ordered(a) + 1
}
"#;
    clean("direct-call-static-array-local-good", local);

    let shadowed = r#"
pub fn ordered[const n: Nat](a: &Arr[u8, n]) -> ret: u64
  requires forall(i: Nat, j: Nat) => i <= j && j < n -> a[i] <= a[j]
  ensures ret == a.len()
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a.len()
}
pub fn g() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let a = &Arr::from_static("ab");
  let a = &Arr::from_static(@);
  ordered(a) + 1
}
"#;
    clean(
        "direct-call-static-array-shadow-good",
        &shadowed.replace("@", "\"ab\""),
    );
    rejected(
        "direct-call-static-array-shadow-bad",
        &shadowed.replace("@", "\"ba\""),
        "E2002",
    );
}

#[test]
fn direct_call_tail_checks_requires_and_versions_quantified_assumptions() {
    let good = r#"
pub fn ordered[const n: Nat](a: &Arr[u8, n]) -> ret: u64
  requires forall(i: Nat, j: Nat) => i <= j && j < n -> a[i] <= a[j]
  ensures ret == a.len()
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  a.len()
}
pub fn g(a: &Arr[u8, 2], b: &Arr[u8, 2]) -> u64
  requires forall(i: Nat, j: Nat) => i <= j && j < 2 -> a[i] <= a[j]
  requires forall(i: Nat, j: Nat) => i <= j && j < 2 -> b[i] <= b[j]
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let a = b;
  ordered(a)
}
"#;
    clean("direct-call-tail-shadow-good", good);
    let bad = good.replace(
        "  requires forall(i: Nat, j: Nat) => i <= j && j < 2 -> b[i] <= b[j]\n",
        "",
    );
    rejected("direct-call-tail-shadow-bad", &bad, "E2002");
}

fn normative_bin_search_source() -> &'static str {
    r#"
pub fn bin_search[const n: Nat](sorted: &Arr[u64, n], key: u64)
    -> ans: Option[Fin[n]]
  requires forall(a: Nat, b: Nat) => a <= b && b < n -> sorted[a] <= sorted[b]
  ensures forall(k: Fin[n]) => (ans == Some(k) -> sorted[k] == key)
       && (ans == None -> sorted[k] != key)
  eff() cost(time <= 8 * (bitlen(n) + 1) + 4, work <= 8 * (bitlen(n) + 1) + 4, mem = 0)
{
  let len = sorted.len();
  fold (lo = 0, hi = len)
    meas(hi - lo, HALF)
    inv(lo <= hi && hi <= n && forall(k: Nat) => (k < n && (k < lo || hi <= k)) -> sorted[k] != key)
    init by lia; cong
  {
    if lo < hi {
      let m = mid(lo, hi);
      match sorted[m].cmp(&key) {
        Ordering::Less => { next lo = m + 1, hi = hi; }
        Ordering::Equal => { done Some(m); }
        Ordering::Greater => { next lo = lo, hi = m; }
      }
    } else { done None; }
  }
}
"#
}

#[test]
fn normative_bin_search_two_sided_contract_is_proved_and_checked() {
    let source = normative_bin_search_source();
    clean("normative-bin-search", source);
    rejected(
        "normative-bin-search-false-ensures",
        &source.replace(
            "(ans == Some(k) -> sorted[k] == key)",
            "(ans == Some(k) -> sorted[k] != key)",
        ),
        "E2002",
    );
}

#[test]
fn normative_bin_search_requested_spellings_are_proved() {
    let base = normative_bin_search_source();
    let exact = base
        .replace("sorted[m].cmp(&key)", "sorted[m].cmp(key)")
        .replace("Ordering::Less", "Ordering::Lt")
        .replace("Ordering::Equal", "Ordering::Eq")
        .replace("Ordering::Greater", "Ordering::Gt");
    clean("normative-bin-search-lt-cmp-value", &exact);

    let exact_borrowed = base
        .replace("Ordering::Less", "Ordering::Lt")
        .replace("Ordering::Equal", "Ordering::Eq")
        .replace("Ordering::Greater", "Ordering::Gt");
    clean("normative-bin-search-lt-cmp-borrowed", &exact_borrowed);

    let canonical_value = base.replace("sorted[m].cmp(&key)", "sorted[m].cmp(key)");
    clean("normative-bin-search-less-cmp-value", &canonical_value);
}

#[test]
fn normative_bin_search_false_and_missing_invariants_fail_closed() {
    let base = normative_bin_search_source();
    let exact = base
        .replace("sorted[m].cmp(&key)", "sorted[m].cmp(key)")
        .replace("Ordering::Less", "Ordering::Lt")
        .replace("Ordering::Equal", "Ordering::Eq")
        .replace("Ordering::Greater", "Ordering::Gt");
    rejected(
        "normative-bin-search-lt-false-ensures",
        &exact.replace(
            "(ans == Some(k) -> sorted[k] == key)",
            "(ans == Some(k) -> sorted[k] != key)",
        ),
        "E2002",
    );

    let no_invariant = exact
        .lines()
        .filter(|line| !line.trim_start().starts_with("inv("))
        .collect::<Vec<_>>()
        .join("\n");
    rejected("normative-bin-search-no-invariant", &no_invariant, "E2002");

    let true_invariant = exact
        .lines()
        .map(|line| {
            if line.trim_start().starts_with("inv(") {
                "    inv(true)"
            } else {
                line
            }
        })
        .collect::<Vec<_>>()
        .join("\n");
    rejected(
        "normative-bin-search-true-invariant",
        &true_invariant,
        "E2002",
    );
}

#[test]
fn float_cast_ghost_facts_reject_false_postconditions() {
    let source = r#"
pub fn f() -> ret: i64
  ensures ret == 6
  eff() cost(time <= 100, work <= 100, mem = 0)
{
  let f: f64 = 2.5;
  let negative: f64 = -2.5;
  f as i64 + negative as i64 + 6
}
"#;
    clean("float-cast-ghost-good", source);
    rejected(
        "float-cast-ghost-bad",
        &source.replace("ret == 6", "ret == 7"),
        "E2002",
    );

    let rounded = r#"
pub fn f() -> ret: i64
  ensures ret == 16777216
  eff() cost(time <= 100, work <= 100, mem = 0)
{
  let f: f32 = 16777217.0;
  f as i64
}
"#;
    clean("float-cast-f32-ghost-good", rounded);
    rejected(
        "float-cast-f32-ghost-bad",
        &rounded.replace("ret == 16777216", "ret == 16777217"),
        "E2002",
    );
}

#[test]
fn cast_ghost_facts_survive_contract_literal_inlining() {
    let wrap = r#"
pub fn f() -> ret: i8
  ensures ret == -1
  eff() cost(time <= 100, work <= 100, mem = 0)
{
  let x: u8 = 255;
  x as i8
}
"#;
    clean("cast-wrap-ghost-good", wrap);
    rejected(
        "cast-wrap-ghost-bad",
        &wrap.replace("ret == -1", "ret == 1"),
        "E2002",
    );

    let widen = r#"
pub fn f() -> ret: i64
  ensures ret == -2
  eff() cost(time <= 100, work <= 100, mem = 0)
{
  let x: i8 = -2;
  x as i64
}
"#;
    clean("cast-wide-ghost-good", widen);
    rejected(
        "cast-wide-ghost-bad",
        &widen.replace("ret == -2", "ret == 2"),
        "E2002",
    );
}

#[test]
fn enum_payload_ghost_facts_reject_false_assertions() {
    let source = r#"
pub enum E { A, B(i64) }
pub fn f() -> i64 {
  let e = E::B(7);
  match e {
    E::B(x) => { assert x == 7; x + 1 },
    E::A => 0,
  }
}
"#;
    clean("enum-payload-ghost-good", source);
    rejected(
        "enum-payload-ghost-bad",
        &source.replace("assert x == 7", "assert x == 8"),
        "E2002",
    );
}

#[test]
fn struct_field_ghost_facts_reject_false_assertions() {
    let source = r#"
pub struct P { x: i64, y: i64 }
pub fn f() -> i64 {
  let p = P { x: 4, y: 5 };
  assert p.x == 4;
  p.x + p.y
}
"#;
    clean("struct-field-ghost-good", source);
    rejected(
        "struct-field-ghost-bad",
        &source.replace("assert p.x == 4", "assert p.x == 5"),
        "E2002",
    );

    let assigned = r#"
pub struct P { x: i64, y: i64 }
pub fn f() -> ret: i64
  ensures ret == 30
  eff() cost(time <= 100, work <= 100, mem = 0)
{
  let mut p = P { x: 4, y: 5 };
  p = P { x: 10, y: 20 };
  p.x + p.y
}
"#;
    clean("struct-field-assign-ghost-good", assigned);
    rejected(
        "struct-field-assign-ghost-bad",
        &assigned.replace("ret == 30", "ret == 9"),
        "E2002",
    );
}

/// D-76: a loop body reasons about the state of *this* step. Before the fix the
/// body inherited the entry definition of `i` (`let mut i = 0u8`), so `i * 3u8`
/// was a multiplication of zero, `lat check` was silent, and the IR carried no
/// trap — while the same expression outside a loop trapped.
#[test]
fn loop_body_arithmetic_is_checked_against_the_step_not_the_entry() {
    let source = r#"
pub fn fill(n: u8) -> u8 {
  let mut i = 0u8;
  let mut s = 0u8;
  while i < n {
    s = s + i * 3u8 + 1u8;
    i = i + 1u8;
  }
  s
}
"#;
    clean("loop-body-fill", source);
    let ir = {
        let dir = lattice_tool::scratch::base()
            .join(format!("lat-ghost-soundness-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("loop-body-fill.lat");
        let ir = path.with_extension("ll");
        std::fs::write(&path, source).unwrap();
        let out = lat(&[
            "build",
            path.to_str().unwrap(),
            "--target",
            "llvm-ir",
            "-o",
            ir.to_str().unwrap(),
        ]);
        assert_eq!(out.status.code(), Some(0), "{}", stdout(&out));
        std::fs::read_to_string(&ir).expect("read IR")
    };
    // The multiplication and both additions in the body are guarded; the counter
    // `i = i + 1u8` is not, because `i < n` and `n: u8` really do bound it.
    assert!(ir.contains("@lat_trap_mul_8_u"), "{ir}");
    assert_eq!(ir.matches("= call i8 @lat_trap_add_8_u").count(), 2, "{ir}");
    assert!(
        ir.contains("declare { i8, i1 } @llvm.umul.with.overflow.i8"),
        "{ir}"
    );
    assert_eq!(
        trap_sites("loop-body-fill-count", source),
        3,
        "one trap per undischarged check in the body"
    );
}

/// The positive control for the same change: a counter whose bound comes from the
/// head's guard stays provable, so a correct loop gains no trap. If the havoc had
/// dropped the guard, this would trap `i + 1u8` and every correct loop would start
/// failing.
#[test]
fn a_counter_bounded_by_the_loop_guard_needs_no_trap() {
    let source = r#"
pub fn count(n: u8) -> u8 {
  let mut i = 0u8;
  while i < n {
    i = i + 1u8;
  }
  i
}
"#;
    clean("loop-guard-counter", source);
    assert_eq!(trap_sites("loop-guard-counter-ir", source), 0);
}

/// … and a declared invariant is assumed over the same variables, which is the
/// other half of the closure: `s <= i` makes both body assignments provable even
/// though `s` itself has no entry value any more.
#[test]
fn a_declared_invariant_keeps_the_body_provable_after_the_havoc() {
    let source = r#"
pub fn bounded(n: u8) -> u8 {
  let r = while (i < n) with (i = 0u8, s = 0u8, n0 = n) meas(n0 - i, LINEAR) inv(s <= i) {
    s = s + 1u8;
    i = i + 1u8;
  };
  i
}
"#;
    clean("loop-invariant-body", source);
    assert_eq!(trap_sites("loop-invariant-body-ir", source), 0);
}

/// The `for` head has the same rule as `while`: an outer binding the body assigns
/// is not the value it had before the loop. `s = s * 3u64` used to be proved from
/// the entry definition `s = 2u64` (`2 * 3` is a constant, so it stayed linear and
/// silent) while natively the value grows by a factor of three per iteration.
#[test]
fn a_for_body_does_not_inherit_the_entry_value_of_an_outer_binding() {
    let source = r#"
pub fn triple_into(n: u64) -> u64 {
  let mut s = 2u64;
  let (_, _) = for i in 0..n {
    s = s * 3u64;
  };
  s
}
"#;
    clean("for-body-triple", source);
    assert_eq!(trap_sites("for-body-triple-ir", source), 1);
}

/// The same expression outside a loop keeps the two traps it always had: the
/// closure above changed the loop body, not the checked arithmetic.
#[test]
fn the_same_expression_outside_a_loop_still_traps() {
    let source = r#"
pub fn tripled(i: u8) -> u8 {
  i * 3u8
}
"#;
    clean("outside-loop-tripled", source);
    // Two endpoint obligations, one trap: `3*i >= -1` is discharged for an
    // unsigned value, `3*i <= 255` is not.
    assert_eq!(trap_sites("outside-loop-tripled-ir", source), 1);
}
