//! A body the contract already states — and the cases where it does not.
//!
//! `derived;` is not synthesis: the only thing it accepts is a *definition*
//! (`ensures ret == e`), which it materialises as the body. Everything after that
//! is the ordinary pipeline, so a derived function is checked, costed and
//! executed exactly like the same function written out by hand — the first test
//! pins that equality, because the moment the two diverge the feature has become
//! a second semantics.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-derived-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    path
}

fn stdout(output: &Output) -> String {
    let mut text = String::from_utf8_lossy(&output.stdout).to_string();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    text
}

fn core_view(path: &Path) -> String {
    stdout(&lat(&["view", "--core", path.to_str().unwrap()]))
}

const DERIVED: &str = "pub fn doubled(x: u64) -> ret: u64\n  requires x <= 9223372036854775806\n  ensures ret == x + x\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n";

const EXPLICIT: &str = "pub fn doubled(x: u64) -> ret: u64\n  requires x <= 9223372036854775806\n  ensures ret == x + x\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x + x\n}\n";

/// The derived body is the contract's term, and nothing else changed because of
/// the way it was written: the two functions lower to the same Core.
#[test]
fn a_derived_body_is_the_term_the_contract_defines() {
    let derived = scratch("derived", DERIVED);
    let explicit = scratch("explicit", EXPLICIT);
    let output = lat(&["check", derived.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    assert_eq!(
        core_view(&derived),
        core_view(&explicit),
        "a derived body must not lower to anything different from the written one"
    );
}

/// A relation about the result is not a definition of it: the compiler has no
/// body to build, and says so instead of guessing.
#[test]
fn a_relation_is_not_a_definition() {
    let path = scratch(
        "relation",
        "pub fn f(x: u64) -> ret: u64\n  ensures ret >= x\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0));
    let text = stdout(&output);
    assert!(text.contains("DERIVED_UNDEFINED"), "{text}");
}

/// Two definitions mean two candidate bodies; choosing one would be a guess about
/// what the author meant.
#[test]
fn two_definitions_are_ambiguous() {
    let path = scratch(
        "ambiguous",
        "pub fn f(x: u64) -> ret: u64\n  ensures ret == x\n  ensures ret == x + 1u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0));
    let text = stdout(&output);
    assert!(text.contains("DERIVED_AMBIGUOUS"), "{text}");
}

/// `old(..)` speaks about the pre-state; a body cannot return it, so the clause
/// is a specification even though it is an equality.
#[test]
fn the_pre_state_is_not_a_body() {
    let path = scratch(
        "prestate",
        "pub fn f(x: u64) -> ret: u64\n  ensures ret == old(x)\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0));
    let text = stdout(&output);
    assert!(text.contains("DERIVED_BODY"), "{text}");
}

/// The derived body is still proved against the rest of the contract: a
/// definition that contradicts another clause is a rejection with a
/// counterexample, not a silently preferred clause.
#[test]
fn the_derived_body_is_proved_against_the_whole_contract() {
    let path = scratch(
        "contradiction",
        "pub fn f(x: u64) -> ret: u64\n  requires x <= 9223372036854775806\n  ensures ret == x + x\n  ensures ret >= x + 1u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0));
    let text = stdout(&output);
    assert!(text.contains("E2002"), "{text}");
    assert!(text.contains("CE:"), "{text}");
}

/// The cost clause is checked against the derived body exactly as against a
/// written one, because it *is* a written body by the time obligations run.
#[test]
fn the_derived_body_costs_what_the_clause_claims() {
    let affordable = scratch(
        "affordable",
        "pub fn f(x: u64) -> ret: u64\n  ensures ret == x\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", affordable.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
}

/// `derived` is a soft word: it stays available as a name everywhere else.
#[test]
fn derived_is_still_an_identifier() {
    let path = scratch(
        "identifier",
        "pub fn derived(x: u64) -> ret: u64\n  requires x <= 9223372036854775806\n  ensures ret == x + 1u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  x + 1u64\n}\n\npub fn g(derived: u64) -> ret: u64\n  requires derived <= 9223372036854775806\n  ensures ret == derived + 1u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\n{\n  derived + 1u64\n}\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
}

/// Only `ret` names the result. A clause written with another name is a fact
/// about an unrelated variable, so it does not define the body — and saying so
/// is better than building a body from a clause the checker does not read as the
/// postcondition.
#[test]
fn only_ret_names_the_result() {
    let path = scratch(
        "alias",
        "pub fn f(x: u64) -> ret: u64\n  requires x <= 1000\n  ensures result == x + 1u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0));
    let text = stdout(&output);
    assert!(text.contains("DERIVED_UNDEFINED"), "{text}");
}

/// A body whose shape *is* the meaning (a state machine, a message order) is
/// rejected by name, not with `expected '{'`.
#[test]
fn a_state_machine_body_is_not_derivable() {
    let path = scratch(
        "stream",
        "pub stream fn s(x: u64) -> ret: u64\n  eff() cost(time <= 1, work <= 1, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0));
    let text = stdout(&output);
    assert!(text.contains("cannot be derived"), "{text}");
    assert!(!text.contains("expected `{`"), "{text}");
}

/// A const parameter is a type-level quantity: the contract may say `ret == n`,
/// a body has no binding for `n`. The refusal names the reason instead of
/// reporting an unknown name, because "write `ensures ret == n`" is exactly what
/// a reader would try first for a `len`-shaped function.
#[test]
fn a_const_parameter_is_not_a_body_name() {
    let path = scratch(
        "constparam",
        "pub fn len_is_n[const n: Nat](a: &Arr[u64, n]) -> ret: u64\n  requires n >= 1\n  ensures ret == n\n  eff() cost(time <= 2, work <= 2, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0));
    let text = stdout(&output);
    assert!(text.contains("DERIVED_BODY"), "{text}");
    assert!(text.contains("const parameter"), "{text}");
}

/// A term may branch: `if` is an expression, and the obligation is proved on
/// each branch rather than assumed.
#[test]
fn a_derived_body_may_branch_on_a_parameter() {
    let path = scratch(
        "branch",
        "pub fn pick(x: u64, y: u64, z: u64) -> ret: u64\n  requires x <= 1000u64\n  requires y <= 1000u64\n  requires z <= 1000u64\n  ensures ret == if x == 0u64 { y } else { z }\n  eff() cost(time <= 3, work <= 3, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
}

/// The same term with a contradicting clause is a rejection, so the branch is
/// checked and not merely believed.
#[test]
fn a_branching_term_is_still_proved() {
    let path = scratch(
        "branch-bad",
        "pub fn pick(x: u64, y: u64, z: u64) -> ret: u64\n  requires x <= 1000u64\n  requires y <= 1000u64\n  requires z <= 1000u64\n  ensures ret == if x == 0u64 { y } else { z }\n  ensures ret <= y\n  eff() cost(time <= 3, work <= 3, mem = 0)\nderived;\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0));
    assert!(stdout(&output).contains("E2002"), "{}", stdout(&output));
}

/// A derived body may be generic, and a generic derived function runs: the body
/// is checked once at the declaration and instantiated like any other.
#[test]
fn a_derived_generic_identity_runs() {
    let path = scratch(
        "generic",
        "pub fn id[T](x: T) -> ret: T\n  ensures ret == x\n  eff() cost(time <= 0, work <= 0, mem = 0)\nderived;\n\npub fn main() -> u64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  id(41u64) + id(1u64)\n}\n",
    );
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    let run = lat(&["run", path.to_str().unwrap()]);
    let text = std::str::from_utf8(&run.stdout)
        .unwrap_or("")
        .trim()
        .to_string();
    assert_eq!(text, "42", "{}", stdout(&run));
}
