//! Macro invocations in expression position (§3.1 (c), §3.4, D-25): they
//! expand under the same budgets and hygiene as item invocations, and the
//! fragment lowers in place. An unknown name is still the honest
//! `UNEXPANDED` refusal, and a self-invoking expansion still burns the
//! depth budget instead of looping.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-surface-expr-{}", std::process::id()));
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

/// Run a program whose `main` returns 0 exactly when its assertion holds.
fn run_ok(name: &str, src: &str) {
    let path = scratch(name, src);
    let output = lat(&["run", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert_eq!(text.trim(), "0", "{text}");
}

fn check_reject(name: &str, src: &str, want: &str) {
    let path = scratch(name, src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains(want), "{text}");
}

const HEADER: &str = "eff() cost(time <= 16, work <= 16, mem = 0)";

#[test]
fn a_surface_expression_expands_and_runs() {
    run_ok(
        "twice-basic",
        &format!(
            "surface twice {{\n  ($e:expr) => {{ $e + $e }};\n}}\n\npub fn main() -> i64 {HEADER} {{\n  if twice!(21u64) == 42u64 {{ 0 }} else {{ 1 }}\n}}\n"
        ),
    );
}

#[test]
fn an_expression_fragment_binds_a_whole_expression() {
    // `$e:expr` is an expression, not one token tree: `n + 1u64` binds whole.
    run_ok(
        "twice-arith",
        &format!(
            "surface twice {{\n  ($e:expr) => {{ $e + $e }};\n}}\n\npub fn main() -> i64 {HEADER} {{\n  let n = 20u64;\n  if twice!(n + 1u64) == 42u64 {{ 0 }} else {{ 1 }}\n}}\n"
        ),
    );
}

#[test]
fn a_surface_call_as_an_argument_expands() {
    run_ok(
        "twice-nested",
        &format!(
            "surface twice {{\n  ($e:expr) => {{ $e + $e }};\n}}\n\npub fn main() -> i64 {HEADER} {{\n  if twice!(twice!(21u64)) == 84u64 {{ 0 }} else {{ 1 }}\n}}\n"
        ),
    );
}

#[test]
fn a_surface_expands_in_argument_position() {
    run_ok(
        "twice-argpos",
        &format!(
            "surface twice {{\n  ($e:expr) => {{ $e + $e }};\n}}\n\npub fn add1(x: u64) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) {{\n  x + 1u64\n}}\n\npub fn main() -> i64 {HEADER} {{\n  if add1(twice!(20u64)) == 41u64 {{ 0 }} else {{ 1 }}\n}}\n"
        ),
    );
}

/// A statement-bearing template lowers as a block, and its introduced
/// binder (and the uses of it) cannot be captured by a caller name — nor
/// capture one: the caller's `tmp` still means the caller's.
#[test]
fn an_introduced_binder_does_not_capture() {
    run_ok(
        "inc-hygiene",
        &format!(
            "surface inc {{\n  ($e:expr) => {{ let tmp = $e; tmp + 1u64 }};\n}}\n\npub fn main() -> i64 {HEADER} {{\n  let tmp = 100u64;\n  if inc!(5u64) == 6u64 {{ 0 }} else {{ 1 }}\n}}\n"
        ),
    );
    run_ok(
        "with-tmp-capture",
        &format!(
            "surface with_tmp {{\n  ($e:expr, $b:expr) => {{ let tmp = $e; $b }};\n}}\n\npub fn main() -> i64 {HEADER} {{\n  let tmp = 100u64;\n  if with_tmp!(1u64, tmp) == 100u64 {{ 0 }} else {{ 1 }}\n}}\n"
        ),
    );
}

/// `let mut` in a template: the mode word is syntax, the following name
/// is the introduced binder (D-124 — before the fix `mut` itself was
/// renamed and the expansion failed to re-parse).
#[test]
fn a_mutable_binder_in_a_template_expands() {
    run_ok(
        "inc-mut",
        "surface inc {\n  ($e:expr) => { let mut t = $e; t = t + 1u64; t };\n}\n\npub fn main() -> i64 eff() cost(time <= 8, work <= 8, mem = 0) {\n  let t = 100u64;\n  if inc!(5u64) == 6u64 { 0 } else { 1 }\n}\n",
    );
}

#[test]
fn an_unknown_surface_stays_unexpanded() {
    check_reject(
        "unknown-surface",
        "pub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0) {\n  nope!(1u64) as i64\n}\n",
        "E1003/UNEXPANDED",
    );
}

#[test]
fn a_self_invoking_surface_burns_the_depth_budget() {
    check_reject(
        "recursive-surface",
        "surface m {\n  () => { m!() };\n}\n\npub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0) {\n  m!() as i64\n}\n",
        "E1003/MACRO_DEPTH",
    );
}

#[test]
fn an_expansion_that_is_not_an_expression_is_refused() {
    check_reject(
        "item-in-expr",
        "surface bad {\n  () => { pub fn hidden() -> u64 { 1 } };\n}\n\npub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0) {\n  bad!() as i64\n}\n",
        "E1003/MACRO_NO_RULE",
    );
}

#[test]
fn arguments_no_rule_matches_are_refused() {
    check_reject(
        "twice-two-args",
        "surface twice {\n  ($e:expr) => { $e + $e };\n}\n\npub fn main() -> i64 eff() cost(time <= 8, work <= 8, mem = 0) {\n  twice!(1u64, 2u64) as i64\n}\n",
        "E1003/MACRO_NO_RULE",
    );
}

/// The target form (SYNTAX.md §4): a `style`-like surface with named
/// captures, a `context` clause and `bind`, expanding to plain core code.
#[test]
fn the_style_surface_expands_and_runs() {
    run_ok(
        "style-surface",
        "pub struct Px { pub v: u64 }\npub struct Style { pub padding: Px }\nsurface style {\n  context item;\n  sheet ::= (rule)*;\n  rule ::= $name:ident \"{\" $decls:(decl)* \"}\" => pub fn $name() -> Style eff() cost(time <= 4, work <= 4, mem <= 64) { Style { $decls } };\n  decl ::= \"padding\" \":\" $px:int \"px\" \";\" => padding: Px { v: $px };\n  bind $name = export;\n  bound tokens <= 4096;\n}\nstyle!{ card { padding: 16px; } }\npub fn main() -> i64 eff() cost(time <= 16, work <= 16, mem <= 64) { if card().padding.v == 16u64 { 0 } else { 1 } }\n",
    );
}

/// A surface declared for item context is refused in expression position
/// (and the other way round) at the invocation, not guessed at.
#[test]
fn context_is_enforced_at_invocation() {
    check_reject(
        "style-in-expr",
        "surface style {\n  context item;\n  sheet ::= (rule)*;\n  rule ::= \"x\" => pub fn made() -> u64 { 0 };\n}\npub fn main() -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { style!{ x } }\n",
        "E1003/MACRO_CONTEXT",
    );
}

/// The per-declaration bound bites before the global budget does.
#[test]
fn bound_tokens_binds_below_the_global_budget() {
    check_reject(
        "style-bound",
        "surface style {\n  bound tokens <= 8;\n  sheet ::= (rule)*;\n  rule ::= \"x\" => pub fn made() -> u64 { 0 };\n}\nstyle!{ x }\npub fn main() -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { 0 }\n",
        "E1003/MACRO_BUDGET",
    );
}

/// `macro` is gone (no-legacy): it is no longer a keyword, so the word
/// can name an ordinary function.
#[test]
fn the_word_macro_is_an_ordinary_identifier() {
    run_ok(
        "macro-as-name",
        "pub fn macro() -> u64 eff() cost(time <= 4, work <= 4, mem = 0) { 7 }\npub fn main() -> i64 eff() cost(time <= 4, work <= 4, mem = 0) { if macro() + 1u64 == 8u64 { 0 } else { 1 } }\n",
    );
}
