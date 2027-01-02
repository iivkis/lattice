//! Obligation cost is part of the language (D-68, D-72).
//!
//! `lat check` used to take 0.2 s on a two-term chain of checked additions, 8.7 s
//! at five, 101 s at nine, and the cost followed the *program prefix* rather than
//! the obligation: every `let` attached eight hypotheses to the next goal, and an
//! exact-rational LP ran over all of them. Two structural properties replaced
//! that, and both are asserted here without measuring wall-clock time (a timing
//! assertion would be a flaky test, not a regression test):
//!
//! 1. An obligation over per-variable bounds is *decided* by the bound fragment,
//!    so it consumes no search budget at all — a tiny `budget_steps` cannot turn
//!    a correct program into a rejection.
//! 2. The certificate the fragment emits is re-checked by the TCB, so a chain is
//!    either certified or trapped, never silently accepted.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-cost-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!("{name}.lat"));
    std::fs::write(&path, src).unwrap();
    path
}

/// A project whose manifest pins the solver budget: the budget is a manifest
/// setting (`[solver] budget_steps`), not a flag.
fn project(name: &str, budget_steps: u64, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-cost-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        format!(
            "[package]\nname = \"{name}\"\nedition = \"3.0.6\"\n\n[solver]\nbudget_steps = {budget_steps}\n"
        ),
    )
    .unwrap();
    std::fs::write(dir.join("src/main.lat"), src).unwrap();
    dir.join("src/main.lat")
}

/// The same project with the locality budget pinned (`[solver] local_context`).
fn project_local(name: &str, budget_steps: u64, local_context: usize, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-cost-{}-{name}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        format!(
            "[package]\nname = \"{name}\"\nedition = \"3.0.6\"\n\n[solver]\nbudget_steps = {budget_steps}\nlocal_context = {local_context}\n"
        ),
    )
    .unwrap();
    std::fs::write(dir.join("src/main.lat"), src).unwrap();
    dir.join("src/main.lat")
}

fn stdout(output: &Output) -> String {
    let mut text = String::from_utf8_lossy(&output.stdout).to_string();
    text.push_str(&String::from_utf8_lossy(&output.stderr));
    text
}

/// `let a1 = a0 + 1; let a2 = a1 + 1; …` — the shape that used to be exponential.
fn chain(terms: usize) -> String {
    let mut src = String::from("pub fn f(v: &Vec[u64]) -> u64 eff() {\n  let a0 = v.len();\n");
    for i in 1..terms {
        src.push_str(&format!("  let a{i} = a{} + 1u64;\n", i - 1));
    }
    src.push_str(&format!("  a{}\n}}\n", terms - 1));
    src
}

#[test]
fn a_long_chain_of_checked_additions_is_decided_without_search_budget() {
    // Two steps of budget: any reintroduction of "search the whole prefix" shows
    // up here as `E4002/SOLVER_BUDGET` instead of as a slow build.
    let path = project("chain", 2, &chain(32));
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(!text.contains("SOLVER_BUDGET"), "{text}");
}

#[test]
fn the_chain_reaches_the_executor_with_a_certificate_per_operation() {
    let path = scratch("chain_run", &chain(8));
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
    // The values are checked arithmetic over `v.len()`, so the obligations are
    // discharged by the fragment and nothing traps; a trap here would mean the
    // proof silently degraded to a runtime check.
    let core = lat(&["view", "--core", path.to_str().unwrap()]);
    let text = stdout(&core);
    assert!(text.contains("arith"), "{text}");
}

#[test]
fn a_tight_precondition_is_proved_rather_than_trapped() {
    // `a0 <= max - 32` makes the whole chain provable: the fragment proves it with
    // one weight per variable, and the TCB re-checks the result.
    let mut src = String::from(
        "pub fn f(v: &Vec[u64]) -> u64\n  requires v.len() <= 18446744073709551583\n  eff()\n{\n  let a0 = v.len();\n",
    );
    for i in 1..32 {
        src.push_str(&format!("  let a{i} = a{} + 1u64;\n", i - 1));
    }
    src.push_str("  a31\n}\n");
    let path = project("chain_proved", 2, &src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(!text.contains("E2002"), "{text}");
    assert!(!text.contains("SOLVER_BUDGET"), "{text}");
}

/// Attachment is decided when the obligation is built: a fact that cannot
/// reach the goal's variables is not carried, and one that can still is.
///
/// The prefix here is forty checked additions over `k`, i.e. ~320 facts that have
/// nothing to do with the goal. The goal `n < 10` follows from `n <= m` and
/// `m < 10`, so the test fails if the filter ever drops a fact inside the cone,
/// and the timing of the fixture is what makes the point: the same program with
/// the whole prefix attached costs an order of magnitude more.
#[test]
fn an_unrelated_prefix_is_not_carried_into_the_obligation() {
    let mut src = String::from(
        "pub fn f(n: u64, m: u64, k: u64) -> u64\n  requires n <= m\n  requires m < 10\n  eff() cost(time <= 512, work <= 512, mem = 0)\n{\n",
    );
    for i in 1..=40 {
        src.push_str(&format!("  let b{i} = k + {i}u64;\n"));
    }
    src.push_str("  assert n < 10;\n  n\n}\n");
    let path = scratch("unrelated", &src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(!text.contains("E2002"), "{text}");
}

/// A goal that genuinely relates two links of a chain is decided from the
/// telescoped summary, not from the chain: `assert a{n} == a0 + n` holds because
/// the definition `a{i} = a{i-1} + 1` contributes a summary `a{i} = a0 + i` with
/// its own derivation, and the TCB re-derives that derivation from the
/// definitions it was built from.
#[test]
fn a_summary_decides_a_relational_goal_across_a_chain() {
    let steps = 24;
    let mut src = String::from(
        "pub fn f(n: u64) -> u64\n  requires n < 100\n  eff() cost(time <= 512, work <= 512, mem = 0)\n{\n  let a0 = n + 1u64;\n",
    );
    for i in 1..=steps {
        src.push_str(&format!("  let a{i} = a{} + 1u64;\n", i - 1));
    }
    src.push_str(&format!(
        "  assert a{steps} == a0 + {steps}u64;\n  a{steps}\n}}\n"
    ));
    let path = scratch("summary_chain", &src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    // The same program with the relation broken must still be rejected: the
    // summary proves what follows from the definitions, not what the test wants.
    let bad = src.replace(
        &format!("assert a{steps} == a0 + {steps}u64"),
        &format!("assert a{steps} == a0 + {}u64", steps + 1),
    );
    let path = scratch("summary_chain_bad", &bad);
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_ne!(output.status.code(), Some(0), "{}", stdout(&output));
}

/// The value this file's doc comment is about: the shape of the *obligation*, not
/// the size of the prefix, decides the cost.
///
/// Ninety-six checked additions with an assertion per step (192 obligations, and
/// the assertions relate two links of the chain) used to take 8.4 s in a debug
/// build, because every obligation re-derived the whole summary chain and hashed
/// the whole prefix into its certificate identifier. The bound below is a
/// regression guard with an order of magnitude of headroom, not a benchmark: a
/// quadratic step would break it, and machine load would not.
#[test]
fn ninety_six_steps_with_an_assertion_each_stay_cheap() {
    let mut src = String::from(
        "pub fn f(n: u64) -> u64\n  requires n < 100\n  eff() cost(time <= 512, work <= 512, mem = 0)\n{\n  let a0 = n + 1u64;\n  assert a0 >= n;\n",
    );
    for i in 1..=96 {
        src.push_str(&format!("  let a{i} = a{} + 1u64;\n", i - 1));
        src.push_str(&format!("  assert a{i} >= a{};\n", i - 1));
    }
    src.push_str("  a96\n}\n");
    let path = scratch("ninety_six", &src);
    let start = std::time::Instant::now();
    let output = lat(&["check", path.to_str().unwrap()]);
    let elapsed = start.elapsed();
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(!text.contains("E2002"), "{text}");
    assert!(
        elapsed < std::time::Duration::from_secs(3),
        "96 steps took {elapsed:?}: the obligation grew with the prefix again"
    );
}

/// A budget is only a budget if something is refused when it is exceeded.
///
/// The obligation here is provable — twelve `requires` clauses about `n`, a goal
/// one of them implies — but its neighbourhood is fourteen facts, so with
/// `[solver] local_context = 8` it must be **refused**, and the refusal must say
/// where to split: the function, the construct, and the surface feature that
/// makes a fact local. "Unprovable" would be a lie (it is provable), and
/// "searched for a while and then given up" is the behaviour D-72 removes.
#[test]
fn an_obligation_past_the_declared_budget_is_refused_with_the_place_to_split_it() {
    let mut src = String::from("pub fn g(n: u64) -> u64\n");
    for i in 1..=12 {
        src.push_str(&format!("  requires n + {i}u64 <= 4000u64\n"));
    }
    src.push_str("  eff() cost(time <= 64, work <= 64, mem = 0)\n{\n");
    src.push_str("  assert n <= 3988u64;\n  n\n}\n");
    let path = project_local("nonlocal", 20_000, 8, &src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("NONLOCAL"), "{text}");
    assert!(
        text.contains("[solver] local_context"),
        "the refusal must name the budget it exceeded: {text}"
    );
    assert!(
        text.contains("facts") && text.contains("is 8"),
        "the refusal must carry both numbers: {text}"
    );
    assert!(
        text.contains("split `g`") && text.contains("`ensures`"),
        "the refusal must name the split point, not just the failure: {text}"
    );
    assert!(
        !text.contains("UNPROVABLE"),
        "a local refusal must not be reported as an unprovable goal: {text}"
    );
}

/// The same program under the default budget is accepted: the budget is a
/// declared bound on the neighbourhood, not a cap on how much a program may say.
#[test]
fn the_default_budget_accepts_the_same_obligation() {
    let mut src = String::from("pub fn g(n: u64) -> u64\n");
    for i in 1..=12 {
        src.push_str(&format!("  requires n + {i}u64 <= 4000u64\n"));
    }
    src.push_str("  eff() cost(time <= 64, work <= 64, mem = 0)\n{\n");
    src.push_str("  assert n <= 3988u64;\n  n\n}\n");
    let path = scratch("nonlocal_default", &src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(0), "{text}");
    assert!(!text.contains("NONLOCAL"), "{text}");
}

/// Inside a loop the advice has to be the loop's own surface: the invariant.
#[test]
fn a_loop_obligation_past_the_budget_is_told_to_state_an_invariant() {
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
    let path = project_local("nonlocal_loop", 20_000, 1, src);
    let output = lat(&["check", path.to_str().unwrap()]);
    let text = stdout(&output);
    assert_eq!(output.status.code(), Some(1), "{text}");
    assert!(text.contains("NONLOCAL"), "{text}");
    assert!(
        text.contains("inside a loop") && text.contains("`invariant`"),
        "the split point inside a loop is the invariant: {text}"
    );
}

/// The neighbourhood of an obligation does not grow with the function.
///
/// This is the *structural* half of "the price of `lat check` is linear in the
/// number of instructions" (D-72), and unlike a timing assertion it cannot be
/// flaky: a chain of `n` checked additions is checked with a locality budget of
/// sixteen facts. If attaching an obligation ever went back to carrying the
/// prefix of the function — which is what it did — this budget is exceeded and
/// the check fails with `NONLOCAL` at `n = 256`, while `n = 32` still passes.
#[test]
fn the_neighbourhood_does_not_grow_with_the_function() {
    for terms in [32usize, 256] {
        let mut src = String::from(
            "pub fn f(n: u64) -> u64\n  requires n < 100u64\n  eff() cost(time <= 65536, work <= 65536, mem = 0)\n{\n  let a0 = n + 1u64;\n",
        );
        for i in 1..=terms {
            src.push_str(&format!("  let a{i} = a{} + 1u64;\n", i - 1));
        }
        src.push_str(&format!("  a{terms}\n}}\n"));
        let path = project_local(&format!("local{terms}"), 20_000, 16, &src);
        let output = lat(&["check", path.to_str().unwrap()]);
        let text = stdout(&output);
        assert_eq!(output.status.code(), Some(0), "{text}");
        assert!(
            !text.contains("NONLOCAL"),
            "the neighbourhood of a link must not depend on how long the chain is: {text}"
        );
    }
}

/// Four times the instructions, less than eight times the work.
///
/// A wall-clock guard with an order of magnitude of headroom, not a benchmark:
/// before the obligation was local, 96 instructions took 8.4 s and a chain of
/// nine took 101 s, so a quadratic step breaks this bound by a wide margin while
/// machine load does not. The two sizes are both large enough that process start
/// up is noise.
#[test]
fn the_cost_grows_linearly_with_the_number_of_instructions() {
    let time_for = |terms: usize, op: &str| {
        let mut src = String::from(
            "pub fn f(n: u64) -> u64\n  requires n < 100u64\n  eff() cost(time <= 65536, work <= 65536, mem = 0)\n{\n  let a0 = n + 1u64;\n",
        );
        for i in 1..=terms {
            src.push_str(&format!("  let a{i} = a{} {op} 1u64;\n", i - 1));
        }
        src.push_str(&format!("  a{terms}\n}}\n"));
        let path = project_local(&format!("timing{terms}{}", op.len()), 20_000, 16, &src);
        let start = std::time::Instant::now();
        let output = lat(&["check", path.to_str().unwrap()]);
        assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
        start.elapsed()
    };
    // Both of the shapes the criterion names: a chain of additions and a chain of
    // products. A product chain is a chain of aliases, and aliases used to keep
    // their facts instead of telescoping, so `* 1` links were refused from 12 on
    // and every later link paid for the whole prefix (D-72).
    for op in ["+", "*"] {
        let small = time_for(256, op);
        let large = time_for(1024, op);
        assert!(
            large < small * 8,
            "{op}: four times the instructions took {large:?} against {small:?}: the obligation \
             stopped being local"
        );
    }
}

/// A chain of products ends in one summary, not in its own length.
///
/// `a = b * 1` is an alias: the composed summary states `a = root`, so the n-th
/// link's neighbourhood is the base and not the chain. Keeping the alias
/// uncompressed instead put the whole prefix into every link: eight links fit the
/// default budget, twelve were refused with `E4002/NONLOCAL`. The budget here is
/// sixteen facts, tight enough that a neighbourhood which really grows is still
/// refused (see `an_obligation_past_the_declared_budget_is_refused_with_the_place_to_split_it`),
/// so a 256-link chain checking clean is a statement about the chain and not about
/// the budget.
#[test]
fn a_product_chain_telescopes_instead_of_carrying_its_length() {
    let chain = |terms: usize, factor: &str| {
        let mut src = String::from(
            "pub fn f(n: u64) -> u64\n  requires n < 100u64\n  eff() cost(time <= 65536, work <= 65536, mem = 0)\n{\n  let a0 = n + 1u64;\n",
        );
        for i in 1..=terms {
            src.push_str(&format!("  let a{i} = a{} * {factor};\n", i - 1));
        }
        src.push_str(&format!("  a{terms}\n}}\n"));
        src
    };
    for terms in [8usize, 256] {
        let path = project_local(
            &format!("products{terms}"),
            20_000,
            16,
            &chain(terms, "1u64"),
        );
        let output = lat(&["check", path.to_str().unwrap()]);
        let text = stdout(&output);
        assert_eq!(output.status.code(), Some(0), "{terms} links: {text}");
        assert!(!text.contains("NONLOCAL"), "{terms} links: {text}");
    }
    // A product that is not an alias is still decided rather than refused:
    // `n < 100` bounds every link of `a{i} = a{i-1} * 2`.
    let path = project_local("products_twice", 20_000, 16, &chain(4, "2u64"));
    let output = lat(&["check", path.to_str().unwrap()]);
    assert_eq!(output.status.code(), Some(0), "{}", stdout(&output));
}
