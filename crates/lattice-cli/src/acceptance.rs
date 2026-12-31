//! Repository acceptance-suite dispatch for `lat test` without a source file.
//!
//! A numbered suite is a semantic group from SPEC §16, not a bucket of test
//! positions.  Each group names the real Cargo targets which exercise that
//! area.  The CLI remains usable from a source file; this mode is intentionally
//! a repository-mode runner and reports an error outside a Cargo workspace.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Check {
    package: &'static str,
    /// `lib` for unit tests, otherwise an integration-test target name.
    target: &'static str,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuiteResult {
    pub number: usize,
    pub area: &'static str,
    pub passed: bool,
    /// Combined Cargo output, retained for diagnostics and evidence on failure.
    pub output: String,
}

fn cli(target: &'static str) -> Check {
    Check {
        package: "lattice-cli",
        target,
    }
}

fn lib(package: &'static str) -> Check {
    Check {
        package,
        target: "lib",
    }
}

pub const AREAS: [&str; 33] = [
    "ownership and types I",
    "ownership and types II",
    "derived linearity",
    "erasure layers and scope",
    "contracts and integers",
    "results and arithmetic edges",
    "VM arithmetic conformance",
    "loops and iteration",
    "fold termination and cost",
    "loop cost and recursion measures",
    "PCC containers and signatures",
    "signed bundles and verification",
    "deterministic replay",
    "end-to-end service corpus",
    "tooling and CLI inventory",
    "library signatures and examples",
    "derived implementations and numeric library",
    "formatting and standard library",
    "protocol and standard-library surface",
    "floating-point conformance",
    "unsafe regions and reference programs",
    "regions and native backend",
    "concurrency and deterministic scheduling",
    "concurrency replay and stress",
    "choreography and reference corpus",
    "differentiation",
    "thread spawn and scope",
    "stream steps and regions",
    "streams, timers and thread shutdown",
    "Iron Gate audit",
    "grammar, configuration and modules",
    "migration corpus",
    "offline package manager",
];

/// The acceptance targets for one semantic suite.  Keep this list explicit:
/// adding a test to an unrelated target must not silently change suite ownership.
fn checks(number: usize) -> Vec<Check> {
    match number {
        1 => vec![cli("suite1_4"), cli("ownership_types"), cli("linearity")],
        2 => vec![cli("type_checks"), cli("variants"), cli("call_binding")],
        3 => vec![cli("derive"), cli("borrow_receiver")],
        4 => vec![cli("d28_layers"), cli("suite1_4")],
        5 => vec![cli("numeric"), cli("negative_literals")],
        6 => vec![cli("returns"), cli("numeric")],
        7 => vec![lib("lattice-vm")],
        8 => vec![cli("loops")],
        9 => vec![cli("fold")],
        10 => vec![cli("loops"), cli("fold")],
        11 => vec![cli("verify_bundle"), lib("lattice-vm")],
        12 => vec![cli("verify_bundle")],
        13 => vec![cli("replay"), cli("par"), lib("lattice-runtime")],
        14 => vec![cli("corpus_min"), cli("normative_examples")],
        15 => vec![cli("cli"), cli("cli_inventory"), cli("format")],
        16 => vec![cli("stdlib"), lib("lattice-parser")],
        17 => vec![cli("derive"), cli("numeric")],
        18 => vec![cli("stdlib"), cli("format")],
        19 => vec![cli("stdlib"), cli("corpus_min")],
        20 => vec![cli("conformance"), lib("lattice-vm"), lib("lattice-llvm")],
        21 => vec![cli("corpus_min"), cli("regions")],
        22 => vec![cli("regions"), lib("lattice-llvm")],
        23 => vec![cli("par"), lib("lattice-vm")],
        24 => vec![cli("par"), cli("replay"), lib("lattice-runtime")],
        25 => vec![cli("corpus_min"), lib("lattice-chor")],
        26 => vec![Check {
            package: "lattice-diff",
            target: "gradient",
        }],
        27 => vec![cli("suspension"), cli("normative_examples")],
        28 => vec![cli("suspension"), cli("regions")],
        29 => vec![cli("suspension")],
        30 => vec![cli("cli"), lib("lattice-tool")],
        31 => vec![
            cli("suite31"),
            cli("file_modules"),
            cli("format"),
            cli("manifest"),
        ],
        32 => vec![lib("lattice-expand"), lib("lattice-parser")],
        33 => vec![cli("mod_pkg"), cli("manifest")],
        _ => Vec::new(),
    }
}

fn workspace_root() -> Option<PathBuf> {
    let mut dir = std::env::current_dir().ok()?;
    loop {
        if dir.join("Cargo.toml").is_file() && dir.join("crates/lattice-cli/Cargo.toml").is_file() {
            return Some(dir);
        }
        if !dir.pop() {
            return None;
        }
    }
}

fn run_check(root: &Path, check: Check) -> std::io::Result<std::process::Output> {
    let target = if check.target == "lib" {
        "--lib"
    } else {
        "--test"
    };
    let mut command = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    command
        .current_dir(root)
        .env("CARGO_TERM_COLOR", "never")
        .arg("test")
        .arg("--offline")
        .arg("--quiet")
        .arg("-p")
        .arg(check.package)
        .arg(target);
    if check.target != "lib" {
        command.arg(check.target);
    }
    command.arg("--").arg("--test-threads=1");
    command.output()
}

/// How many suites may run at once.
///
/// Each suite shells out to `cargo test … -- --test-threads=1`, so a suite uses
/// one core and spends part of its time waiting on a Cargo process. Running
/// suites concurrently therefore fills the machine instead of serialising it.
/// `LAT_SUITE_JOBS` overrides the default (one job per core); `1` restores the
/// old strictly sequential behaviour.
fn jobs(wanted: usize) -> usize {
    let default = std::thread::available_parallelism()
        .map(|value| value.get())
        .unwrap_or(1);
    let configured = std::env::var("LAT_SUITE_JOBS")
        .ok()
        .and_then(|value| value.trim().parse::<usize>().ok())
        .filter(|value| *value > 0)
        .unwrap_or(default);
    configured.min(wanted.max(1))
}

/// Run one target and report whether it passed alongside what it printed.
fn run_check_output(root: &Path, check: Check) -> (bool, String) {
    match run_check(root, check) {
        Ok(out) => {
            let text = format!(
                "{}{}",
                String::from_utf8_lossy(&out.stdout),
                String::from_utf8_lossy(&out.stderr)
            );
            (out.status.success(), text)
        }
        Err(error) => (
            false,
            format!(
                "cargo test {}/{} failed to start: {error}\n",
                check.package, check.target
            ),
        ),
    }
}

/// One suite's evidence: the area, its targets, and what they printed.
struct SuiteSpec {
    number: usize,
    area: &'static str,
    checks: Vec<Check>,
}

fn spec(root_area: usize) -> Result<SuiteSpec, String> {
    let number = root_area;
    let area = AREAS
        .get(number - 1)
        .copied()
        .ok_or_else(|| format!("invalid semantic suite {number}"))?;
    Ok(SuiteSpec {
        number,
        area,
        checks: checks(number),
    })
}

/// The distinct Cargo targets of `specs`, in the order a sequential run would
/// first reach them. A target named by several suites runs once.
fn distinct_targets(specs: &[SuiteSpec]) -> Vec<Check> {
    let mut targets: Vec<Check> = Vec::new();
    for suite in specs {
        for check in &suite.checks {
            if !targets.contains(check) {
                targets.push(*check);
            }
        }
    }
    targets
}

/// Run one or all semantic suites.  Suites are independent: one failure does not
/// prevent the remaining suites from producing evidence, and the results keep the
/// order they were asked for even though several suites run at once.
///
/// A Cargo target appears in more than one suite — `numeric` is suite 5, 6 and
/// 17, `corpus_min` is four of them — and each suite runs it again, because
/// `cargo test` does not know the target was already green. With all 33 suites
/// that is 67 executions of 38 targets, so a full run now executes each distinct
/// target once and hands the same evidence to every suite that names it. The
/// per-suite verdict and output are unchanged: the verdict is still "every target
/// of this suite passed".
pub fn run(numbers: &[usize]) -> Result<Vec<SuiteResult>, String> {
    let root = workspace_root().ok_or_else(|| {
        "source-less `lat test` must run from a LATTICE Cargo workspace; pass a .lat file or lat.toml instead"
            .to_string()
    })?;
    let specs: Vec<SuiteSpec> = numbers
        .iter()
        .map(|&number| spec(number))
        .collect::<Result<_, _>>()?;
    let targets = distinct_targets(&specs);
    let width = jobs(targets.len());
    let next = AtomicUsize::new(0);
    let slots: Vec<Mutex<Option<(bool, String)>>> =
        (0..targets.len()).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..width {
            scope.spawn(|| loop {
                let index = next.fetch_add(1, Ordering::Relaxed);
                let Some(&check) = targets.get(index) else {
                    break;
                };
                let outcome = run_check_output(&root, check);
                if let Some(slot) = slots.get(index) {
                    if let Ok(mut slot) = slot.lock() {
                        *slot = Some(outcome);
                    }
                }
            });
        }
    });
    let mut evidence: Vec<(bool, String)> = Vec::with_capacity(targets.len());
    for (index, slot) in slots.into_iter().enumerate() {
        let filled = slot
            .into_inner()
            .map_err(|_| format!("semantic target {} lost its result", targets[index].target))?;
        let outcome = filled
            .ok_or_else(|| format!("semantic target {} was not run", targets[index].target))?;
        evidence.push(outcome);
    }
    let mut results = Vec::with_capacity(specs.len());
    for suite in specs {
        let mut output = String::new();
        let mut passed = true;
        for check in &suite.checks {
            let index = targets
                .iter()
                .position(|target| target == check)
                .ok_or_else(|| format!("semantic target {} was not scheduled", check.target))?;
            let (ok, text) = &evidence[index];
            output.push_str(text);
            passed &= *ok;
        }
        results.push(SuiteResult {
            number: suite.number,
            area: suite.area,
            passed,
            output,
        });
    }
    Ok(results)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_full_schedule_runs_each_target_once() {
        let specs: Vec<SuiteSpec> = (1..=AREAS.len())
            .map(|number| spec(number).expect("suite exists"))
            .collect();
        let targets = distinct_targets(&specs);
        let mut seen = targets.clone();
        seen.sort_by(|a, b| (a.package, a.target).cmp(&(b.package, b.target)));
        seen.dedup();
        assert_eq!(seen.len(), targets.len(), "a target is scheduled twice");
        // The 33 suites name 68 checks over 38 distinct targets; deduplicating
        // them is what turned a full run from 68 `cargo test` invocations into
        // 38.
        let named: usize = specs.iter().map(|suite| suite.checks.len()).sum();
        assert_eq!(named, 68);
        assert_eq!(targets.len(), 38);
        // Every suite's own evidence is scheduled: deduplication may not drop a
        // target a suite asked for.
        for suite in &specs {
            for check in &suite.checks {
                assert!(
                    targets.contains(check),
                    "{} lost {}",
                    suite.number,
                    check.target
                );
            }
        }
    }

    #[test]
    fn a_single_suite_schedules_only_its_own_targets() {
        let specs = vec![spec(5).expect("suite 5 exists")];
        let targets = distinct_targets(&specs);
        assert_eq!(targets, specs[0].checks);
    }

    #[test]
    fn every_semantic_suite_has_distinct_area_and_real_targets() {
        assert_eq!(AREAS.len(), 33);
        for number in 1..=33 {
            assert!(!AREAS[number - 1].is_empty());
            assert!(!checks(number).is_empty(), "suite {number} is empty");
        }
        assert!(checks(0).is_empty());
        assert!(checks(34).is_empty());
    }

    #[test]
    fn suite_selection_does_not_depend_on_test_position() {
        assert!(checks(1).iter().any(|c| c.target == "suite1_4"));
        assert!(checks(33).iter().any(|c| c.target == "mod_pkg"));
        assert!(!checks(1).iter().any(|c| c.target == "mod_pkg"));
    }
}
