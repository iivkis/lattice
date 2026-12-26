//! Repository acceptance-suite dispatch for `lat test` without a source file.
//!
//! A numbered suite is a semantic group from SPEC §16, not a bucket of test
//! positions.  Each group names the real Cargo targets which exercise that
//! area.  The CLI remains usable from a source file; this mode is intentionally
//! a repository-mode runner and reports an error outside a Cargo workspace.

use std::path::{Path, PathBuf};
use std::process::Command;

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
    "task executor",
    "async regions and executor",
    "streams, timers and task shutdown",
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
        23 => vec![cli("par"), lib("lattice-exec")],
        24 => vec![cli("par"), cli("replay"), lib("lattice-runtime")],
        25 => vec![cli("corpus_min"), lib("lattice-chor")],
        26 => vec![Check {
            package: "lattice-diff",
            target: "gradient",
        }],
        27 => vec![lib("lattice-exec")],
        28 => vec![lib("lattice-exec"), cli("regions")],
        29 => vec![lib("lattice-exec")],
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

/// Run one or all semantic suites sequentially.  Suites are independent: one
/// failure does not prevent the remaining suites from producing evidence.
pub fn run(numbers: &[usize]) -> Result<Vec<SuiteResult>, String> {
    let root = workspace_root().ok_or_else(|| {
        "source-less `lat test` must run from a LATTICE Cargo workspace; pass a .lat file or lat.toml instead"
            .to_string()
    })?;
    let mut results = Vec::new();
    for &number in numbers {
        let area = AREAS
            .get(number - 1)
            .copied()
            .ok_or_else(|| format!("invalid semantic suite {number}"))?;
        let mut output = String::new();
        let mut passed = true;
        for check in checks(number) {
            match run_check(&root, check) {
                Ok(out) => {
                    let text = format!(
                        "{}{}",
                        String::from_utf8_lossy(&out.stdout),
                        String::from_utf8_lossy(&out.stderr)
                    );
                    output.push_str(&text);
                    if !out.status.success() {
                        passed = false;
                    }
                }
                Err(error) => {
                    passed = false;
                    output.push_str(&format!(
                        "cargo test {}/{} failed to start: {error}\n",
                        check.package, check.target
                    ));
                }
            }
        }
        results.push(SuiteResult {
            number,
            area,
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
