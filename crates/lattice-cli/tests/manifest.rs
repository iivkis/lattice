//! `lat.toml` (§1.2) as the single source of build settings — D-06.
//!
//! Before this, every command worked on one file and the manifest was parsed but
//! never read: `[quality] profile`, `[solver] budget_steps`, `[runtime]
//! executor`/`deterministic` and `[capabilities] allowed` had no effect. Each
//! test below pins one setting at the place where it becomes observable, because
//! "the field is parsed" is not the same claim as "the field changes a verdict".

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).to_string()
}

/// A fresh project tree; `tag` keeps parallel tests apart.
fn project(tag: &str, manifest: Option<&str>, program: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("lat-manifest-it-{}-{tag}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    if let Some(m) = manifest {
        std::fs::write(dir.join("lat.toml"), m).unwrap();
    }
    std::fs::write(dir.join("src/main.lat"), program).unwrap();
    dir
}

fn check(path: &Path) -> Output {
    lat(&["check", path.to_str().unwrap()])
}

const LIB_PROGRAM: &str = r#"
pub fn ok() -> Result[u64, u64]
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  Ok(1)
}

pub fn helper(x: u64) -> u64
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  pick(x)
}

fn pick(x: u64) -> u64
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  x + 1
}
"#;

/// `[quality] profile = "standard"` + `[package] kind = "lib"`: the strict-only
/// gates `E7004`/`E7006…` are off and `pub` items are policy roots, so the same
/// source that is rejected without a manifest is accepted with one. The manifest
/// is found by walking up from the *program*.
#[test]
fn the_manifest_is_found_upwards_from_the_program() {
    let dir = project(
        "upwards",
        Some("[package]\nname = \"demo\"\nkind = \"lib\"\n\n[quality]\nprofile = \"standard\"\n"),
        LIB_PROGRAM,
    );
    let o = check(&dir.join("src/main.lat"));
    assert_eq!(
        o.status.code(),
        Some(0),
        "standard+lib should accept:\n{}",
        stdout(&o)
    );

    // The same source with no manifest: §1.2 defaults (strict, bin).
    let bare = project("upwards-bare", None, LIB_PROGRAM);
    let o = check(&bare.join("src/main.lat"));
    let text = stdout(&o);
    assert_ne!(o.status.code(), Some(0));
    assert!(text.contains("E7001"), "{text}");
    assert!(text.contains("E7004"), "{text}");
}

/// `lat check lat.toml` compiles the manifest's `[package] entry`, resolved next
/// to the manifest.
#[test]
fn a_manifest_argument_names_its_entry() {
    let dir = project(
        "entry",
        Some("[package]\nname = \"demo\"\nentry = \"src/main.lat\"\n"),
        LIB_PROGRAM,
    );
    let o = check(&dir.join("lat.toml"));
    // Strict + bin: rejected for a policy reason, but the *program* parsed and
    // was analysed — i.e. the argument was resolved to `src/main.lat`, not read
    // as LATTICE source.
    let text = stdout(&o);
    assert!(text.contains("E7001") || text.contains("E7004"), "{text}");
    assert!(
        !text.contains("E1002"),
        "the manifest was parsed as source:\n{text}"
    );
}

/// Without a manifest the §1.2 defaults hold, and the default profile is
/// `strict` — not a lenient fallback. `E7004` is strict-only, so it is the
/// witness.
#[test]
fn without_a_manifest_the_spec_defaults_apply() {
    let dir = project("defaults", None, LIB_PROGRAM);
    let o = check(&dir.join("src/main.lat"));
    let text = stdout(&o);
    assert!(text.contains("E7004"), "strict is not the default:\n{text}");
}

/// `profile` has exactly two values; `off` is not one of them (§8, R-11), and
/// the diagnostic comes from the manifest parser rather than from a panic.
#[test]
fn profile_off_is_rejected_by_the_parser() {
    let dir = project(
        "profile-off",
        Some("[package]\nname = \"d\"\n\n[quality]\nprofile = \"off\"\n"),
        LIB_PROGRAM,
    );
    let o = check(&dir.join("src/main.lat"));
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(1), "{text}");
    assert!(text.contains("E1002"), "{text}");
    assert!(text.contains("profile \"off\""), "{text}");
}

/// There is no CLI override for the profile — the manifest declares it (§1.2,
/// §8). An unknown flag is a usage error, never a silent default.
#[test]
fn there_is_no_cli_profile_override() {
    let dir = project("no-override", None, LIB_PROGRAM);
    let o = lat(&[
        "check",
        dir.join("src/main.lat").to_str().unwrap(),
        "--profile",
        "standard",
    ]);
    let text = stderr(&o);
    assert_eq!(o.status.code(), Some(2), "{text}");
    assert!(text.contains("unknown flag"), "{text}");
}

const FOLD: &str = r#"
pub fn sum_to(n: u64) -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  fold (i = 0, acc = 0)
    meas(n - i, LINEAR) inv(i <= n) init by lia
  {
    if i < n { next i = i + 1, acc = acc + 1; } else { done acc; }
  }
}
"#;

/// `[solver] budget_steps` counts solver steps, so a budget of 1 turns a proof
/// into `E4002/SOLVER_BUDGET` — and the same input gives the same verdict twice.
#[test]
fn budget_steps_is_a_deterministic_step_budget() {
    let tight = project("budget-tight", Some("[solver]\nbudget_steps = 1\n"), FOLD);
    let o = check(&tight.join("src/main.lat"));
    let first = stdout(&o);
    assert_eq!(o.status.code(), Some(1), "{first}");
    assert!(first.contains("E4002"), "{first}");
    assert!(first.contains("SOLVER_BUDGET"), "{first}");
    let again = check(&tight.join("src/main.lat"));
    assert_eq!(stdout(&again), first, "the verdict is not deterministic");

    let roomy = project(
        "budget-roomy",
        Some("[solver]\nbudget_steps = 20000\n"),
        FOLD,
    );
    let o = check(&roomy.join("src/main.lat"));
    assert_eq!(
        o.status.code(),
        Some(0),
        "20 000 steps should prove it:\n{}",
        stdout(&o)
    );
}

/// `[runtime] executor`/`deterministic` reach `lat run`: reported by
/// `run --json`, and `deterministic` implies the single-thread schedule (§12.6).
#[test]
fn runtime_settings_reach_run() {
    let dir = project(
        "runtime",
        Some("[package]\nname = \"r\"\n\n[runtime]\nexecutor = \"single\"\ndeterministic = true\n"),
        "pub fn main() -> u64\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  3\n}\n",
    );
    let o = lat(&["run", dir.join("src/main.lat").to_str().unwrap(), "--json"]);
    let text = stdout(&o);
    assert!(text.contains("\"executor\":\"single\""), "{text}");
    assert!(text.contains("\"deterministic\":true"), "{text}");

    // A multi manifest plus `--deterministic` resolves to a single schedule.
    let multi = project(
        "runtime-flag",
        Some("[package]\nname = \"r\"\n\n[runtime]\nexecutor = \"multi\"\ndeterministic = false\n"),
        "pub fn main() -> u64\n  eff() cost(time <= 2, work <= 2, mem = 0)\n{\n  3\n}\n",
    );
    let o = lat(&[
        "run",
        multi.join("src/main.lat").to_str().unwrap(),
        "--json",
        "--deterministic",
    ]);
    let text = stdout(&o);
    assert!(text.contains("\"executor\":\"single\""), "{text}");
    assert!(text.contains("\"deterministic\":true"), "{text}");
}

/// `[capabilities] allowed` is the upper bound of the runtime grant (§4.4):
/// `--caps` may narrow it and may not exceed it (`E8002`), and without `--caps`
/// the manifest's allowance is what is granted.
#[test]
fn capabilities_allowed_bounds_the_runtime_grant() {
    let manifest = "[package]\nname = \"c\"\n\n[capabilities]\nallowed = [\"sql\"]\n";
    let program = r#"
pub fn use_sql(cap: &Cap[sql], x: u64) -> u64
  eff(sql) cost(time <= 4, work <= 4, mem = 0)
{
  x + 1
}

pub fn main() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  3
}
"#;
    let dir = project("caps", Some(manifest), program);
    let path = dir.join("src/main.lat");
    let path = path.to_str().unwrap();

    let o = lat(&["run", path, "--caps", "net"]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(1), "{text}");
    assert!(text.contains("E8002"), "{text}");
    assert!(text.contains("`net`"), "{text}");

    let o = lat(&["run", path, "--caps", "sql", "--json"]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    assert!(stdout(&o).contains("\"caps\":[\"sql\"]"));

    // No `--caps`: the grant is the manifest's allowance, not "everything".
    let o = lat(&["run", path, "--json"]);
    assert!(stdout(&o).contains("\"caps\":[\"sql\"]"), "{}", stdout(&o));
}

/// A malformed manifest is a diagnostic about the manifest, at its line, with a
/// rejection exit code — never a panic and never a silent default.
#[test]
fn a_broken_manifest_is_a_diagnostic_not_a_panic() {
    for (tag, body) in [
        ("garbage", "this is not toml\n"),
        ("zero-budget", "[solver]\nbudget_steps = 0\n"),
        ("bad-executor", "[runtime]\nexecutor = \"threads\"\n"),
        ("bad-kind", "[package]\nkind = \"library\"\n"),
    ] {
        let dir = project(tag, Some(body), LIB_PROGRAM);
        let o = check(&dir.join("src/main.lat"));
        let text = stdout(&o);
        assert_eq!(o.status.code(), Some(1), "{tag}: {text}");
        assert!(text.contains("E1002"), "{tag}: {text}");
        assert!(!text.contains("panicked"), "{tag}: {text}");
    }
}
