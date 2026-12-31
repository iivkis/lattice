//! The VM's two ceilings are *policy*, and `LAT_STEPS`/`LAT_ARENA` are the levers
//! (`DEVIATIONS.md` D-136, `docs/tools/DEBUGGING.md`).
//!
//! Both ceilings are liveness guards, not semantics: the step counter stops a
//! non-terminating program with a diagnostic instead of a hung gate, and the arena
//! cap turns "this run needs more memory" into `E5005` instead of an out-of-memory
//! kill. The mechanism — a counter compared once per step, a bump allocator with a
//! byte limit — has always taken a number; what was missing was a way to give it a
//! different one. These tests pin the four answers that matter: the default still
//! refuses, `0` removes the ceiling, a number is exactly that number, and a value
//! that does not parse falls back to the default rather than silently lifting it.
//!
//! The limits are read once, when the machine is built, so each case is its own
//! process: an override cannot leak into the case next door.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

/// A loop whose body is five operations: at the default ceiling it fits 3.3 M
/// iterations and refuses 5 M (`~3` LIR steps per iteration, measured).
const LOOP: &str = "
pub fn main(n: u64) -> u64 eff() {
    let mut i = 0u64;
    let mut s = 0u64;
    while i < n { s = s + 1u64; i = i + 1u64; }
    s
}
";

/// One long-lived vector, grown one `u64` at a time: 3 M elements is 24 MiB of
/// lanes, and the bump allocator pays for the reallocation history on top.
const GROW: &str = "
pub fn main(n: u64) -> u64 eff() {
    let mut v: own Vec[u64] = Vec::new();
    let mut i = 0u64;
    while i < n { v.push(i); i = i + 1u64; }
    let r = v.len();
    v.free();
    r
}
";

fn scratch(test: &str, source: &str) -> PathBuf {
    let dir =
        lattice_tool::scratch::base().join(format!("lat-limits-{}-{test}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("program.lat");
    std::fs::write(&path, source).unwrap();
    path
}

fn both(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    )
}

/// `lat run` with `env` applied on top of the inherited environment.
fn run_with(path: &Path, arg: &str, env: &[(&str, &str)]) -> Output {
    let mut cmd = Command::new(BIN);
    cmd.args(["run", path.to_str().unwrap(), "--arg", arg]);
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("run lat")
}

fn assert_refused(output: &Output, subcode: &str, note: &str) {
    assert_ne!(output.status.code(), Some(0), "{note}: {}", both(output));
    assert!(
        both(output).contains(subcode),
        "{note}: expected `{subcode}`, got {}",
        both(output)
    );
}

fn assert_fits(output: &Output, expected: &str, note: &str) {
    assert_eq!(output.status.code(), Some(0), "{note}: {}", both(output));
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).trim(),
        expected,
        "{note}: {}",
        both(output)
    );
}

#[test]
fn the_default_step_ceiling_still_refuses_a_long_run() {
    let path = scratch("default-steps", LOOP);
    let out = run_with(&path, "5000000", &[]);
    assert_refused(&out, "E4005/VM", "default ceiling");
}

#[test]
fn lat_steps_zero_lifts_the_ceiling() {
    let path = scratch("steps-off", LOOP);
    let out = run_with(&path, "5000000", &[("LAT_STEPS", "0")]);
    assert_fits(&out, "5000000", "LAT_STEPS=0");
}

#[test]
fn lat_steps_is_a_number_not_a_switch() {
    let path = scratch("steps-number", LOOP);
    // 5 M iterations need ~10.5 M steps: 20 M is enough, and 2 M is not enough for
    // even the short run — the ceiling moved in both directions.
    assert_fits(
        &run_with(&path, "5000000", &[("LAT_STEPS", "20000000")]),
        "5000000",
        "LAT_STEPS=20000000",
    );
    assert_refused(
        &run_with(&path, "1000000", &[("LAT_STEPS", "2000000")]),
        "E4005/VM",
        "LAT_STEPS=2000000",
    );
}

#[test]
fn an_unparsable_lat_steps_keeps_the_default() {
    let path = scratch("steps-junk", LOOP);
    // A typo must not be read as "unlimited": the fallback is the ceiling.
    for value in ["abc", "", "1e9", "-1"] {
        assert_refused(
            &run_with(&path, "5000000", &[("LAT_STEPS", value)]),
            "E4005/VM",
            &format!("LAT_STEPS={value:?}"),
        );
    }
}

#[test]
fn the_default_arena_refuses_a_twenty_four_mebibyte_vector() {
    let path = scratch("default-arena", GROW);
    let out = run_with(&path, "3000000", &[("LAT_STEPS", "0")]);
    assert_refused(&out, "E5005/VM", "default arena");
    assert!(
        both(&out).contains("arena exhausted"),
        "the refusal names the arena: {}",
        both(&out)
    );
}

#[test]
fn lat_arena_zero_lifts_the_ceiling_to_the_pointer_space() {
    let path = scratch("arena-off", GROW);
    let out = run_with(&path, "3000000", &[("LAT_STEPS", "0"), ("LAT_ARENA", "0")]);
    assert_fits(&out, "3000000", "LAT_ARENA=0");
}

#[test]
fn lat_arena_is_a_number_of_bytes() {
    let path = scratch("arena-number", GROW);
    // 96 MiB covers 24 MiB of lanes plus the reallocation history the bump
    // allocator keeps; 8 MiB (the default) does not.
    assert_fits(
        &run_with(
            &path,
            "3000000",
            &[("LAT_STEPS", "0"), ("LAT_ARENA", "100663296")],
        ),
        "3000000",
        "LAT_ARENA=96Mi",
    );
    assert_refused(
        &run_with(
            &path,
            "3000000",
            &[("LAT_STEPS", "0"), ("LAT_ARENA", "8388608")],
        ),
        "E5005/VM",
        "LAT_ARENA=8Mi",
    );
}
