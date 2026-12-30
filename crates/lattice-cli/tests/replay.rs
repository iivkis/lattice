//! `lat replay <file.lat> <file.latr>` (§12.6, §15.2).
//!
//! The program is re-run in deterministic mode and its event stream is compared
//! with the trace. The VM's observable events are capability checks, and source
//! programs do not reach a capability call yet, so the traces here are the
//! empty trace (identical) and traces that name events the program never made
//! (refused). Divergence on equal lengths is covered by the library tests in
//! `lattice-runtime::verify` and the VM test `capability_checks_are_recorded_in_order`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn dir(test: &str) -> PathBuf {
    let d = lattice_tool::scratch::base().join(format!("lat-replay-{}-{test}", std::process::id()));
    std::fs::create_dir_all(&d).unwrap();
    d
}

fn write(dir: &Path, name: &str, text: &str) -> PathBuf {
    let p = dir.join(name);
    std::fs::write(&p, text).unwrap();
    p
}

fn program(test: &str) -> PathBuf {
    write(&dir(test), "p.lat", "pub fn main() -> u64 {\n    1\n}\n")
}

fn replay(lat: &Path, latr: Option<&Path>) -> Output {
    let mut cmd = Command::new(BIN);
    cmd.arg("replay").arg(lat);
    if let Some(t) = latr {
        cmd.arg(t);
    }
    cmd.output().expect("run lat")
}

/// Diagnostics go to stdout in the CLI's report format; both streams are checked.
fn both(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn text(o: &Output) -> (String, String) {
    (
        String::from_utf8_lossy(&o.stdout).into_owned(),
        String::from_utf8_lossy(&o.stderr).into_owned(),
    )
}

#[test]
fn the_empty_v3_trace_of_a_pure_program_is_identical() {
    let lat = program("empty");
    let latr = write(&dir("empty"), "t.latr", "LATR\t3\t7\t0\n");
    let o = replay(&lat, Some(&latr));
    let (out, err) = text(&o);
    assert_eq!(o.status.code(), Some(0), "stderr: {err}");
    assert!(out.contains("replay identical over 0 records"), "{out}");
}

#[test]
fn a_v2_trace_verifies_without_a_determinism_claim() {
    let lat = program("v2");
    let latr = write(&dir("v2"), "t.latr", "LATR\t2\t7\t0\n");
    let o = replay(&lat, Some(&latr));
    let (out, err) = text(&o);
    assert_eq!(o.status.code(), Some(0), "stderr: {err}");
    assert!(err.contains("E8003/LATR_TOO_OLD"), "{err}");
    assert!(out.contains("no determinism claim"), "{out}");
}

#[test]
fn a_file_that_is_not_a_trace_is_refused() {
    let lat = program("bad");
    let latr = write(&dir("bad"), "t.latr", "hello\n");
    let o = replay(&lat, Some(&latr));
    assert_eq!(o.status.code(), Some(1));
    assert!(both(&o).contains("not a .latr trace"));
}

#[test]
fn a_trace_with_an_event_the_program_never_made_is_refused() {
    let lat = program("extra");
    let latr = write(
        &dir("extra"),
        "t.latr",
        "LATR\t3\t7\t1\n1\tsql\t0\tcap\tabc\t0\t-\t0\n",
    );
    let o = replay(&lat, Some(&latr));
    let (_, err) = text(&o);
    assert_eq!(o.status.code(), Some(1));
    assert!(
        err.contains("replay length differs: 1 recorded, 0 replayed"),
        "{err}"
    );
}

#[test]
fn a_record_count_that_disagrees_with_the_body_is_refused() {
    let lat = program("count");
    let latr = write(
        &dir("count"),
        "t.latr",
        "LATR\t3\t7\t2\n1\tsql\t0\tcap\tabc\t0\t-\t0\n",
    );
    let o = replay(&lat, Some(&latr));
    assert_eq!(o.status.code(), Some(1));
    assert!(both(&o).contains("declares 2 records but contains 1"));
}

#[test]
fn a_sequence_gap_is_refused() {
    let lat = program("gap");
    let latr = write(
        &dir("gap"),
        "t.latr",
        "LATR\t3\t7\t1\n2\tsql\t0\tcap\tabc\t0\t-\t0\n",
    );
    let o = replay(&lat, Some(&latr));
    assert_eq!(o.status.code(), Some(1));
    assert!(both(&o).contains("sequence gap: expected 1, found 2"));
}

#[test]
fn a_v2_sequence_gap_is_refused_before_the_old_trace_warning() {
    let lat = program("v2-gap");
    let latr = write(
        &dir("v2-gap"),
        "t.latr",
        "LATR\t2\t7\t1\n2\tsql\t0\tcap\tabc\t0\t-\t0\n",
    );
    let o = replay(&lat, Some(&latr));
    assert_eq!(o.status.code(), Some(1), "{}", both(&o));
    assert!(
        both(&o).contains("sequence gap: expected 1, found 2"),
        "{}",
        both(&o)
    );
    assert!(!both(&o).contains("E8003"), "{}", both(&o));
}

#[test]
fn an_old_trace_is_compared_instead_of_returning_early() {
    let lat = program("v2-compare");
    let latr = write(
        &dir("v2-compare"),
        "t.latr",
        "LATR\t2\t7\t1\n1\tsql\t0\tcap\tabc\t0\t-\t0\n",
    );
    let o = replay(&lat, Some(&latr));
    assert_eq!(o.status.code(), Some(1), "{}", both(&o));
    assert!(
        both(&o).contains("replay length differs: 1 recorded, 0 replayed"),
        "{}",
        both(&o)
    );
    assert!(!both(&o).contains("no determinism claim"), "{}", both(&o));
}

#[test]
fn run_trace_records_a_schedule_and_replays_byte_for_byte() {
    let lat = write(
        &dir("record-schedule"),
        "p.lat",
        "pub fn main() -> u64 {\n  let (a, b) = par { let a = 20; || let b = 22; };\n  a + b\n}\n",
    );
    let trace = dir("record-schedule").join("program.latr");
    let recorded = Command::new(BIN)
        .arg("run")
        .arg(&lat)
        .arg("--trace")
        .arg(&trace)
        .output()
        .unwrap();
    assert_eq!(recorded.status.code(), Some(0), "{}", both(&recorded));
    assert_eq!(String::from_utf8_lossy(&recorded.stdout).trim(), "42");
    let bytes = std::fs::read(&trace).unwrap();
    let text = String::from_utf8(bytes).unwrap();
    assert!(text.starts_with("LATR\t3\t0\t1\n"), "{text}");
    assert!(text.contains("\tschedule\t"), "{text}");

    let replayed = replay(&lat, Some(&trace));
    assert_eq!(replayed.status.code(), Some(0), "{}", both(&replayed));
    assert!(String::from_utf8_lossy(&replayed.stdout).contains("replay identical over 1 records"));

    let changed = write(
        &dir("record-schedule"),
        "changed.latr",
        &text.replacen("\tschedule\t", "\tschedule\t00", 1),
    );
    let diverged = replay(&lat, Some(&changed));
    assert_eq!(diverged.status.code(), Some(1), "{}", both(&diverged));
    assert!(both(&diverged).contains("REPLAY"), "{}", both(&diverged));
}

#[test]
fn a_missing_trace_is_a_usage_error() {
    let o = replay(&program("usage"), None);
    assert_eq!(o.status.code(), Some(2));
}

#[test]
fn a_parameterized_entry_uses_the_same_typed_arguments_as_run() {
    let lat = write(
        &dir("args"),
        "p.lat",
        "pub fn main(x: u64) -> u64 {\n    x + 1\n}\n",
    );
    let latr = write(&dir("args"), "t.latr", "LATR\t3\t7\t0\n");
    let o = Command::new(BIN)
        .args(["replay"])
        .arg(&lat)
        .arg(&latr)
        .args(["--entry", "main", "--arg", "41"])
        .output()
        .unwrap();
    assert_eq!(o.status.code(), Some(0), "{}", both(&o));
    assert!(String::from_utf8_lossy(&o.stdout).contains("replay identical over 0 records"));

    let missing = Command::new(BIN)
        .args(["replay"])
        .arg(&lat)
        .arg(&latr)
        .args(["--entry", "main"])
        .output()
        .unwrap();
    assert_eq!(missing.status.code(), Some(2));
    assert!(both(&missing).contains("expects 1 argument"));
}

#[test]
fn a_multi_par_trace_records_and_replays_byte_for_byte() {
    // Suites 23–24 replay evidence beyond the one-record toy (D-02): three
    // valued `par` joins record three `Schedule` events; recording twice
    // yields byte-identical traces and replaying one is identical.
    let src = "pub fn main() -> u64\n  eff() cost(time <= 100, work <= 100, mem = 0) {\n    let (a, b) = par { let a = 20; || let b = 22; };\n    let (c, d, e) = par { let c = 1; || let d = 2; || let e = 3; };\n    let (f, g) = par { let f = 10; || let g = 32; };\n    a + b + c + d + e + f + g\n  }\n";
    let lat = write(&dir("record-multi"), "p.lat", src);
    let record = |name: &str| -> Vec<u8> {
        let trace = dir("record-multi").join(name);
        let o = Command::new(BIN)
            .args([
                "run",
                lat.to_str().unwrap(),
                "--trace",
                trace.to_str().unwrap(),
            ])
            .output()
            .unwrap();
        assert_eq!(o.status.code(), Some(0), "{}", both(&o));
        assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "90");
        std::fs::read(&trace).unwrap()
    };
    let first = record("one.latr");
    let second = record("two.latr");
    assert_eq!(first, second, "recording is byte-identical across runs");
    let text = String::from_utf8(first).unwrap();
    assert!(text.starts_with("LATR\t3\t0\t3\n"), "{text}");

    let replayed = replay(&lat, Some(&dir("record-multi").join("one.latr")));
    assert_eq!(replayed.status.code(), Some(0), "{}", both(&replayed));
    assert!(
        both(&replayed).contains("replay identical over 3 records"),
        "{}",
        both(&replayed)
    );
}
