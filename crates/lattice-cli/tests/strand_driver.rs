//! Phase 2a of the strands model (D-104, `docs/design/ASYNC.md` §6):
//! a segmented entry function runs on the VM driver.
//!
//! `task::sleep(ns)` is a direct-style suspending intrinsic: lowering
//! registers the duration with the VM primitive and cuts the segment
//! (`Suspend` terminator, resume region parameters = live bindings);
//! erasure turns the entry into a poll function; `Machine::call` drives
//! it segment by segment on a virtual clock. The pins below cover the
//! cut protocol (a value live across a sleep survives), the entry-only
//! boundary (a helper that sleeps is refused at `check`), and the leg
//! honesty: JIT executes the poll function through the interpreter
//! (`jit: no machine code`); the native leg runs the tick through the
//! poll-protocol scheduler (`vm+jit+native` under `--backend all`).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(args: &[&str], name: &str, src: &str) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-strand-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let mut argv: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    argv.push(p.to_str().unwrap().to_string());
    Command::new(BIN).args(&argv).output().expect("run lat")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

const SLEEP_ONCE: &str = "pub fn main() -> u64\n\
                          \x20 eff() cost(time <= 32, work <= 32, mem = 0)\n\
                          {\n\
                          \x20 task::sleep(1000);\n\
                          \x20 let x = 41u64;\n\
                          \x20 x + 1\n\
                          }\n";

#[test]
fn sleep_in_main_runs_on_the_driver() {
    let check = run(&["check"], "sleep-check", SLEEP_ONCE);
    assert!(check.status.success(), "check refused: {}", text(&check));
    let out = run(&["run"], "sleep", SLEEP_ONCE);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert!(t.trim().ends_with("42"), "expected 42: {t}");
}

#[test]
fn a_value_live_across_sleep_survives_the_cut() {
    // `x` is defined before the first cut and used after it; `y` crosses
    // the second. Both must ride the resume parameters.
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let x = 40u64;\n\
               \x20 task::sleep(100);\n\
               \x20 let y = x + 1;\n\
               \x20 task::sleep(0);\n\
               \x20 y + 1\n\
               }\n";
    let out = run(&["run"], "live-across", src);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert!(t.trim().ends_with("42"), "expected 42: {t}");
}

#[test]
fn sleep_zero_still_runs() {
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 32, work <= 32, mem = 0)\n\
               {\n\
               \x20 task::sleep(0);\n\
               \x20 42\n\
               }\n";
    let out = run(&["run"], "sleep-zero", src);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert!(t.trim().ends_with("42"), "expected 42: {t}");
}

#[test]
fn sleep_in_a_helper_is_refused_at_check() {
    // Phase 2a scope: only entry roots segment. A helper that sleeps would
    // need the cut to cross a call frame (nursery, phase 3); refusing at
    // `check` is the honest boundary, not a silent no-op sleep.
    let src = "pub fn nap() -> u64\n\
               \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
               {\n\
               \x20 task::sleep(5);\n\
               \x20 1\n\
               }\n\
               pub fn main() -> u64\n\
               \x20 eff() cost(time <= 32, work <= 32, mem = 0)\n\
               {\n\
               \x20 nap() + nap()\n\
               }\n";
    let out = run(&["check"], "helper-sleep", src);
    let t = text(&out);
    assert!(!out.status.success(), "helper sleep accepted: {t}");
    assert!(t.contains("E3007/SUSPEND_CONTEXT"), "got: {t}");
}

#[test]
fn a_sleep_test_passes_vm_jit_and_native() {
    let src = "#[test]\n\
               pub fn sleep_test() -> bool\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 task::sleep(10);\n\
               \x20 let x = 41u64;\n\
               \x20 x + 1 == 42\n\
               }\n";
    let out = run(&["test", "--backend", "all"], "sleep-test", src);
    let t = text(&out);
    assert!(out.status.success(), "test run failed: {t}");
    assert!(t.contains("1 passed"), "got: {t}");
    assert!(
        t.contains("(vm+jit+native"),
        "the native leg must run the tick, got: {t}"
    );
}

#[test]
fn the_native_build_accepts_a_segmented_entry() {
    let ll = lattice_tool::scratch::base()
        .join(format!("lat-strand-{}", std::process::id()))
        .join("sleep-native.ll");
    let out = run(
        &["build", "--target", "llvm-ir", "-o", ll.to_str().unwrap()],
        "sleep-native",
        SLEEP_ONCE,
    );
    let t = text(&out);
    assert!(
        out.status.success(),
        "native build refused a segmented entry: {t}"
    );
}

#[test]
fn the_driver_is_deterministic() {
    // Same program, two runs: byte-identical stdout. The virtual clock and
    // the cut schedule are functions of the program, not of wall time.
    let a = run(&["run"], "det-a", SLEEP_ONCE);
    let b = run(&["run"], "det-b", SLEEP_ONCE);
    assert!(a.status.success() && b.status.success());
    assert_eq!(a.stdout, b.stdout);
}

#[test]
fn the_sync_control_still_runs() {
    let out = run(
        &["run"],
        "sync",
        "pub fn main() -> u64 {\n\x20 let x = 41u64;\n\x20 x + 1\n}\n",
    );
    assert!(
        out.status.success(),
        "a plain program stopped working: {}",
        text(&out)
    );
    assert!(
        text(&out).trim().ends_with("42"),
        "expected 42: {}",
        text(&out)
    );
}
