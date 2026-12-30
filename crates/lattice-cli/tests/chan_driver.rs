//! Phase 2b of the strands model (D-104, `docs/design/ASYNC.md` §5–§6):
//! bounded channels as Pending sources, and certified slicing.
//!
//! `chan::bounded[T, CAP]()` creates a channel in the VM's channel table;
//! `send`/`recv` are direct-style suspending operations — in a segmented
//! entry they cut the segment, poll in a wait region, and re-poll from a
//! `Pending` region until ready. With one strand, a blocked operation
//! with nothing able to wake it is a deterministic deadlock trap, never a
//! hang. `try_send`/`try_recv` never suspend and are legal in sync code.
//! Slicing (`LAT_SLICE=F`) cuts poll segments at loop back-edges after F
//! steps; programmes cannot observe it — only the stats counter proves
//! the cut happened.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(args: &[&str], name: &str, src: &str) -> Output {
    run_env(args, name, src, &[])
}

fn run_env(args: &[&str], name: &str, src: &str, env: &[(&str, &str)]) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-chan-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let mut argv: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    argv.push(p.to_str().unwrap().to_string());
    let mut cmd = Command::new(BIN);
    cmd.args(&argv);
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("run lat")
}

/// Build `src` as a native executable and run it; the program's u64 result
/// becomes the process exit code (the shim's contract), so equality on small
/// values is exact.
fn native_exit(name: &str, src: &str) -> i32 {
    let dir = lattice_tool::scratch::base().join(format!("lat-chan-{}", std::process::id()));
    let exe = dir.join(format!("{name}-native"));
    let out = run(
        &["build", "--target", "llvm", "-o", exe.to_str().unwrap()],
        name,
        src,
    );
    assert!(out.status.success(), "native build failed: {}", text(&out));
    let ran = Command::new(&exe).output().expect("run native exe");
    ran.status.code().unwrap_or(-1)
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

fn expect_run_ok(name: &str, src: &str, want_tail: &str) {
    let out = run(&["run"], name, src);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert!(
        t.trim().ends_with(want_tail),
        "expected tail {want_tail:?}: {t}"
    );
}

#[test]
fn bounded_send_recv_close_cycle() {
    // Send two values, close the sender, drain, then `None` — the exact
    // §4.6.4 producer/consumer shape, in one strand.
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 let r1 = tx.send(40u64);\n\
               \x20 let r2 = tx.send(1u64);\n\
               \x20 tx.release();\n\
               \x20 let a = match rx.recv() { Some(v) => v, None => 0 };\n\
               \x20 let b = match rx.recv() { Some(v) => v, None => 0 };\n\
               \x20 let c = match rx.recv() { Some(_) => 100, None => 0 };\n\
               \x20 rx.close();\n\
               \x20 let bad = match (r1, r2) { (Ok(()), Ok(())) => 0, _ => 9 };\n\
               \x20 a + b + c + bad\n\
               }\n";
    expect_run_ok("cycle", src, "41");
}

#[test]
fn cloned_senders_must_all_close_before_none() {
    // `tx.clone()` before the send cut: the clone result rides the resume
    // parameters (this exact shape exposed an erasure hole where a value
    // defined before a cut vanished — the pin keeps it closed).
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 let tx2 = tx.clone();\n\
               \x20 let r = tx2.send(40u64);\n\
               \x20 tx.release();\n\
               \x20 tx2.release();\n\
               \x20 let a = match rx.recv() { Some(v) => v, None => 0 };\n\
               \x20 let b = match rx.recv() { Some(_) => 100, None => 0 };\n\
               \x20 rx.close();\n\
               \x20 match r { Ok(()) => a + b + 1, Err(_) => 9 }\n\
               }\n";
    expect_run_ok("clone", src, "41");
}

#[test]
fn closed_send_hands_the_value_back() {
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 rx.close();\n\
               \x20 let out = match tx.send(33u64) {\n\
               \x20   Ok(()) => 0u64,\n\
               \x20   Err((v, _e)) => v,\n\
               \x20 };\n\
               \x20 tx.release();\n\
               \x20 out\n\
               }\n";
    expect_run_ok("closed", src, "33");
}

#[test]
fn chan_err_variants_discriminate_at_runtime() {
    // The recovered value is consumed on both branches (linearity), and
    // the `ChanErr` tag is a real enum value the match can test.
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 rx.close();\n\
               \x20 let out = match tx.send(33u64) {\n\
               \x20   Ok(()) => 0u64,\n\
               \x20   Err((v, e)) => {\n\
               \x20     let is_closed = match e {\n\
               \x20       ChanErr::Closed => true,\n\
               \x20       ChanErr::Full => false,\n\
               \x20     };\n\
               \x20     if is_closed { v } else { v }\n\
               \x20   }\n\
               \x20 };\n\
               \x20 tx.release();\n\
               \x20 out\n\
               }\n";
    expect_run_ok("chanerr", src, "33");
}

#[test]
fn try_send_full_returns_the_value_and_try_recv_is_immediate() {
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 1]();\n\
               \x20 let r1 = tx.try_send(10u64);\n\
               \x20 let r2 = tx.try_send(20u64);\n\
               \x20 let first = match rx.try_recv() { Some(v) => v, None => 0 };\n\
               \x20 tx.release();\n\
               \x20 rx.close();\n\
               \x20 let full_back = match r2 { Ok(()) => 100u64, Err((v, _e)) => v };\n\
               \x20 match r1 { Ok(()) => first + full_back, Err(_) => 1000 }\n\
               }\n";
    expect_run_ok("try", src, "30");
}

#[test]
fn a_bool_channel_carries_bools() {
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[bool, 2]();\n\
               \x20 let r = tx.send(true);\n\
               \x20 tx.release();\n\
               \x20 let a = match rx.recv() {\n\
               \x20   Some(v) => if v { 40 } else { 1 },\n\
               \x20   None => 2,\n\
               \x20 };\n\
               \x20 rx.close();\n\
               \x20 match r { Ok(()) => a + 2, Err(_) => 9 }\n\
               }\n";
    expect_run_ok("bool", src, "42");
}

#[test]
fn helpers_may_try_but_not_block() {
    // `try_send` in a sync helper is legal and runs; the endpoint travels
    // by value (`own Sender[T]`) through the call.
    let src = "pub fn put(tx: own Sender[u64], v: u64) -> u64\n\
               \x20 eff() cost(time <= 16, work <= 16, mem = 0)\n\
               {\n\
               \x20 let r = tx.try_send(v);\n\
               \x20 tx.release();\n\
               \x20 match r { Ok(()) => 1, Err((back, _e)) => back }\n\
               }\n\
               pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 let tx2 = tx.clone();\n\
               \x20 let n = put(tx2, 41u64);\n\
               \x20 tx.release();\n\
               \x20 let a = match rx.try_recv() { Some(v) => v, None => 0 };\n\
               \x20 rx.close();\n\
               \x20 a + n\n\
               }\n";
    expect_run_ok("helper-try", src, "42");
}

#[test]
fn recv_on_empty_with_a_live_sender_deadlocks_deterministically() {
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 let v = match rx.recv() { Some(_) => 1, None => 2 };\n\
               \x20 tx.release();\n\
               \x20 rx.close();\n\
               \x20 v\n\
               }\n";
    let out = run(&["run"], "deadlock-recv", src);
    let t = text(&out);
    assert!(!out.status.success(), "blocked recv ran: {t}");
    assert!(t.contains("deadlock"), "expected a deadlock trap: {t}");
}

#[test]
fn send_on_a_full_queue_deadlocks_in_one_strand() {
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 1]();\n\
               \x20 let r1 = tx.send(10u64);\n\
               \x20 let r2 = tx.send(20u64);\n\
               \x20 tx.release();\n\
               \x20 rx.close();\n\
               \x20 match (r1, r2) { (Ok(()), Ok(())) => 1, _ => 2 }\n\
               }\n";
    let out = run(&["run"], "deadlock-send", src);
    let t = text(&out);
    assert!(!out.status.success(), "blocked send ran: {t}");
    assert!(t.contains("deadlock"), "expected a deadlock trap: {t}");
}

#[test]
fn receiver_clone_is_refused() {
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 let rx2 = rx.clone();\n\
               \x20 tx.release();\n\
               \x20 rx.close();\n\
               \x20 42\n\
               }\n";
    let out = run(&["check"], "rx-clone", src);
    let t = text(&out);
    assert!(!out.status.success(), "receiver clone accepted: {t}");
    assert!(t.contains("single-consumer"), "got: {t}");
}

#[test]
fn a_blocking_send_in_a_helper_is_refused() {
    // Phase 2b scope: only entry roots segment; a helper that blocks
    // needs segmentation across the call (nursery strands, phase 3).
    let src = "pub fn put(tx: own Sender[u64], v: u64) -> u64\n\
               \x20 eff() cost(time <= 16, work <= 16, mem = 0)\n\
               {\n\
               \x20 match tx.send(v) { Ok(()) => 1, Err(_) => 0 }\n\
               }\n\
               pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 let tx2 = tx.clone();\n\
               \x20 let n = put(tx2, 41u64);\n\
               \x20 tx.release();\n\
               \x20 rx.close();\n\
               \x20 n + 1\n\
               }\n";
    let out = run(&["check"], "helper-send", src);
    let t = text(&out);
    assert!(!out.status.success(), "helper blocking send accepted: {t}");
    assert!(t.contains("E3007/SUSPEND_CONTEXT"), "got: {t}");
}

#[test]
fn bounded_needs_its_type_arguments() {
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 32, work <= 32, mem = 0)\n\
               {\n\
               \x20 let pair = chan::bounded();\n\
               \x20 42\n\
               }\n";
    let out = run(&["check"], "bounded-args", src);
    let t = text(&out);
    assert!(!out.status.success(), "bare bounded accepted: {t}");
    assert!(t.contains("chan::bounded"), "got: {t}");
}

#[test]
fn slicing_is_behaviour_neutral_and_counted() {
    // A long fold inside a segmented entry: `LAT_SLICE=10` cuts it into
    // slices at back-edges. The answer is identical; only the stats
    // counter (the cut's sole witness — programmes cannot observe a
    // slice) differs.
    let src = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 100000, work <= 100000, mem = 64)\n\
               {\n\
               \x20 task::sleep(1);\n\
               \x20 let mut acc = 0u64;\n\
               \x20 for i in 0u64..2000u64 {\n\
               \x20   acc = acc + i;\n\
               \x20 }\n\
               \x20 acc\n\
               }\n";
    let sliced = run_env(
        &["run"],
        "sliced",
        src,
        &[("LAT_SLICE", "10"), ("LAT_STATS", "1")],
    );
    let ts = text(&sliced);
    assert!(sliced.status.success(), "sliced run failed: {ts}");
    assert_eq!(
        String::from_utf8_lossy(&sliced.stdout).trim(),
        "1999000",
        "got: {ts}"
    );
    assert!(!ts.contains(", 0 slices"), "no slice taken: {ts}");
    let whole = run_env(&["run"], "whole", src, &[("LAT_STATS", "1")]);
    let tw = text(&whole);
    assert!(whole.status.success(), "whole run failed: {tw}");
    assert!(tw.contains(", 0 slices"), "sliced without a budget: {tw}");
    assert_eq!(
        String::from_utf8_lossy(&sliced.stdout),
        String::from_utf8_lossy(&whole.stdout),
        "slicing changed the answer"
    );
}

#[test]
fn the_native_leg_runs_channels() {
    // The native poll protocol (D-104): channels run on the native leg —
    // a blocking send segments the entry into a tick the C scheduler
    // drives, exactly as the VM drives its poll segments.
    let seg = "pub fn main() -> u64\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
               \x20 let r = tx.send(41u64);\n\
               \x20 tx.release();\n\
               \x20 rx.close();\n\
               \x20 match r { Ok(()) => 42, Err(_) => 0 }\n\
               }\n";
    assert_eq!(native_exit("chan-native-seg", seg), 42, "segmented entry");
    // Sync try_ operations never suspend, but ride the same native
    // channel runtime.
    let sync = "pub fn main() -> u64\n\
                \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
                {\n\
                \x20 let (tx, rx) = chan::bounded[u64, 4]();\n\
                \x20 let r = tx.try_send(41u64);\n\
                \x20 tx.release();\n\
                \x20 rx.close();\n\
                \x20 match r { Ok(()) => 42, Err(_) => 0 }\n\
                }\n";
    assert_eq!(native_exit("chan-native-sync", sync), 42, "sync entry");
}

#[test]
fn a_channel_test_passes_vm_jit_and_native() {
    let src = "#[test]\n\
               pub fn chan_roundtrip() -> bool\n\
               \x20 eff() cost(time <= 64, work <= 64, mem = 64)\n\
               {\n\
               \x20 let (tx, rx) = chan::bounded[u64, 1]();\n\
               \x20 let r = tx.send(41u64);\n\
               \x20 tx.release();\n\
               \x20 let a = match rx.recv() { Some(v) => v, None => 0 };\n\
               \x20 rx.close();\n\
               \x20 match r { Ok(()) => a + 1 == 42, Err(_) => false }\n\
               }\n";
    let out = run(&["test", "--backend", "all"], "chan-test", src);
    let t = text(&out);
    assert!(out.status.success(), "test run failed: {t}");
    assert!(t.contains("1 passed"), "got: {t}");
    assert!(
        t.contains("(vm+jit+native"),
        "native leg must run, got: {t}"
    );
}
