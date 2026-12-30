//! Phase 3 of the strands model (D-104, `docs/design/ASYNC.md` §5): the
//! structured nursery — `task::scope(|scope, held| ...)` with
//! `scope.spawn(f(args))` and `scope.join(h)` — is the only spawn
//! surface. Spawned fns are segmented entries run as strands by the VM
//! scheduler (round-robin, certified slices inside workers included);
//! joining suspends until the task finishes; the scope exit auto-joins
//! whatever was not joined explicitly. A run where every strand is
//! blocked is a deterministic deadlock trap, never a hang. The native
//! leg runs the same strands through the poll protocol (ticks +
//! scheduler in the hosted runtime).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(args: &[&str], name: &str, src: &str) -> Output {
    run_env(args, name, src, &[])
}

fn run_env(args: &[&str], name: &str, src: &str, env: &[(&str, &str)]) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-nurs-{}", std::process::id()));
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
    let dir = lattice_tool::scratch::base().join(format!("lat-nurs-{}", std::process::id()));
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

fn expect_refused(name: &str, src: &str, want: &str) {
    let out = run(&["run"], name, src);
    let t = text(&out);
    assert!(!out.status.success(), "run unexpectedly succeeded: {t}");
    assert!(t.contains(want), "expected {want:?} in: {t}");
}

const WORKER_SEND: &str = r#"fn worker(tx: own Sender[u64], v: u64) -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  let r = match tx.send(v + 1) {
    Ok(()) => 40,
    Err((w, ChanErr::Closed)) => w,
    Err((w, ChanErr::Full)) => w
  };
  tx.release();
  r
}
"#;

#[test]
fn spawn_join_recv_roundtrip() {
    // The canonical nursery shape: spawn a producer, join it (the body
    // suspends on the join, the scheduler runs the worker), then drain
    // the value it sent. 42 (sent) + 1 (main's tail) = 43.
    let src = format!(
        "{WORKER_SEND}\npub fn main() -> u64\n  eff() cost(time <= 128, work <= 128, mem = 0)\n{{\n  let (tx, rx) = chan::bounded[u64, 4]();\n  let out = task::scope(|scope, held| {{\n    let h = scope.spawn(worker(tx, 41));\n    let jr = scope.join(h);\n    let got = match jr {{\n      40 => match rx.recv() {{ Some(v) => v, None => 0 }},\n      _ => 0\n    }};\n    rx.close();\n    got\n  }});\n  out + 1\n}}\n"
    );
    expect_run_ok("nurs-join-recv", &src, "43");
}

#[test]
fn body_recv_before_join_switches_to_the_worker() {
    // The body blocks on the channel *before* joining: with the worker
    // not yet started, only the scheduler switching strands lets the
    // send happen. 42 + 40 = 82.
    let src = format!(
        "{WORKER_SEND}\npub fn main() -> u64\n  eff() cost(time <= 128, work <= 128, mem = 0)\n{{\n  let (tx, rx) = chan::bounded[u64, 4]();\n  let out = task::scope(|scope, held| {{\n    let h = scope.spawn(worker(tx, 41));\n    let got = match rx.recv() {{ Some(v) => v, None => 0 }};\n    let jr = scope.join(h);\n    rx.close();\n    got + jr\n  }});\n  out\n}}\n"
    );
    expect_run_ok("nurs-recv-first", &src, "82");
}

#[test]
fn scope_exit_auto_joins_unjoined_tasks() {
    // Two workers, neither joined explicitly: the values arrive over
    // the channel and the scope exit still waits for both tasks
    // (structured concurrency — no orphans). 10 + 32 = 42.
    let src = r#"fn worker(tx: own Sender[u64], v: u64) -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  let r = match tx.send(v) {
    Ok(()) => 1,
    Err((w, ChanErr::Closed)) => w,
    Err((w, ChanErr::Full)) => w
  };
  tx.release();
  r
}

pub fn main() -> u64
  eff() cost(time <= 256, work <= 256, mem = 0)
{
  let (tx, rx) = chan::bounded[u64, 4]();
  let tx2 = tx.clone();
  let out = task::scope(|scope, held| {
    let _h1 = scope.spawn(worker(tx, 10));
    let _h2 = scope.spawn(worker(tx2, 32));
    let a = match rx.recv() {
      Some(v) => v,
      None => 0
    };
    let b = match rx.recv() {
      Some(v) => v,
      None => 0
    };
    rx.close();
    a + b
  });
  out
}
"#;
    expect_run_ok("nurs-auto-join", src, "42");
}

#[test]
fn a_sleeping_worker_holds_the_virtual_clock() {
    // The worker sleeps on the virtual clock, then sends; the body is
    // parked on the join and the scheduler advances time to the
    // worker's wake. 41 + 1 = 42, instantly (no real sleeping).
    let src = r#"fn worker(tx: own Sender[u64]) -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  task::sleep(5000000);
  let r = match tx.send(41) {
    Ok(()) => 1,
    Err((w, ChanErr::Closed)) => w,
    Err((w, ChanErr::Full)) => w
  };
  tx.release();
  r
}

pub fn main() -> u64
  eff() cost(time <= 256, work <= 256, mem = 0)
{
  let (tx, rx) = chan::bounded[u64, 4]();
  let out = task::scope(|scope, held| {
    let h = scope.spawn(worker(tx));
    let jr = scope.join(h);
    let got = match rx.recv() {
      Some(v) => v,
      None => 0
    };
    rx.close();
    got + jr
  });
  out
}
"#;
    expect_run_ok("nurs-sleep-worker", src, "42");
}

#[test]
fn a_fully_blocked_nursery_is_a_deterministic_deadlock() {
    // The worker waits on a channel nobody sends to (the body holds
    // the sender and joins first): every strand is blocked, and the
    // scheduler traps instead of hanging.
    let src = r#"fn worker(rx: own Receiver[u64]) -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  let got = match rx.recv() {
    Some(v) => v,
    None => 0
  };
  rx.close();
  got
}

pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let (tx, rx) = chan::bounded[u64, 4]();
  let out = task::scope(|scope, held| {
    let h = scope.spawn(worker(rx));
    let jr = scope.join(h);
    tx.release();
    jr
  });
  out
}
"#;
    let out = run(&["run"], "nurs-deadlock", src);
    let t = text(&out);
    assert!(!out.status.success(), "deadlock run succeeded: {t}");
    assert!(t.contains("deadlock"), "expected a deadlock trap: {t}");
    assert!(
        t.contains("blocked on channel 0"),
        "expected the blocked reason: {t}"
    );
    assert!(t.contains("blocked joining task 0"), "got: {t}");
}

#[test]
fn nested_scope_is_refused() {
    let src = r#"pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let out = task::scope(|scope, held| {
    let inner = task::scope(|scope2, held2| {
      40
    });
    inner + 2
  });
  out
}
"#;
    expect_refused("nurs-nested", src, "E3007/SCOPE_NESTED");
}

#[test]
fn scope_in_a_sync_helper_is_refused() {
    // A plain helper is not a segmented entry: the nursery (like
    // `send`/`recv`) is refused outside one.
    let src = r#"fn helper() -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  task::scope(|scope, held| {
    42
  })
}

pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  helper() + 1
}
"#;
    expect_refused("nurs-helper", src, "E3007/SUSPEND_CONTEXT");
}

#[test]
fn scope_inside_a_spawned_task_is_refused() {
    let src = r#"fn worker() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  task::scope(|scope, held| {
    40
  })
}

pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let out = task::scope(|scope, held| {
    let h = scope.spawn(worker());
    scope.join(h)
  });
  out + 2
}
"#;
    expect_refused("nurs-in-task", src, "E3007/SCOPE_IN_TASK");
}

#[test]
fn spawn_takes_a_call_not_a_value() {
    let src = r#"fn seven() -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  7
}

pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let out = task::scope(|scope, held| {
    scope.spawn(seven)
  });
  match out {
    0 => 42,
    _ => 0
  }
}
"#;
    expect_refused("nurs-spawn-value", src, "E2001/SCOPE_FORM");
}

#[test]
fn spawn_of_an_unknown_function_is_refused() {
    let src = r#"pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let out = task::scope(|scope, held| {
    let h = scope.spawn(ghost(41));
    scope.join(h)
  });
  out
}
"#;
    expect_refused("nurs-spawn-unknown", src, "UNKNOWN_NAME");
}

#[test]
fn join_of_a_foreign_handle_is_refused() {
    let src = r#"pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let out = task::scope(|scope, held| {
    scope.join(0u64)
  });
  out
}
"#;
    expect_refused("nurs-join-foreign", src, "E2001/JOIN_HANDLE");
}

#[test]
fn slicing_inside_a_worker_is_invisible_and_counted() {
    // The certified-slicing budget (phase 2) applies inside spawned
    // tasks too: the answer is unchanged, the stats prove the cuts.
    let src = r#"fn worker() -> u64
  eff() cost(time <= 100000, work <= 100000, mem = 64)
{
  let mut acc = 0u64;
  for i in 0u64..2000u64 {
    acc = acc + i;
  }
  acc
}

pub fn main() -> u64
  eff() cost(time <= 200000, work <= 200000, mem = 64)
{
  let out = task::scope(|scope, held| {
    let h = scope.spawn(worker());
    scope.join(h)
  });
  out
}
"#;
    let out = run_env(
        &["run"],
        "nurs-sliced-worker",
        src,
        &[("LAT_SLICE", "10"), ("LAT_STATS", "1")],
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "sliced run failed: {stdout}{stderr}");
    assert_eq!(stdout.trim(), "1999000");
    assert!(stderr.contains("500 slices"), "got: {stderr}");
}

#[test]
fn the_native_leg_runs_the_nursery() {
    // The native poll protocol (D-104): ticks + the C nursery scheduler
    // run the same strands the VM runs — spawn, join, recv, close. The
    // roundtrip answers 82 (42 sent + 40 joined) on every leg.
    let src = format!(
        "{WORKER_SEND}\npub fn main() -> u64\n  eff() cost(time <= 128, work <= 128, mem = 0)\n{{\n  let (tx, rx) = chan::bounded[u64, 4]();\n  let out = task::scope(|scope, held| {{\n    let h = scope.spawn(worker(tx, 41));\n    let jr = scope.join(h);\n    let got = match rx.recv() {{ Some(v) => v, None => 0 }};\n    rx.close();\n    got + jr\n  }});\n  out\n}}\n"
    );
    assert_eq!(native_exit("nurs-native", &src), 82);
}

#[test]
fn nursery_events_are_recorded_and_replay_identically() {
    // `--trace` writes the `.latr` events with global sequence numbers
    // (spawn = schedule, strand segments = resume, channel ops = chan),
    // and replaying the trace over the same program is identical.
    let src = format!(
        "{WORKER_SEND}\npub fn main() -> u64\n  eff() cost(time <= 128, work <= 128, mem = 0)\n{{\n  let (tx, rx) = chan::bounded[u64, 4]();\n  let out = task::scope(|scope, held| {{\n    let h = scope.spawn(worker(tx, 41));\n    let jr = scope.join(h);\n    let got = match rx.recv() {{ Some(v) => v, None => 0 }};\n    rx.close();\n    got + jr\n  }});\n  out\n}}\n"
    );
    let trace_path =
        lattice_tool::scratch::base().join(format!("lat-nurs-trace-{}.latr", std::process::id()));
    let out = run(
        &["run", "--trace", trace_path.to_str().unwrap()],
        "nurs-traced",
        &src,
    );
    let t = text(&out);
    assert!(out.status.success(), "traced run failed: {t}");
    let trace = std::fs::read_to_string(&trace_path).expect("trace file written");
    for kind in ["\tschedule\t", "\tresume\t", "\tchan\t"] {
        assert!(trace.contains(kind), "missing {kind:?} event in: {trace}");
    }
    // Sequence numbers are global and contiguous from 1.
    let seqs: Vec<u64> = trace
        .lines()
        .filter_map(|l| l.split('\t').next().and_then(|f| f.parse().ok()))
        .collect();
    assert!(!seqs.is_empty(), "empty trace");
    assert_eq!(seqs.first(), Some(&1));
    for w in seqs.windows(2) {
        assert_eq!(w[1], w[0] + 1, "non-contiguous sequence: {seqs:?}");
    }
    // Replay over the same program regenerates the identical trace.
    let lat = lattice_tool::scratch::base()
        .join(format!("lat-nurs-{}", std::process::id()))
        .join("nurs-traced.lat");
    let replay = Command::new(BIN)
        .args([
            "replay",
            lat.to_str().unwrap(),
            trace_path.to_str().unwrap(),
        ])
        .output()
        .expect("run replay");
    let rt = text(&replay);
    assert!(replay.status.success(), "replay failed: {rt}");
    assert!(rt.contains("replay identical"), "got: {rt}");
}

#[test]
fn pump_stream_sums_yields_and_returns_the_stop_value() {
    // The stream driver (D-104): the spawned strand *is* the stream
    // fn; each `yield` sends one value into the channel, `stop`
    // closes it and becomes the join result. 1 + 2 + 40 = 43.
    let src = r#"pub stream fn prices(seed: u64) -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  yield seed + 1;
  yield seed + 2;
  stop seed + 40;
}

pub fn main() -> u64
  eff() cost(time <= 256, work <= 256, mem = 0)
{
  let (tx, rx) = chan::bounded[u64, 4]();
  let out = task::scope(|scope, held| {
    let h = scope.spawn(pump_stream(tx, prices(0)));
    let mut sum = 0u64;
    let mut live = true;
    while live {
      match rx.recv() {
        Some(v) => {
          sum = sum + v;
        },
        None => {
          live = false;
        }
      }
    }
    rx.close();
    let stopped = scope.join(h);
    sum + stopped
  });
  out
}
"#;
    expect_run_ok("stream-basic", src, "43");
}

#[test]
fn pump_stream_respects_backpressure_and_yields_in_a_loop() {
    // Capacity 1: the pump parks on the full channel until the
    // consumer drains, including `yield` inside a loop body.
    // 0+1+2+3+4 + 99 = 109.
    let src = r#"pub stream fn ticks(seed: u64) -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  for i in 0u64..5u64 {
    yield seed + i;
  }
  stop 99;
}

pub fn main() -> u64
  eff() cost(time <= 256, work <= 256, mem = 0)
{
  let (tx, rx) = chan::bounded[u64, 1]();
  let out = task::scope(|scope, held| {
    let h = scope.spawn(pump_stream(tx, ticks(0)));
    let mut sum = 0u64;
    let mut live = true;
    while live {
      match rx.recv() {
        Some(v) => {
          sum = sum + v;
        },
        None => {
          live = false;
        }
      }
    }
    rx.close();
    let stopped = scope.join(h);
    sum + stopped
  });
  out
}
"#;
    expect_run_ok("stream-backpressure", src, "109");
}

#[test]
fn pump_stream_of_a_plain_fn_is_refused() {
    let src = r#"fn plain(v: u64) -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  v
}

pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let (tx, rx) = chan::bounded[u64, 4]();
  let out = task::scope(|scope, held| {
    let h = scope.spawn(pump_stream(tx, plain(41)));
    rx.close();
    scope.join(h)
  });
  out
}
"#;
    expect_refused("stream-plain", src, "E2001/STREAM_PUMP");
}

#[test]
fn two_pumps_share_one_channel_deterministically() {
    // (11 + 12) + (21 + 22) = 66 yielded; stop values 100 + 200.
    let src = r#"pub stream fn prices(seed: u64) -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  yield seed + 1;
  yield seed + 2;
  stop seed * 10;
}

pub fn main() -> u64
  eff() cost(time <= 512, work <= 512, mem = 0)
{
  let (tx, rx) = chan::bounded[u64, 8]();
  let tx2 = tx.clone();
  let out = task::scope(|scope, held| {
    let h1 = scope.spawn(pump_stream(tx, prices(10)));
    let h2 = scope.spawn(pump_stream(tx2, prices(20)));
    let mut sum = 0u64;
    let mut live = true;
    while live {
      match rx.recv() {
        Some(v) => {
          sum = sum + v;
        },
        None => {
          live = false;
        }
      }
    }
    rx.close();
    let s1 = scope.join(h1);
    let s2 = scope.join(h2);
    sum + s1 + s2
  });
  out
}
"#;
    expect_run_ok("stream-two-pumps", src, "366");
}

#[test]
fn a_pump_blocked_on_a_zero_capacity_channel_deadlocks() {
    // Joining the pump before draining, on a channel with no room:
    // every strand is blocked and the scheduler traps, naming both.
    let src = r#"pub stream fn ticks(seed: u64) -> u64
  eff() cost(time <= 64, work <= 64, mem = 0)
{
  yield seed + 1;
  stop 40;
}

pub fn main() -> u64
  eff() cost(time <= 128, work <= 128, mem = 0)
{
  let (tx, rx) = chan::bounded[u64, 0]();
  let out = task::scope(|scope, held| {
    let h = scope.spawn(pump_stream(tx, ticks(0)));
    let stopped = scope.join(h);
    rx.close();
    stopped
  });
  out
}
"#;
    let out = run(&["run"], "stream-deadlock", src);
    let t = text(&out);
    assert!(!out.status.success(), "deadlock run succeeded: {t}");
    assert!(t.contains("deadlock"), "expected a deadlock trap: {t}");
    assert!(
        t.contains("blocked on channel 0 (send)"),
        "expected the pump's blocker: {t}"
    );
}

#[test]
fn a_nursery_test_passes_vm_jit_and_native() {
    let src = format!(
        "{WORKER_SEND}\n#[test]\npub fn nursery_roundtrip() -> bool\n  eff() cost(time <= 128, work <= 128, mem = 0)\n{{\n  let (tx, rx) = chan::bounded[u64, 4]();\n  let out = task::scope(|scope, held| {{\n    let h = scope.spawn(worker(tx, 41));\n    let jr = scope.join(h);\n    let got = match rx.recv() {{ Some(v) => v, None => 0 }};\n    rx.close();\n    got + jr\n  }});\n  out == 82\n}}\n"
    );
    let out = run(&["test", "--backend", "all"], "nurs-test", &src);
    let t = text(&out);
    assert!(out.status.success(), "test run failed: {t}");
    assert!(t.contains("1 passed"), "got: {t}");
    assert!(
        t.contains("(vm+jit+native"),
        "native leg must run, got: {t}"
    );
}

/// `send` blocks on a full queue (backpressure, ASYNC §5.1 example 3), so
/// at capacity 1 with two workers the body must drain the channel before
/// joining: joining first parks the body on the second worker while that
/// worker parks in `send` — a deterministic deadlock trap, not a hang.
#[test]
fn recv_before_join_never_deadlocks_on_a_full_channel() {
    let src = format!(
        "{WORKER_SEND}\npub fn main() -> u64\n  eff() cost(time <= 256, work <= 256, mem = 0)\n{{\n  let (tx, rx) = chan::bounded[u64, 1]();\n  let tx2 = tx.clone();\n  let out = task::scope(|scope, held| {{\n    let h1 = scope.spawn(worker(tx, 10));\n    let h2 = scope.spawn(worker(tx2, 32));\n    let a = match rx.recv() {{ Some(v) => v, None => 0 }};\n    let b = match rx.recv() {{ Some(v) => v, None => 0 }};\n    let _j1 = scope.join(h1);\n    let _j2 = scope.join(h2);\n    rx.close();\n    a + b\n  }});\n  out\n}}\n"
    );
    expect_run_ok("nurs-recv-first", &src, "44");
    assert_eq!(native_exit("nurs-recv-first-native", &src), 44);
}

#[test]
fn join_before_recv_on_a_full_channel_deadlocks() {
    let src = format!(
        "{WORKER_SEND}\npub fn main() -> u64\n  eff() cost(time <= 256, work <= 256, mem = 0)\n{{\n  let (tx, rx) = chan::bounded[u64, 1]();\n  let tx2 = tx.clone();\n  let out = task::scope(|scope, held| {{\n    let h1 = scope.spawn(worker(tx, 10));\n    let h2 = scope.spawn(worker(tx2, 32));\n    let _j1 = scope.join(h1);\n    let _j2 = scope.join(h2);\n    let a = match rx.recv() {{ Some(v) => v, None => 0 }};\n    let b = match rx.recv() {{ Some(v) => v, None => 0 }};\n    rx.close();\n    a + b\n  }});\n  out\n}}\n"
    );
    let out = run(&["run"], "nurs-join-first", &src);
    let t = text(&out);
    assert!(!out.status.success(), "deadlock run succeeded: {t}");
    assert!(t.contains("deadlock"), "expected a deadlock trap: {t}");
}
