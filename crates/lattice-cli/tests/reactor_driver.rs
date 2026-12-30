//! Phase R1 of the reactor contract (`docs/design/REACTOR.md` §7/§10):
//! the fake reactor lives in the VM. `accept`/`recv`/`send` are
//! suspending ops with the same poll cut as channels; inbound slots are
//! borrowed for at most one segment, then evicted into the connection's
//! own accumulator (§3); a kernel burst is budgeted so one connection
//! cannot drain the pool (Giong #322, §3); a slow reader gets copy-out
//! into the send accumulator while the direct slot is in flight.
//!
//! The fake is scripted from `net::script_*` calls and advances only at
//! scheduler-idle points — exactly when a parked strand needs it — over
//! a virtual clock. Events land in the `.latr` trace as
//! `net:accept/recv/evict/send-direct/send-copyout/...` records, so a
//! replay verifies the scenario reproduces byte-for-byte.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(args: &[&str], name: &str, src: &str) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-reactor-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let mut argv: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    argv.push(p.to_str().unwrap().to_string());
    let argv: Vec<&str> = argv.iter().map(|a| a.as_str()).collect();
    Command::new(BIN).args(&argv).output().expect("run lat")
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
    assert_eq!(
        t.trim(),
        want_tail.trim(),
        "expected output {want_tail:?}: {t}"
    );
}

#[test]
fn partial_header_evicts_to_acc_and_returns_slot() {
    // §3: only a partial header (15 of 16 slot bytes, no CRLF yet) is
    // in hand when the segment ends. The borrowed slot must be evicted
    // into `conn.acc` so the pool slot returns immediately, and the
    // parse continues from `acc` on the next segment.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  net::setup(4u64, 16u64, 64u64, 64u64, 2u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  net::script_arrive(0u64, 1u64, "GET / HTTP/1.1\r");
  match listener.accept() {
    Some(conn) => {
      match conn.recv() {
        Some(slot) => {
          let n = conn.slot_len(slot);
          let copied = conn.evict(slot, 0u64, n);
          let free = net::pool_free();
          let accn = conn.acc_len();
          conn.acc_drop(n);
          let acc0 = conn.acc_len();
          if n == 15u64 && copied == n && free == 4u64 && accn == n && acc0 == 0u64 { 7 } else { 1 }
        }
        None => 2,
      }
    }
    None => 3,
  }
}
"#;
    expect_run_ok("partial_header", src, "\n7");
}

#[test]
fn kernel_burst_is_budgeted_pool_not_drained() {
    // §3: the kernel pre-delivers up to K buffers in one invocation.
    // With K_BURST = 2 and four arrivals scripted, the reactor hands
    // the handler two slots, stops (pool still has free slots for
    // other connections), and only delivers more after the handler
    // evicts what it holds. `try_recv` observing `None` mid-burst is
    // the budget made visible.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  net::setup(4u64, 8u64, 256u64, 64u64, 2u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  net::script_arrive(0u64, 1u64, "aa");
  net::script_arrive(0u64, 1u64, "bb");
  net::script_arrive(0u64, 1u64, "cc");
  net::script_arrive(0u64, 1u64, "dd");
  match listener.accept() {
    Some(conn) => {
      match conn.recv() {
        Some(s0) => {
          let n0 = conn.slot_len(s0);
          conn.evict(s0, 0u64, n0);
          match conn.recv() {
            Some(s1) => {
              let n1 = conn.slot_len(s1);
              conn.evict(s1, 0u64, n1);
              match conn.try_recv() {
                Some(_) => 10,
                None => {
                  match conn.recv() {
                    Some(s2) => {
                      let n2 = conn.slot_len(s2);
                      conn.evict(s2, 0u64, n2);
                      match conn.recv() {
                        Some(s3) => {
                          let n3 = conn.slot_len(s3);
                          conn.evict(s3, 0u64, n3);
                          let free = net::pool_free();
                          if free == 4u64 && conn.acc_len() == 8u64 { 7 } else { 11 }
                        }
                        None => 12,
                      }
                    }
                    None => 13,
                  }
                }
              }
            }
            None => 14,
          }
        }
        None => 15,
      }
    }
    None => 16,
  }
}
"#;
    expect_run_ok("kernel_burst", src, "\n7");
}

#[test]
fn slow_reader_copies_out_and_send_done_returns_slot() {
    // §3: the direct send holds the connection's one in-flight slot.
    // While a slow reader keeps it busy, the next blocking send copies
    // out into the bounded send accumulator; a further send parks
    // until `SendDone` drains the accumulator and returns the slot,
    // after which sends go direct again.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  net::setup(2u64, 16u64, 64u64, 64u64, 2u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  match listener.accept() {
    Some(conn) => {
      net::script_send_done(0u64, 1u64, 11u64);
      match conn.send("hello") {
        Some(n0) => {
          match conn.send(" world") {
            Some(_) => {
              let held = conn.send_acc_len();
              match conn.send("!") {
                Some(n2) => {
                  let left = conn.send_acc_len();
                  if n0 == 5u64 && held == 6u64 && n2 == 1u64 && left == 0u64 { 7 } else { 1 }
                }
                None => 2,
              }
            }
            None => 3,
          }
        }
        None => 4,
      }
    }
    None => 5,
  }
}
"#;
    expect_run_ok("slow_reader", src, "\n7");
}

#[test]
fn stale_generation_arrival_is_dropped_slot_returned() {
    // §2/§9: a completion carrying a dead generation must still return
    // its buffer bid unconditionally — dropping the wakeup without
    // returning the slot is how pools drain. Connection 0 closes,
    // generation 2 reuses the index; the late gen-1 arrival is dropped
    // (`net:stale-drop`) and the gen-2 arrival proceeds normally.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  net::setup(2u64, 16u64, 64u64, 64u64, 4u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  match listener.accept() {
    Some(first) => {
      first.close();
      net::script_accept();
      net::script_arrive(0u64, 1u64, "stale!");
      net::script_arrive(0u64, 2u64, "fresh!");
      match listener.accept() {
        Some(conn) => {
          match conn.recv() {
            Some(slot) => {
              let n = conn.slot_len(slot);
              conn.evict(slot, 0u64, n);
              let free = net::pool_free();
              if n == 6u64 && conn.acc_len() == 6u64 && free == 2u64 { 7 } else { 1 }
            }
            None => 2,
          }
        }
        None => 3,
      }
    }
    None => 4,
  }
}
"#;
    expect_run_ok("stale_generation", src, "\n7");
}

#[test]
fn fake_scenario_reproduces_in_trace() {
    // §7 done-criterion: the fake scenarios reproduce in the `.latr`
    // trace. Record the partial-header run, then replay it: replay
    // re-executes and compares every recorded event hash, so the
    // `net:*` events (setup/accept/arrive/recv/evict) must regenerate
    // identically.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  net::setup(4u64, 16u64, 64u64, 64u64, 2u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  net::script_arrive(0u64, 1u64, "GET / HTTP/1.1\r");
  match listener.accept() {
    Some(conn) => {
      match conn.recv() {
        Some(slot) => {
          let n = conn.slot_len(slot);
          conn.evict(slot, 0u64, n);
          7
        }
        None => 2,
      }
    }
    None => 3,
  }
}
"#;
    let dir = lattice_tool::scratch::base().join(format!("lat-reactor-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let src_path = dir.join("trace_scenario.lat");
    let trace_path = dir.join("trace_scenario.latr");
    std::fs::write(&src_path, src).unwrap();
    let recorded = Command::new(BIN)
        .args([
            "run",
            "--trace",
            trace_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("record trace");
    let t = text(&recorded);
    assert!(recorded.status.success(), "record run failed: {t}");
    assert_eq!(t.trim(), "7", "expected 7: {t}");
    let replayed = Command::new(BIN)
        .args([
            "replay",
            src_path.to_str().unwrap(),
            trace_path.to_str().unwrap(),
        ])
        .output()
        .expect("replay trace");
    let t = text(&replayed);
    assert!(replayed.status.success(), "replay failed: {t}");
}

#[test]
fn suspending_op_outside_segment_is_refused() {
    // §8: methods do not segment in v1, so a suspending op inside a
    // method body is `E3007/SUSPEND_CONTEXT` even though the same call
    // is legal in `main`. `try_recv` remains available there.
    let src = r#"pub struct Srv { port: u64 }
impl Srv {
  fn handle(&self, conn: Conn) -> i64
    eff() cost(time <= 1000, work <= 1000, mem <= 8192)
  {
    match conn.recv() {
      Some(slot) => { conn.release(slot); 7 }
      None => 1,
    }
  }
}
pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  let srv = Srv { port: 8080u64 };
  0
}
"#;
    let out = run(&["run"], "suspend_in_method", src);
    let t = text(&out);
    assert!(
        !out.status.success(),
        "suspending op in a method must not run: {t}"
    );
    assert!(
        t.contains("E3007/SUSPEND_CONTEXT"),
        "expected the §8 refusal, got: {t}"
    );
}

#[test]
fn native_build_refuses_fake_reactor() {
    // R1 is VM-only (§7/§10): the LLVM leg must refuse `net.*` with the
    // segment-native diagnostic, never emit a call to a missing symbol.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  net::setup(4u64, 16u64, 64u64, 64u64, 2u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  match listener.accept() {
    Some(conn) => 7,
    None => 3,
  }
}
"#;
    let dir = lattice_tool::scratch::base().join(format!("lat-reactor-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join("net-native");
    let out = run(
        &["build", "--target", "llvm", "-o", exe.to_str().unwrap()],
        "net_native_refusal",
        src,
    );
    let t = text(&out);
    assert!(
        !out.status.success(),
        "native build of a fake-reactor program must refuse: {t}"
    );
    assert!(
        t.contains("SEGMENT_NATIVE") && t.contains("VM-only"),
        "expected the R1 VM-only refusal, got: {t}"
    );
}
