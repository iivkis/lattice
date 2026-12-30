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
//!
//! R2 native leg: the same surface over real loopback sockets — the
//! epoll reactor in the hosted runtime. The done-criterion cycle
//! (pool empty → disarmed → slot freed → re-arm) is exercised with a
//! one-slot pool; the delayed-reader test drives the copy-out +
//! EPOLLOUT path for real. `script_*` scripting is fake-only and the
//! native emitter refuses it.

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

static NEXT_PORT: std::sync::atomic::AtomicU16 = std::sync::atomic::AtomicU16::new(18500);

fn next_port() -> u16 {
    NEXT_PORT.fetch_add(1, std::sync::atomic::Ordering::SeqCst)
}

/// Build `src` (with `__PORT__` substituted) as a native binary.
fn build_native(name: &str, src: &str, port: u16) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-reactor-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let exe = dir.join(format!("{name}-native"));
    let out = run(
        &["build", "--target", "llvm", "-o", exe.to_str().unwrap()],
        name,
        &src.replace("__PORT__", &port.to_string()),
    );
    assert!(out.status.success(), "native build failed: {}", text(&out));
    exe
}

fn spawn_server(exe: &PathBuf) -> std::process::Child {
    std::process::Command::new(exe)
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("spawn server")
}

fn connect(port: u16) -> std::net::TcpStream {
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(10);
    loop {
        match std::net::TcpStream::connect(("127.0.0.1", port)) {
            Ok(c) => {
                c.set_read_timeout(Some(std::time::Duration::from_secs(20)))
                    .ok();
                return c;
            }
            Err(e) => {
                assert!(
                    std::time::Instant::now() < deadline,
                    "connect to {port} never succeeded: {e}"
                );
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
        }
    }
}

fn wait_code(child: &mut std::process::Child, what: &str) -> i32 {
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(30);
    loop {
        match child.try_wait().expect("wait server") {
            Some(status) => return status.code().unwrap_or(-1),
            None => {
                assert!(
                    std::time::Instant::now() < deadline,
                    "{what}: server never exited"
                );
                std::thread::sleep(std::time::Duration::from_millis(20));
            }
        }
    }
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
fn native_refuses_fake_scripting() {
    // `net::script_*`/`set_slow` script the R1 VM fake; the native leg
    // (R2) talks to real sockets and refuses them at emit time.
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
    let out = run(
        &["build", "--target", "llvm", "-o", "/nonexistent/reactor-x"],
        "net_script_refusal",
        src,
    );
    let t = text(&out);
    assert!(
        !out.status.success(),
        "native build with fake scripting must refuse: {t}"
    );
    assert!(
        t.contains("scripts the R1 VM fake"),
        "expected the scripting refusal, got: {t}"
    );
}

#[test]
fn native_loopback_rearm_cycle_no_byte_loss() {
    // §10 R2 done-criterion, literally: pool of ONE slot. The first
    // chunk fills it; the connection is disarmed in epoll while the
    // second chunk waits in the kernel buffer; evicting the first
    // chunk returns the slot and re-arms the connection — the second
    // chunk must arrive intact.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 8192)
{
  net::setup(1u64, 16u64, 64u64, 64u64, 4u64);
  let listener = net::listen(__PORT__u16);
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
              if n0 == 12u64 && n1 == 12u64 && conn.acc_len() == 24u64 { 7 } else { 1 }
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
    let port = next_port();
    let exe = build_native("rearm_cycle", src, port);
    let mut child = spawn_server(&exe);
    let mut client = connect(port);
    use std::io::Write;
    client.write_all(b"A".repeat(12).as_slice()).unwrap();
    // Let the server read chunk one into its only slot and disarm.
    std::thread::sleep(std::time::Duration::from_millis(400));
    client.write_all(b"B".repeat(12).as_slice()).unwrap();
    assert_eq!(wait_code(&mut child, "rearm cycle"), 7);
}

#[test]
fn native_loopback_burst_contents_and_reply() {
    // §3 burst discipline against a real socket: 4096 bytes land at
    // once, the pool holds four 32-byte slots, K_BURST=2 — the server
    // must cycle recv/evict/drop until every byte is accounted for
    // (content-checked through slot views, not just lengths), then
    // answer on the same connection.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 65536)
{
  net::setup(4u64, 32u64, 64u64, 64u64, 2u64);
  let listener = net::listen(__PORT__u16);
  match listener.accept() {
    Some(conn) => {
      let mut total = 0u64;
      let mut cnt = 0u64;
      while total < 4096u64 {
        match conn.recv() {
          Some(slot) => {
            let n = conn.slot_len(slot);
            let view = conn.slot_at(slot, 0u64, n);
            for b in view {
              if b == 120u8 { cnt += 1u64; }
            }
            conn.evict(slot, 0u64, n);
            let held = conn.acc_len();
            conn.acc_drop(held);
            total += n;
          }
          None => { total = 99999u64; }
        }
      }
      match conn.send("done!") {
        Some(m) => { if m == 5u64 && total == 4096u64 && cnt == 4096u64 { 7 } else { 1 } }
        None => 2,
      }
    }
    None => 3,
  }
}
"#;
    let port = next_port();
    let exe = build_native("burst_loopback", src, port);
    let mut child = spawn_server(&exe);
    let mut client = connect(port);
    use std::io::{Read, Write};
    client.write_all(&vec![b'x'; 4096]).unwrap();
    let mut reply = [0u8; 5];
    client.read_exact(&mut reply).unwrap();
    assert_eq!(&reply, b"done!");
    assert_eq!(wait_code(&mut child, "burst loopback"), 7);
}

#[test]
fn native_loopback_copyout_flushes_on_epollout() {
    // §6 write side against a real slow reader: the client connects
    // and reads nothing for a second, so the server's kernel buffer
    // fills, sends copy out to the (bounded) send accumulator, and
    // further sends park until EPOLLOUT drains the accumulator —
    // the native SendDone. All 250 chunks plus the tail must arrive.
    let chunk = "x".repeat(8192);
    let src = format!(
        r#"pub fn main() -> i64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 65536)
{{
  net::setup(2u64, 64u64, 64u64, 98304u64, 2u64);
  let listener = net::listen(__PORT__u16);
  match listener.accept() {{
    Some(conn) => {{
      let chunk = "{chunk}";
      let mut i = 0u64;
      let mut ok = true;
      while ok && i < 250u64 {{
        match conn.send(chunk) {{
          Some(m) => {{ if m == 8192u64 {{ i += 1u64; }} else {{ ok = false; }} }}
          None => {{ ok = false; }}
        }}
      }}
      match conn.send("end") {{
        Some(m) => {{ if ok && i == 250u64 && m == 3u64 {{ 7 }} else {{ 1 }} }}
        None => 2,
      }}
    }}
    None => 3,
  }}
}}
"#
    );
    let port = next_port();
    let exe = build_native("copyout_loopback", &src, port);
    let mut child = spawn_server(&exe);
    let mut client = connect(port);
    // The slow reader: let the server fill its buffers and park.
    std::thread::sleep(std::time::Duration::from_secs(1));
    use std::io::Read;
    let mut data = Vec::new();
    client.read_to_end(&mut data).unwrap();
    assert_eq!(data.len(), 250 * 8192 + 3);
    assert!(data[..250 * 8192].iter().all(|b| *b == b'x'));
    assert_eq!(&data[250 * 8192..], b"end");
    assert_eq!(wait_code(&mut child, "copyout loopback"), 7);
}
