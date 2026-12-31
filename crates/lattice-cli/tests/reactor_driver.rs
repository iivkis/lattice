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
//!
//! R3 native leg: the io_uring backend (provided-buffer ring,
//! single-shot recv re-arm — see the kernel 6.1 multishot hazard
//! note in the runtime) behind the same ABI, selected by
//! `LAT_NET_BACKEND`. Every native test below runs under the
//! default (uring-first where the kernel has it), `epoll`, and
//! forced `uring` where usable. The pipelining test keeps client
//! bytes queued across re-arms; the Slowloris test holds 10k
//! partial-header connections against a small pool.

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

/// Wait until `port` can be bound on loopback. A just-reaped server's
/// listening socket can linger briefly; a client that connects to the stale
/// listener before the new server binds gets `ConnectionReset` instead of a
/// clear `bind failed` from the new process.
fn wait_port_free(port: u16) {
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
    loop {
        if std::net::TcpListener::bind(("127.0.0.1", port)).is_ok() {
            return;
        }
        assert!(
            std::time::Instant::now() < deadline,
            "port {port} is still unbindable 5 s after the previous server exited"
        );
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

fn spawn_server_backend(exe: &PathBuf, backend: Option<&str>, port: u16) -> std::process::Child {
    wait_port_free(port);
    let mut cmd = std::process::Command::new(exe);
    cmd.stderr(std::process::Stdio::piped());
    if let Some(b) = backend {
        cmd.env("LAT_NET_BACKEND", b);
    }
    cmd.spawn().expect("spawn server")
}

/// Whether this kernel lets the runtime create an io_uring ring:
/// forced-uring setup aborts when it cannot, so a probe server
/// still parked in accept after a beat proves the backend usable.
fn uring_usable(exe: &PathBuf, port: u16) -> bool {
    let mut child = spawn_server_backend(exe, Some("uring"), port);
    std::thread::sleep(std::time::Duration::from_millis(250));
    let alive = child.try_wait().ok().flatten().is_none();
    let _ = child.kill();
    let _ = child.wait();
    wait_port_free(port);
    alive
}

/// Backends every native loopback test runs under: the default
/// (uring-first where the kernel has it), epoll, and forced uring
/// when the kernel provides it.
///
/// The io_uring probe costs a spawn and a 250 ms beat, and it asks the *kernel*
/// a question — the binary is only the vehicle that asks it. Probing once per
/// process (rather than once per test, nine times) is worth the small loss of
/// precision: a binary that could not open a ring while another could would then
/// run the forced-`uring` leg and fail there, loudly, where the probe used to say
/// `no` quietly.
fn uring_supported(exe: &PathBuf, port: u16) -> bool {
    static PROBED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *PROBED.get_or_init(|| uring_usable(exe, port))
}

fn backends(exe: &PathBuf, port: u16) -> Vec<Option<&'static str>> {
    let mut v = vec![None, Some("epoll")];
    if uring_supported(exe, port) {
        v.push(Some("uring"));
    }
    v
}

/// Raise this process's soft RLIMIT_NOFILE to its hard limit (the
/// slowloris client lives in the test process). Raw `prlimit64`
/// (syscall 302 on x86_64 and aarch64); returns the new soft limit,
/// or 0 where unsupported/failed — callers fall back to a count
/// that fits the inherited limit.
#[cfg(all(unix, target_arch = "x86_64"))]
fn raise_nofile() -> u64 {
    #[repr(C)]
    struct Rlimit {
        cur: u64,
        max: u64,
    }
    let mut old = Rlimit { cur: 0, max: 0 };
    let mut rc: i64;
    unsafe {
        core::arch::asm!(
            "syscall",
            inlateout("rax") 302i64 => rc,
            in("rdi") 0i64,
            in("rsi") 7i64,
            in("rdx") core::ptr::null::<Rlimit>(),
            in("r10") &mut old as *mut Rlimit,
            out("rcx") _,
            out("r11") _,
            options(nostack),
        );
        if rc != 0 {
            return 0;
        }
        if old.cur >= old.max {
            return old.cur;
        }
        let new = Rlimit {
            cur: old.max,
            max: old.max,
        };
        core::arch::asm!(
            "syscall",
            inlateout("rax") 302i64 => rc,
            in("rdi") 0i64,
            in("rsi") 7i64,
            in("rdx") &new as *const Rlimit,
            in("r10") core::ptr::null_mut::<Rlimit>(),
            out("rcx") _,
            out("r11") _,
            options(nostack),
        );
    }
    if rc == 0 {
        old.max
    } else {
        old.cur
    }
}

#[cfg(all(unix, target_arch = "aarch64"))]
fn raise_nofile() -> u64 {
    #[repr(C)]
    struct Rlimit {
        cur: u64,
        max: u64,
    }
    let mut old = Rlimit { cur: 0, max: 0 };
    let mut rc: i64;
    unsafe {
        core::arch::asm!(
            "syscall",
            inlateout("x8") 302i64 => _,
            inlateout("x0") 0i64 => rc,
            in("x1") 7i64,
            in("x2") core::ptr::null::<Rlimit>(),
            in("x3") &mut old as *mut Rlimit,
            options(nostack),
        );
        if rc != 0 {
            return 0;
        }
        if old.cur >= old.max {
            return old.cur;
        }
        let new = Rlimit {
            cur: old.max,
            max: old.max,
        };
        core::arch::asm!(
            "syscall",
            inlateout("x8") 302i64 => _,
            inlateout("x0") 0i64 => rc,
            in("x1") 7i64,
            in("x2") &new as *const Rlimit,
            in("x3") core::ptr::null::<Rlimit>(),
            options(nostack),
        );
    }
    if rc == 0 {
        old.max
    } else {
        old.cur
    }
}

#[cfg(not(all(unix, any(target_arch = "x86_64", target_arch = "aarch64"))))]
fn raise_nofile() -> u64 {
    0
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

/// Drain the server's stderr and exit status so a failed read names the
/// backend and the reason instead of only a line number. A bare
/// `unwrap()` on the client side cost a CI cycle twice: the annotation
/// said `read_to_end` returned `Err`, and not which backend, nor whether
/// the server exited 2 or was killed.
fn diag(child: &mut std::process::Child) -> String {
    let mut err = String::new();
    let exited = child.try_wait().ok().flatten();
    if let Some(pipe) = child.stderr.as_mut() {
        use std::io::Read;
        let _ = pipe.read_to_string(&mut err);
    }
    let status = exited.or_else(|| child.wait().ok());
    format!(
        "server {status:?}, stderr: {}",
        if err.trim().is_empty() {
            "<empty>".to_string()
        } else {
            err.trim().to_string()
        }
    )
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

/// `read_exact` with the server's stderr attached on failure: a bare
/// `ConnectionReset` does not say whether the server died on `bind` or dropped
/// the connection (the two CI failures this documents were diagnosed blind).
fn read_or_diag(
    client: &mut std::net::TcpStream,
    buf: &mut [u8],
    child: &mut std::process::Child,
    what: &str,
) {
    use std::io::Read;
    if let Err(e) = client.read_exact(buf) {
        panic!("{what}: {e}; {}", diag(child));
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
    // chunk fills it; the connection is disarmed while the second
    // chunk waits in the kernel buffer; evicting the first chunk
    // returns the slot and re-arms the connection — the second
    // chunk must arrive intact. Runs under every backend (R3).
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
    for backend in backends(&exe, port) {
        let mut child = spawn_server_backend(&exe, backend, port);
        let mut client = connect(port);
        use std::io::Write;
        client.write_all(b"A".repeat(12).as_slice()).unwrap();
        // Let the server read chunk one into its only slot and disarm.
        std::thread::sleep(std::time::Duration::from_millis(400));
        client.write_all(b"B".repeat(12).as_slice()).unwrap();
        assert_eq!(
            wait_code(&mut child, "rearm cycle"),
            7,
            "backend {backend:?}"
        );
    }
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
    for backend in backends(&exe, port) {
        let mut child = spawn_server_backend(&exe, backend, port);
        let mut client = connect(port);
        use std::io::{Read, Write};
        client.write_all(&vec![b'x'; 4096]).unwrap();
        let mut reply = [0u8; 5];
        if let Err(e) = client.read_exact(&mut reply) {
            panic!(
                "burst loopback reply: {e}; backend {backend:?}, {}",
                diag(&mut child)
            );
        }
        assert_eq!(&reply, b"done!", "backend {backend:?}");
        assert_eq!(
            wait_code(&mut child, "burst loopback"),
            7,
            "backend {backend:?}"
        );
    }
}

#[test]
fn native_loopback_copyout_flushes_on_epollout() {
    // §6 write side against a real slow reader: the client connects
    // and reads nothing for a second, so the server's kernel buffer
    // fills, sends copy out to the (bounded) send accumulator, and
    // further sends park until the backend drains the accumulator —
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
    for backend in backends(&exe, port) {
        let mut child = spawn_server_backend(&exe, backend, port);
        let mut client = connect(port);
        // The slow reader: let the server fill its buffers and park.
        std::thread::sleep(std::time::Duration::from_secs(1));
        use std::io::Read;
        let mut data = Vec::new();
        if let Err(e) = client.read_to_end(&mut data) {
            panic!(
                "copyout loopback read: {e} after {} bytes; backend {backend:?}, {}",
                data.len(),
                diag(&mut child)
            );
        }
        assert_eq!(data.len(), 250 * 8192 + 3, "backend {backend:?}");
        assert!(data[..250 * 8192].iter().all(|b| *b == b'x'));
        assert_eq!(&data[250 * 8192..], b"end");
        assert_eq!(
            wait_code(&mut child, "copyout loopback"),
            7,
            "backend {backend:?}"
        );
    }
}

#[test]
fn native_loopback_pipelined_requests_reply_in_order() {
    // §10 R3 pipelining: all nine client bytes are queued before the
    // server reads anything, and its 4-byte slots force three
    // recv/evict cycles with data already waiting at every re-arm
    // (the exact shape a multishot re-arm loses on kernel 6.1 —
    // see the runtime note). One reply per portion, then close,
    // which also posts the teardown cancel on the uring backend.
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 16384)
{
  net::setup(2u64, 4u64, 64u64, 64u64, 2u64);
  let listener = net::listen(__PORT__u16);
  match listener.accept() {
    Some(conn) => {
      let mut total = 0u64;
      let mut sent = 0u64;
      while total < 9u64 {
        match conn.recv() {
          Some(slot) => {
            let n = conn.slot_len(slot);
            conn.evict(slot, 0u64, n);
            total += n;
            match conn.send("R") {
              Some(m) => { if m == 1u64 { sent += 1u64; } }
              None => { sent = 999u64; }
            }
          }
          None => { total = 999u64; }
        }
      }
      conn.close();
      if total == 9u64 && sent == 3u64 { 7 } else { 1 }
    }
    None => 4,
  }
}
"#;
    let port = next_port();
    let exe = build_native("pipelined_loopback", src, port);
    for backend in backends(&exe, port) {
        let mut child = spawn_server_backend(&exe, backend, port);
        let mut client = connect(port);
        use std::io::{Read, Write};
        client.write_all(b"abcdefghi").unwrap();
        let mut replies = [0u8; 3];
        client.read_exact(&mut replies).unwrap();
        assert_eq!(&replies, b"RRR", "backend {backend:?}");
        assert_eq!(
            wait_code(&mut child, "pipelined loopback"),
            7,
            "backend {backend:?}"
        );
    }
}

#[test]
fn native_loopback_slowloris_partial_headers() {
    // §10 R3 Slowloris shape: many connections each holding a partial
    // header (no terminating blank line) against a small pool. Every
    // connection must be accepted and its bytes evicted into its own
    // accumulator, slots returning to the pool each time — the count
    // the server exits 7 on is the full 2k when the fd limit allows
    // (raised here; the server binary raises its own in setup).
    // The count is the point — 2 000 connections against a pool of 64 must all
    // be accepted and evicted — but it is paid **once**, on the first backend.
    // The remaining backends run the same shape at 900, because what a backend
    // can get wrong here (slot accounting, eviction, the accept queue) does not
    // need two thousand connections to show, and the three legs together used to
    // cost 18 s of the 27 s this file spends (measured 2026-12-31).
    // 2k rather than the 10k REACTOR.md names (D-138 item 1): the property is
    // accept/evict accounting under oversubscription, and 2 000 still
    // oversubscribes the 64-slot pool 31× — the same paths at a third of the
    // wall time.
    let soft = raise_nofile();
    let full: u64 = if soft >= 4096 { 2000 } else { 900 };
    let rest: u64 = 900.min(full);
    let src = r#"pub fn main() -> i64
  eff() cost(time <= 100000000, work <= 100000000, mem <= 16777216)
{
  net::setup(64u64, 64u64, 256u64, 256u64, 8u64);
  let listener = net::listen(__PORT__u16);
  let mut accepted = 0u64;
  let mut i = 0u64;
  while i < __N__u64 {
    match listener.accept() {
      Some(conn) => {
        accepted += 1u64;
        match conn.recv() {
          Some(slot) => {
            let n = conn.slot_len(slot);
            conn.evict(slot, 0u64, n);
          }
          None => { }
        }
        i += 1u64;
      }
      None => { i = 99999u64; }
    }
  }
  if accepted == __N__u64 { 7 } else { 3 }
}
"#;
    let port = next_port();
    let exe_full = build_native(
        "slowloris_loopback",
        &src.replace("__N__", &full.to_string()),
        port,
    );
    let exe_rest = if rest != full {
        Some(build_native(
            "slowloris_loopback_rest",
            &src.replace("__N__", &rest.to_string()),
            port,
        ))
    } else {
        None
    };
    for (leg, backend) in backends(&exe_full, port).into_iter().enumerate() {
        let (exe, n) = match (leg, &exe_rest) {
            (0, _) | (_, None) => (&exe_full, full),
            (_, Some(rest_exe)) => (rest_exe, rest),
        };
        let mut child = spawn_server_backend(exe, backend, port);
        use std::io::Write;
        // The connections are opened by one thread: `connect` + write is a round
        // trip to the server's accept loop, and a parallel client made it worse,
        // not better — the listen backlog stays full when eight connectors race a
        // serial accept loop, so every retry was refused and the test failed after
        // its 20 s deadline (measured 2026-12-31). The cost that was worth cutting
        // is the number of *backends* that pay it, above.
        let mut clients = Vec::with_capacity(n as usize);
        for _ in 0..n {
            // The listen backlog is small; a racing connect can be
            // refused while the server drains its accept queue.
            let deadline = std::time::Instant::now() + std::time::Duration::from_secs(20);
            let mut c = loop {
                match std::net::TcpStream::connect(("127.0.0.1", port)) {
                    Ok(c) => break c,
                    Err(e) => {
                        assert!(
                            std::time::Instant::now() < deadline,
                            "slowloris connect never succeeded: {e}"
                        );
                        std::thread::sleep(std::time::Duration::from_millis(2));
                    }
                }
            };
            // Partial header, never terminated: this connection must
            // sit in the server's table holding just these bytes.
            c.write_all(b"GET / HTTP/1.1\r\nHost: x").unwrap();
            clients.push(c);
        }
        assert_eq!(
            wait_code(&mut child, "slowloris loopback"),
            7,
            "backend {backend:?} after {n} partial-header connections"
        );
        drop(clients);
    }
}

// --- R4: `std::net` / `std::http` over reactor slots -------------------
// The reference workers live in the standard library (`stdlib/std/
// net.lat`); these tests drive them end to end: the VM fake (400/431
// policy answers counted in-program), the §5 slice fairness bound
// (P13: a certified slice cut must offer the turn), and real loopback
// keep-alive on both native backends.

fn run_env(args: &[&str], name: &str, src: &str, env: &[(&str, &str)]) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-reactor-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let mut argv: Vec<String> = args.iter().map(|a| a.to_string()).collect();
    argv.push(p.to_str().unwrap().to_string());
    let argv: Vec<&str> = argv.iter().map(|a| a.as_str()).collect();
    let mut cmd = Command::new(BIN);
    cmd.args(&argv);
    for (k, v) in env {
        cmd.env(k, v);
    }
    cmd.output().expect("run lat")
}

#[test]
fn vm_fake_stdlib_serve_http_answers_400() {
    // Malformed request line (no spaces, terminator present) → the
    // worker answers the canned 400 head (47 bytes) and closes.
    // (The two-connection variants are
    // `vm_fake_stdlib_serve_http_two_conns_in_sequence` — 400 then 200
    // on a reused slot, DEVIATIONS D-122 — and
    // `vm_fake_stdlib_serve_http_two_conns_keep_alive`; the native leg
    // runs both connections in parallel, see
    // `native_stdlib_serve_http_two_conns_in_parallel`.)
    let src = r#"use std::net::serve_http;

pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 16384)
{
  net::setup(4u64, 64u64, 4096u64, 4096u64, 4u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  net::script_arrive(0u64, 1u64, "GARBAGE\r\n\r\n");
  let out = task::scope(|scope, held| {
    match listener.accept() {
      Some(conn) => {
        let h = scope.spawn(serve_http(conn, 4u64));
        scope.join(h)
      }
      None => 0u64,
    }
  });
  if out == 47u64 { 7 } else { 1 }
}
"#;
    expect_run_ok("stdlib-http-400", src, "7");
}

#[test]
fn vm_fake_stdlib_serve_http_answers_431_when_acc_too_small() {
    // §3 overflow policy: the accumulator holds 32 bytes, the first
    // arrival is 38 → the worker answers 431 (67 bytes) instead of
    // evicting past capacity, and closes.
    let src = r#"use std::net::serve_http;

pub fn main() -> i64
  eff() cost(time <= 1000000, work <= 1000000, mem <= 16384)
{
  net::setup(4u64, 64u64, 32u64, 4096u64, 4u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  net::script_arrive(0u64, 1u64, "GET / HTTP/1.1\r\nHost: example.test\r\n\r\n");
  let out = task::scope(|scope, held| {
    match listener.accept() {
      Some(conn) => {
        let h = scope.spawn(serve_http(conn, 4u64));
        scope.join(h)
      }
      None => 0u64,
    }
  });
  if out == 67u64 { 7 } else { 1 }
}
"#;
    expect_run_ok("stdlib-http-431", src, "7");
}

#[test]
fn vm_fake_stdlib_serve_http_two_conns_in_sequence() {
    // DEVIATIONS D-122 closure: two sequential connections through the
    // same `std::net::serve_http` worker — a malformed first request
    // (canned 400, 47 bytes) and a well-formed second one (200, 38
    // bytes) — on one VM fake reactor. The second connection reuses the
    // slot the worker closed, so its arrival carries generation 2: the
    // `(0,2)` side of the criterion. `net::script_close` is the peer's
    // half-close; without it a worker parked on `recv` has nothing that
    // could wake it, which is what used to turn the second connection
    // into `deadlock … task 1 blocked on net recv conn 1`.
    let src = r#"use std::net::serve_http;

pub fn main() -> i64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 16384)
{
  net::setup(4u64, 64u64, 4096u64, 4096u64, 4u64);
  let listener = net::listen(8080u16);
  let mut total = 0u64;
  net::script_accept();
  net::script_arrive(0u64, 1u64, "GARBAGE\r\n\r\n");
  net::script_close(0u64, 1u64);
  let first = task::scope(|scope, held| {
    match listener.accept() {
      Some(c1) => {
        let h1 = scope.spawn(serve_http(c1, 4u64));
        scope.join(h1)
      }
      None => 0u64,
    }
  });
  total += first;
  net::script_accept();
  net::script_arrive(0u64, 2u64, "GET /b HTTP/1.1\r\nHost: x\r\n\r\n");
  net::script_close(0u64, 2u64);
  let second = task::scope(|scope, held| {
    match listener.accept() {
      Some(c2) => {
        let h2 = scope.spawn(serve_http(c2, 4u64));
        scope.join(h2)
      }
      None => 0u64,
    }
  });
  total += second;
  if total == 85u64 { 7 } else { 1 }
}
"#;
    expect_run_ok("stdlib-http-two-sequential", src, "7");
}

#[test]
fn vm_fake_stdlib_serve_http_two_conns_keep_alive() {
    // The other half of the D-122 criterion: two connections live at the
    // same time, so the second arrival lands on a *fresh* slot and keeps
    // generation 1 — `(0,1)` and `(1,1)`. Both workers run keep-alive
    // (`max_requests = 4`), each is asked for one request and then told
    // the peer went away; 47 + 38 = 85 bytes. A worker that never woke
    // on a half-close parked forever, and the second `serve_http` was
    // dead even as the only task.
    let src = r#"use std::net::serve_http;

pub fn main() -> i64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 16384)
{
  net::setup(4u64, 64u64, 4096u64, 4096u64, 4u64);
  let listener = net::listen(8080u16);
  net::script_accept();
  net::script_arrive(0u64, 1u64, "GARBAGE\r\n\r\n");
  net::script_close(0u64, 1u64);
  net::script_accept();
  net::script_arrive(1u64, 1u64, "GET /b HTTP/1.1\r\nHost: x\r\n\r\n");
  net::script_close(1u64, 1u64);
  let out = task::scope(|scope, held| {
    let mut total = 0u64;
    match listener.accept() {
      Some(c1) => {
        let h1 = scope.spawn(serve_http(c1, 4u64));
        match listener.accept() {
          Some(c2) => {
            let h2 = scope.spawn(serve_http(c2, 4u64));
            total += scope.join(h1);
            total += scope.join(h2);
          }
          None => { total = 999u64; }
        }
      }
      None => { total = 998u64; }
    }
    total
  });
  if out == 85u64 { 7 } else { 1 }
}
"#;
    expect_run_ok("stdlib-http-two-parallel", src, "7");
}

#[test]
fn vm_fake_slice_cut_offers_the_turn() {
    // REACTOR.md §5 fairness, the P13 discriminator: a compute-heavy
    // handler burns 200k iterations in one segment while a light
    // handler on another connection could answer at once. With
    // `LAT_SLICE` the heavy strand's cuts offer the turn, so the
    // light handler finishes while heavy has burned only a few
    // hundred steps (it reports progress on a channel every 500).
    // Without the slice-aware turn offer this verdict is 100+ticks
    // (the heavy handler monopolises the scheduler), which is how the
    // bug was found.
    let src = include_str!("p13_fixture.lat");
    let out = run_env(&["run"], "slice-fairness", src, &[("LAT_SLICE", "200")]);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert_eq!(t.trim(), "7", "slice fairness verdict: {t}");
}

#[test]
fn native_slice_cut_offers_the_turn() {
    // The native leg of REACTOR.md §5: with LAT_SLICE set, a heavy
    // connection loop is cut at back-edges and the light connection
    // finishes after only a few of the heavy worker's channel ticks
    // (verdict 7), as on the VM fake — the bound is loose (32 of 400
    // ticks) because loopback wakeup timing is not deterministic the
    // way the fake reactor is. Without the budget the heavy worker
    // runs its whole loop first (400 ticks, verdict 8).
    // The fixture is the loopback twin of `p13_fixture.lat`.
    let src = r#"fn heavy(conn: Conn, tx: own Sender[u64]) -> u64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 8192)
{
  match conn.recv() {
    Some(slot) => {
      let n = conn.slot_len(slot);
      conn.evict(slot, 0u64, n);
    }
    None => { }
  }
  let mut acc = 0u64;
  let mut i = 0u64;
  while i < 200000u64 {
    if i % 500u64 == 0u64 {
      let _r = tx.try_send(i);
    }
    acc += i % 7u64;
    i += 1u64;
  }
  let sent = match conn.send("H") { Some(m) => m, None => 0u64 };
  tx.release();
  sent + acc % 2u64
}

fn light(conn: Conn) -> u64
  eff() cost(time <= 100000, work <= 100000, mem <= 8192)
{
  match conn.recv() {
    Some(slot) => {
      let n = conn.slot_len(slot);
      conn.evict(slot, 0u64, n);
    }
    None => { }
  }
  match conn.send("L") { Some(m) => m, None => 0u64 }
}

pub fn main() -> i64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 16384)
{
  net::setup(4u64, 64u64, 4096u64, 4096u64, 4u64);
  let listener = net::listen(__PORT__u16);
  let (tx, rx) = chan::bounded[u64, 4096]();
  let out = task::scope(|scope, held| {
    let mut verdict = 0u64;
    match listener.accept() {
      Some(c1) => {
        let hh = scope.spawn(heavy(c1, tx));
        match listener.accept() {
          Some(c2) => {
            let hl = scope.spawn(light(c2));
            let lr = scope.join(hl);
            let mut ticks = 0u64;
            let mut done = false;
            while !done {
              match rx.try_recv() {
                Some(_v) => { ticks += 1u64; }
                None => { done = true; }
              }
            }
            let hr = scope.join(hh);
            rx.close();
            if lr == 1u64 && hr >= 1u64 && ticks <= 32u64 { verdict = 7u64; } else { verdict = 8u64; }
          }
          None => { rx.close(); verdict = 900u64; }
        }
      }
      None => { tx.release(); rx.close(); verdict = 901u64; }
    }
    verdict
  });
  out as i64
}
"#;
    let port = next_port();
    let exe = build_native("slice-turn", src, port);
    use std::io::Write;
    for slice in [Some("50"), None] {
        let mut cmd = std::process::Command::new(&exe);
        cmd.stderr(std::process::Stdio::piped());
        if let Some(budget) = slice {
            cmd.env("LAT_SLICE", budget);
        }
        let mut child = cmd.spawn().expect("spawn server");
        let mut heavy_client = connect(port);
        heavy_client
            .write_all(b"GET /heavy HTTP/1.1\r\n\r\n")
            .unwrap();
        let mut light_client = connect(port);
        light_client.write_all(b"GET / HTTP/1.1\r\n\r\n").unwrap();
        let mut hb = [0u8; 1];
        read_or_diag(&mut heavy_client, &mut hb, &mut child, "slice heavy");
        assert_eq!(&hb, b"H", "LAT_SLICE={slice:?}");
        let mut lb = [0u8; 1];
        read_or_diag(&mut light_client, &mut lb, &mut child, "slice light");
        assert_eq!(&lb, b"L", "LAT_SLICE={slice:?}");
        let expected = if slice.is_some() { 7 } else { 8 };
        assert_eq!(
            wait_code(&mut child, "native slice cut"),
            expected,
            "LAT_SLICE={slice:?}"
        );
    }
}

#[test]
fn native_stdlib_serve_http_keepalive_both_backends() {
    // The reference worker over real sockets: three keep-alive GETs
    // (0-byte bodies → 38-byte 200 heads) and one POST whose 5-byte
    // body is echoed after a 38-byte head — 157 bytes total, every
    // reply byte-checked. Runs on every backend `backends()` offers.
    let src = r#"use std::net::serve_http;

pub fn main() -> i64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 16384)
{
  net::setup(4u64, 64u64, 4096u64, 4096u64, 4u64);
  let listener = net::listen(__PORT__u16);
  let out = task::scope(|scope, held| {
    match listener.accept() {
      Some(conn) => {
        let h = scope.spawn(serve_http(conn, 4u64));
        scope.join(h)
      }
      None => 0u64,
    }
  });
  if out == 157u64 { 7 } else { 1 }
}
"#;
    let port = next_port();
    let exe = build_native("stdlib-http-keepalive", src, port);
    for backend in backends(&exe, port) {
        let mut child = spawn_server_backend(&exe, backend, port);
        let mut client = connect(port);
        use std::io::Write;
        let head_ok = b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n";
        for _ in 0..3 {
            client
                .write_all(b"GET / HTTP/1.1\r\nHost: example.test\r\n\r\n")
                .unwrap();
            let mut buf = vec![0u8; 38];
            read_or_diag(&mut client, &mut buf, &mut child, "keep-alive GET");
            assert_eq!(&buf, head_ok, "backend {backend:?}");
        }
        client
            .write_all(
                b"POST /submit HTTP/1.1\r\nHost: example.test\r\nContent-Length: 5\r\n\r\nhello",
            )
            .unwrap();
        let mut head = vec![0u8; 38];
        read_or_diag(&mut client, &mut head, &mut child, "keep-alive POST head");
        assert_eq!(
            &head, b"HTTP/1.1 200 OK\r\ncontent-length: 5\r\n\r\n",
            "backend {backend:?}"
        );
        let mut body = vec![0u8; 5];
        read_or_diag(&mut client, &mut body, &mut child, "keep-alive POST body");
        assert_eq!(&body, b"hello", "backend {backend:?}");
        assert_eq!(
            wait_code(&mut child, "stdlib http keep-alive"),
            7,
            "backend {backend:?}"
        );
    }
}

#[test]
fn native_stdlib_serve_http_two_conns_in_parallel() {
    // Two connections accepted back to back, one worker strand each;
    // both requests are sent before either reply is read, so the
    // handlers genuinely overlap (the second accept must not wait
    // for the first handler to finish — §8 spawn-per-connection).
    let src = r#"use std::net::serve_http;

pub fn main() -> i64
  eff() cost(time <= 10000000, work <= 10000000, mem <= 16384)
{
  net::setup(4u64, 64u64, 4096u64, 4096u64, 4u64);
  let listener = net::listen(__PORT__u16);
  let out = task::scope(|scope, held| {
    let mut total = 0u64;
    match listener.accept() {
      Some(c1) => {
        let h1 = scope.spawn(serve_http(c1, 1u64));
        match listener.accept() {
          Some(c2) => {
            let h2 = scope.spawn(serve_http(c2, 1u64));
            total += scope.join(h1);
            total += scope.join(h2);
          }
          None => { total = 999u64; }
        }
      }
      None => { total = 998u64; }
    }
    total
  });
  if out == 76u64 { 7 } else { 1 }
}
"#;
    let port = next_port();
    let exe = build_native("stdlib-http-parallel", src, port);
    for backend in backends(&exe, port) {
        let mut child = spawn_server_backend(&exe, backend, port);
        use std::io::Write;
        let mut a = connect(port);
        let mut b = connect(port);
        a.write_all(b"GET /a HTTP/1.1\r\nHost: x\r\n\r\n").unwrap();
        b.write_all(b"GET /b HTTP/1.1\r\nHost: x\r\n\r\n").unwrap();
        let head_ok = b"HTTP/1.1 200 OK\r\ncontent-length: 0\r\n\r\n";
        let mut ra = vec![0u8; 38];
        let mut rb = vec![0u8; 38];
        read_or_diag(&mut a, &mut ra, &mut child, "parallel conn a");
        read_or_diag(&mut b, &mut rb, &mut child, "parallel conn b");
        assert_eq!(&ra, head_ok, "backend {backend:?} conn a");
        assert_eq!(&rb, head_ok, "backend {backend:?} conn b");
        assert_eq!(
            wait_code(&mut child, "stdlib http parallel"),
            7,
            "backend {backend:?}"
        );
    }
}
