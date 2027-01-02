//! D-105: a bind call must *execute* — in the VM through the dlopen host,
//! in the native artifact through a declared symbol and `-l<lib>` — and the
//! crossing must be visible in the `.latr` trace and repeatable by `replay`
//! from its recorded payload, with no host library involved.
//!
//! Both scenarios run only when this machine has a working C frontend (the
//! §7.2 header preflight needs one); without one they skip, the same way
//! `bind_preflight` does.

use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn frontend() -> Option<String> {
    static FOUND: OnceLock<Option<String>> = OnceLock::new();
    FOUND
        .get_or_init(|| {
            let dir = scratch("frontend-probe");
            let probe = dir.join("probe.c");
            std::fs::write(&probe, "int main(void) { return 0; }\n").unwrap();
            let mut found = None;
            for name in ["cc", "gcc", "clang"] {
                let works = Command::new(name)
                    .arg("-fsyntax-only")
                    .arg(&probe)
                    .output()
                    .map(|o| o.status.success())
                    .unwrap_or(false);
                if works {
                    found = Some(name.to_string());
                    break;
                }
            }
            let _ = std::fs::remove_dir_all(&dir);
            found
        })
        .clone()
}

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("lat-bindx-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    dir
}

fn package(dir: &Path, source: &str) {
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"sysffi\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n\n[arch]\nrole = \"driver\"\n",
    )
    .unwrap();
    std::fs::write(dir.join("src/main.lat"), source).unwrap();
}

struct Out {
    code: i32,
    stdout: String,
    stderr: String,
}

fn lat(_dir: &Path, args: &[&str], clang: &str) -> Out {
    let mut cmd = Command::new(BIN);
    for a in args {
        cmd.arg(a);
    }
    cmd.env("LAT_CLANG", clang);
    // A program under test may read its stdin (`std::io::Stdin`): null it
    // so the read answers EOF instead of inheriting the test runner's
    // terminal (or pipe) and blocking.
    cmd.stdin(Stdio::null());
    let out = cmd.output().expect("run lat");
    Out {
        code: out.status.code().unwrap_or(-1),
        stdout: String::from_utf8_lossy(&out.stdout).to_string(),
        stderr: String::from_utf8_lossy(&out.stderr).to_string(),
    }
}

const LABS: &str = "\
#[bind(lib = \"c\", header = \"stdlib.h\", cap = \"ffi\")]
extern \"C\" {
    fn labs(x: i64) -> i64;
}
pub fn main(cap: &Cap[ffi]) -> i64 eff(ffi) cost(time <= 32, work <= 32, mem = 0) {
    labs(-5i64) + 1i64
}
";

const CLOCK: &str = "\
#[repr(\"C\")]
pub struct Timespec { tv_sec: i64, tv_nsec: i64 }

#[bind(lib = \"c\", header = \"time.h\", cap = \"clock\")]
extern \"C\" {
    fn clock_gettime(clk: i32, tp: &mut Timespec) -> i32;
}

pub fn main(cap: &Cap[clock]) -> i64 eff(clock) cost(time <= 64, work <= 64, mem <= 64) {
    let mut ts = Timespec { tv_sec: 0i64, tv_nsec: 0i64 };
    let rc = clock_gettime(0i32, &mut ts);
    if rc == 0i32 && ts.tv_sec >= 0i64 && ts.tv_nsec >= 0i64 { 42i64 } else { -1i64 }
}
";

#[test]
fn labs_executes_in_the_vm_records_and_replays() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("labs");
    package(&dir, LABS);
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "6");

    // The crossing is in the trace, with its payload (D-105).
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert!(
        trace.contains("bind") && trace.contains("b1|labs|i-5|i5|"),
        "trace:\n{trace}"
    );

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(
        replay.stdout.contains("identical"),
        "replay stdout: {}",
        replay.stdout
    );

    // The native leg declares the symbol and links it.
    let exe = dir.join("labs_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(6), "native exit code");
}

#[test]
fn clock_gettime_writes_its_out_struct_and_replays() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("clock");
    package(&dir, CLOCK);
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("clock_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// Binds in submodules are called by qualified name and their `&mut` struct
/// arguments may arrive as by-value aggregates (through a wrapper): both
/// shapes must cross, record and replay (D-105 follow-up).
const SUBMODULES: &str = "\
#[repr(\"C\")]
pub struct Timespec { tv_sec: i64, tv_nsec: i64 }

pub mod ffi {
    #[bind(lib = \"c\", header = \"stdlib.h\", cap = \"ffi\")]
    extern \"C\" {
        fn labs(x: i64) -> i64;
    }
    pub fn abs(x: i64, cap: &Cap[ffi]) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
        labs(x)
    }
}

pub mod clock {
    use super::Timespec;
    #[bind(lib = \"c\", header = \"time.h\", cap = \"clock\")]
    extern \"C\" {
        fn clock_gettime(clk: i32, tp: &mut Timespec) -> i32;
    }
    pub fn now_sec(tp: &mut Timespec, cap: &Cap[clock]) -> i64 eff(clock) cost(time <= 16, work <= 16, mem <= 16) {
        let rc = clock_gettime(0i32, tp);
        if rc == 0i32 { tp.tv_sec } else { -1i64 }
    }
}

pub fn main(ffi_cap: &Cap[ffi], clock_cap: &Cap[clock]) -> i64
  eff(ffi, clock) cost(time <= 64, work <= 64, mem <= 64)
{
    let mut ts = Timespec { tv_sec: 0i64, tv_nsec: 0i64 };
    let sec = clock::now_sec(&mut ts, clock_cap);
    let a = ffi::abs(-5i64, ffi_cap);
    if sec >= 0i64 { a * 10i64 + 2i64 } else { -1i64 }
}
";

#[test]
fn submodule_binds_execute_record_and_replay() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("submods");
    package(&dir, SUBMODULES);
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run: {}{}", run.stdout, run.stderr);
    assert_eq!(run.stdout.trim(), "52");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay: {}{}", replay.stdout, replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);
}

#[test]
fn a_missing_bind_library_is_refused_before_the_run() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("nolib");
    package(
        &dir,
        "#[bind(lib = \"lat_no_such_library_xyz\", header = \"stdlib.h\", cap = \"ffi\")]\n\
         extern \"C\" {\n    fn labs(x: i64) -> i64;\n}\n\
         pub fn main(cap: &Cap[ffi]) -> i64 eff(ffi) cost(time <= 32, work <= 32, mem = 0) {\n    labs(-5i64) + 1i64\n}\n",
    );
    let run = lat(
        &dir,
        &["run", dir.join("lat.toml").to_str().unwrap()],
        &clang,
    );
    assert_ne!(run.code, 0, "run must refuse a missing library");
    let everything = format!("{}{}", run.stdout, run.stderr);
    assert!(
        everything.contains("cannot open library"),
        "diagnostic:\n{everything}"
    );
}

/// D-119 step 0 (second half): the sys side of a kind lives in `std::sys`,
/// and an ordinary app package reaches it through the stdlib link without
/// declaring a bind of its own — no driver role, no `extern` block. The
/// bodies the program names are spliced in, together with the anonymous
/// bind block they call into, and the crossing executes and records like
/// any user bind (D-105).
#[test]
fn sys_clock_executes_through_the_stdlib_link() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("sys-clock");
    // No [arch] role: this is an app, and an app may not declare binds —
    // it may call the sealed sys handler that does.
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"sysclock\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        "pub fn main(cap: &Cap[clock]) -> i64 eff(clock) cost(time <= 64, work <= 64, mem <= 64) {\n    \
         let ns = std::sys::clock::now_nanos(cap);\n    \
         let sec = std::sys::clock::now_sec(cap);\n    \
         if ns > 0u64 && sec >= 0i64 { 42i64 } else { -1i64 }\n}\n",
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    // Both facade calls crossed into the same `clock_gettime` bind, and the
    // block was linked once (two spliced bodies, one declaration).
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(
        trace.matches("b1|clock_gettime|").count(),
        2,
        "trace:\n{trace}"
    );

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("sysclock_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119 step 0 continued: the `std::time` facade over `std::sys::clock`
/// executes on both legs — `Duration` arithmetic (pure, but its
/// `Option[Duration]` returns cross function boundaries), `Instant` over
/// the monotonic bind, `SystemTime` over the wall-clock bind. The native
/// leg is the one that bit: an aggregate stored into an enum payload was
/// stack storage in the constructing frame and dangled after `ret`
/// (`-O2` folded the payload load to poison; see `escaping_values` in
/// `lattice-llvm`).
#[test]
fn time_facade_executes_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("time-facade");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"timefacade\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        "use std::time::{Duration, Instant, SystemTime};\n\n\
         pub fn main(cap: &Cap[clock]) -> i64 eff(clock) cost(time <= 512, work <= 512, mem <= 64) {\n    \
         let a = Duration::from_millis(1500u64);\n    \
         let b = Duration::from_secs_nanos(0u64, 500_000_000u32);\n    \
         let t0 = Instant::now(cap);\n    \
         let later = match t0.checked_add(Duration::from_secs(2u64)) {\n        \
         Some(t) => t,\n        \
         None => t0,\n    \
         };\n    \
         let s0 = SystemTime::now(cap);\n    \
         let e = t0.elapsed(cap);\n    \
         if e.as_secs() > 3600u64 { return -4i64; }\n    \
         match a.checked_sub(b) {\n        \
         Some(dd) => {\n            \
         if dd.as_millis() != 1000u64 { return -1i64; }\n            \
         if later.duration_since(t0).as_millis() != 2000u64 { return -3i64; }\n            \
         match s0.duration_since(s0) {\n                \
         Result::Ok(sp) => { if sp.is_zero() { 42i64 } else { -5i64 } }\n                \
         Result::Err(_) => -6i64,\n            \
         }\n        \
         }\n        \
         None => -2i64,\n    \
         }\n}\n",
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    // Three crossings: Instant::now, SystemTime::now, Instant::elapsed.
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(
        trace.matches("b1|clock_gettime|").count(),
        3,
        "trace:\n{trace}"
    );

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("timefacade_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119 step 2, kind `clock`: the same `std::time` facade over a root's
/// `provides(clock = std::sim::clock::Fixed)` — the trait call on the
/// elaborated `&Fixed` borrow resolves to the provider's impl, the sys
/// handler and its `clock_gettime` bind are not linked into this expansion
/// at all (zero `b1|` trace records), and the answers are the pinned
/// one's, identically on both legs and across runs. Before the handler
/// landed, this program was refused `E3005/CAP_MISSING` inside the sys
/// substrate the facade used to call directly.
#[test]
fn time_facade_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("time-facade-sim");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"timefacadesim\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::time::{Duration, Instant, SystemTime};
use std::sim::clock::fixed;

pub fn main() -> i64
  provides(clock = std::sim::clock::Fixed)
  eff(clock) cost(time <= 512, work <= 512, mem <= 64)
{
  let c = fixed(500u64);
  let a = Duration::from_millis(1500u64);
  let b = Duration::from_secs_nanos(0u64, 500_000_000u32);
  let t0 = Instant::now(&c);
  let later = match t0.checked_add(Duration::from_secs(2u64)) {
    Some(t) => t,
    None => t0,
  };
  let s0 = SystemTime::now(&c);
  let e = t0.elapsed(&c);
  if e.as_secs() > 3600u64 { return -4i64; }
  match a.checked_sub(b) {
    Some(dd) => {
      if dd.as_millis() != 1000u64 { return -1i64; }
      if later.duration_since(t0).as_millis() != 2000u64 { return -3i64; }
      match s0.duration_since(s0) {
        Result::Ok(sp) => { if sp.is_zero() { 42i64 } else { -5i64 } }
        Result::Err(_) => -6i64,
      }
    }
    None => -2i64,
  }
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    // No bind of the kind is linked into a provider instantiation: the
    // trace carries no crossing at all.
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    // Deterministic: a second run answers the same pinned numbers.
    let again = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(again.stdout.trim(), "42", "second VM run");

    let exe = dir.join("timefacadesim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// `std::sim::clock::Virtual` under `provides`: the test moves the clock
/// by hand between two facade reads, so the elapsed duration is exactly
/// the jumped amount on both legs, and a jump past `u64::MAX` saturates
/// (monotonic, never wrapping). Zero bind crossings in the trace: the
/// provider instantiation links no bind of the kind.
#[test]
fn virtual_clock_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("virtual-clock-sim");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"virtualclocksim\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::time::Instant;
use std::sim::clock::virtual;

pub fn main() -> i64
  provides(clock = std::sim::clock::Virtual)
  eff(clock) cost(time <= 512, work <= 512, mem <= 64)
{
  let mut v = virtual(1000000000u64);
  let t0 = Instant::now(&v);
  if v.advance(2000000000u64) != 3000000000u64 { return -1i64; }
  if t0.elapsed(&v).as_secs() != 2u64 { return -2i64; }
  if v.advance(18446744073709551615u64) != 18446744073709551615u64 { return -3i64; }
  if v.advance(1u64) != 18446744073709551615u64 { return -4i64; }
  42
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("virtualclocksim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119 step 0 continued: the `std::fs` facade over `std::sys::fs`
/// executes on both legs — create/write/sync/close, open/read/seek,
/// `read_to_end` tails, then the `fs::write`/`fs::read`/`fs::exists`
/// path helpers, with the bytes read back matching the bytes written
/// and a missing path answering `exists == false` (the leg that caught
/// the bindhost dropping sign extension on sub-64-bit signed results:
/// a refused `open` reading back as a positive descriptor). These are
/// the first buffer-carrying binds: `read`/`write` cross as slice
/// addresses on both legs (the VM snapshots the arena bytes and writes
/// the `read` back out; the native leg extracts the pointer field of
/// the slice value), and the trace replay answers from the recording
/// with both data files deleted. Closing goes through the module
/// function `std::fs::close` — an own-receiver method's result loses
/// its closed layout at the caller's match (see `stdlib/std/fs.lat`).
#[test]
fn fs_facade_executes_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-facade");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"fsfacade\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    let data = dir.join("facade-data.txt");
    let data2 = dir.join("facade-data2.txt");
    let missing = dir.join("facade-data-missing.txt");
    let source = r#"use std::fs::File;
use std::fs::close;
use std::fs::exists;
use std::fs::IoErr;
use std::fs::OpenErr;
use std::fs::SeekFrom;

pub fn main(cap: &mut Cap[fs]) -> i64 eff(fs) cost(time <= 4000000, work <= 4000000, mem <= 4000000) {
    let mut w: own File = match File::create("__PATH__", cap) {
        Ok(f) => f,
        Err(OpenErr::Failed) => { return -1i64; }
    };
    let mut src: own ByteBuf[8] = ByteBuf::new();
    match src.try_push(65u8) { Ok(_) => {} Err(_) => {} }
    match src.try_push(66u8) { Ok(_) => {} Err(_) => {} }
    match src.try_push(67u8) { Ok(_) => {} Err(_) => {} }
    match src.try_push(68u8) { Ok(_) => {} Err(_) => {} }
    match src.try_push(69u8) { Ok(_) => {} Err(_) => {} }
    let sv = src.as_bytes();
    let mut nw: u64 = 0u64;
    match w.write(sv, cap) {
        Ok(n) => { nw = n; }
        Err(IoErr::Failed) => { nw = 0u64; }
        Err(IoErr::UnexpectedEof) => { nw = 0u64; }
        Err(IoErr::InvalidData) => { nw = 0u64; }
    }
    src.free();
    let mut synced: bool = false;
    match w.sync_all(cap) {
        Ok(_) => { synced = true; }
        Err(IoErr::Failed) => { synced = false; }
        Err(IoErr::UnexpectedEof) => { synced = false; }
        Err(IoErr::InvalidData) => { synced = false; }
    }
    let mut closed: bool = false;
    let cres = close(w, cap);
    match cres {
        Ok(_) => { closed = true; }
        Err(IoErr::Failed) => { closed = false; }
        Err(IoErr::UnexpectedEof) => { closed = false; }
        Err(IoErr::InvalidData) => { closed = false; }
    }
    if nw != 5u64 || !synced || !closed {
        return -4i64;
    }
    let mut r: own File = match File::open("__PATH__", cap) {
        Ok(f) => f,
        Err(OpenErr::Failed) => { return -5i64; }
    };
    let mut dst: own ByteBuf[8] = ByteBuf::new();
    match dst.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match dst.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match dst.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match dst.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    let dv = dst.as_mut_bytes();
    let mut nr: u64 = 0u64;
    match r.read(dv, cap) {
        Ok(n) => { nr = n; }
        Err(IoErr::Failed) => { nr = 0u64; }
        Err(IoErr::UnexpectedEof) => { nr = 0u64; }
        Err(IoErr::InvalidData) => { nr = 0u64; }
    }
    let mut pos: u64 = 0u64;
    match r.seek(SeekFrom::Current(0i64), cap) {
        Ok(p) => { pos = p; }
        Err(IoErr::Failed) => { pos = 0u64; }
        Err(IoErr::UnexpectedEof) => { pos = 0u64; }
        Err(IoErr::InvalidData) => { pos = 0u64; }
    }
    let view = dst.as_bytes();
    let b0: u8 = if view.len() > 0u64 { view[0u64] } else { 0u8 };
    let b1: u8 = if view.len() > 1u64 { view[1u64] } else { 0u8 };
    let b2: u8 = if view.len() > 2u64 { view[2u64] } else { 0u8 };
    let b3: u8 = if view.len() > 3u64 { view[3u64] } else { 0u8 };
    let ok = nr == 4u64 && pos == 4u64 && view.len() == 4u64
        && b0 == 65u8 && b1 == 66u8 && b2 == 67u8 && b3 == 68u8;
    let mut tail_len: u64 = 0u64;
    let mut tail0: u8 = 0u8;
    match r.read_to_end(cap) {
        Ok(v) => {
            tail_len = v.len();
            if v.len() > 0u64 { tail0 = v[0u64]; }
            v.free();
        }
        Err(IoErr::Failed) => { tail_len = 0u64; }
        Err(IoErr::UnexpectedEof) => { tail_len = 0u64; }
        Err(IoErr::InvalidData) => { tail_len = 0u64; }
    }
    dst.free();
    let mut closed2: bool = false;
    let cres2 = close(r, cap);
    match cres2 {
        Ok(_) => { closed2 = true; }
        Err(IoErr::Failed) => { closed2 = false; }
        Err(IoErr::UnexpectedEof) => { closed2 = false; }
        Err(IoErr::InvalidData) => { closed2 = false; }
    }
    let mut hb: own ByteBuf[4] = ByteBuf::new();
    match hb.try_push(90u8) { Ok(_) => {} Err(_) => {} }
    match hb.try_push(91u8) { Ok(_) => {} Err(_) => {} }
    let hv = hb.as_bytes();
    let mut wrok: bool = false;
    match std::fs::write("__PATH2__", hv, cap) {
        Ok(_) => { wrok = true; }
        Err(IoErr::Failed) => { wrok = false; }
        Err(IoErr::UnexpectedEof) => { wrok = false; }
        Err(IoErr::InvalidData) => { wrok = false; }
    }
    hb.free();
    let mut hlen: u64 = 0u64;
    let mut hb0: u8 = 0u8;
    let mut hb1: u8 = 0u8;
    match std::fs::read("__PATH2__", cap) {
        Ok(v) => {
            hlen = v.len();
            if v.len() > 0u64 { hb0 = v[0u64]; }
            if v.len() > 1u64 { hb1 = v[1u64]; }
            v.free();
        }
        Err(IoErr::Failed) => { hlen = 0u64; }
        Err(IoErr::UnexpectedEof) => { hlen = 0u64; }
        Err(IoErr::InvalidData) => { hlen = 0u64; }
    }
    let ex1: bool = exists("__PATH2__", cap);
    let ex0: bool = exists("__PATH3__", cap);
    let helpers_ok = wrok && hlen == 2u64 && hb0 == 90u8 && hb1 == 91u8 && ex1 && !ex0;
    if ok && closed2 && tail_len == 1u64 && tail0 == 69u8 && helpers_ok { 42i64 } else { -10i64 }
}"#
    .replace("__PATH3__", missing.to_str().unwrap())
    .replace("__PATH2__", data2.to_str().unwrap())
    .replace("__PATH__", data.to_str().unwrap());
    std::fs::write(dir.join("src/main.lat"), source).unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    assert_eq!(
        std::fs::read(&data).unwrap(),
        b"ABCDE".to_vec(),
        "the VM leg wrote the first file"
    );
    assert_eq!(
        std::fs::read(&data2).unwrap(),
        b"Z[".to_vec(),
        "the VM leg wrote the second file"
    );

    // Twenty crossings: the File phase (create/write/fsync/close,
    // open/read/lseek, the read_to_end reads, close) and the helper
    // phase (write's create+write+close, read's open+read+close, both
    // exists probes) — opens of the missing path cross too, its close
    // does not.
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 20, "trace:\n{trace}");
    assert_eq!(trace.matches("b1|open|").count(), 6, "trace:\n{trace}");
    assert_eq!(trace.matches("b1|close|").count(), 5, "trace:\n{trace}");
    for symbol in ["write", "fsync", "read", "lseek"] {
        assert!(
            trace.contains(&format!("b1|{symbol}|")),
            "no {symbol} crossing:\n{trace}"
        );
    }

    // Replay answers from the recording alone: with both data files
    // gone it stays identical, and it recreates neither.
    std::fs::remove_file(&data).unwrap();
    std::fs::remove_file(&data2).unwrap();
    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);
    assert!(!data.exists(), "replay must not touch the filesystem");
    assert!(!data2.exists(), "replay must not touch the filesystem");

    let exe = dir.join("fsfacade_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
    assert_eq!(
        std::fs::read(&data).unwrap(),
        b"ABCDE".to_vec(),
        "the native leg wrote the first file"
    );
    assert_eq!(
        std::fs::read(&data2).unwrap(),
        b"Z[".to_vec(),
        "the native leg wrote the second file"
    );
}

/// D-119 step 2, kind `fs`: the same `std::fs` facade over a root's
/// `provides(fs = std::sim::fs::Mem)` — the trait calls on the
/// elaborated `&mut Mem` borrow resolve to Mem's descriptor surface
/// (opens mint slot descriptors, positions advance, `open_create`
/// truncates, writes splice), the sys handler and its binds are not
/// linked into this expansion (zero `b1|` trace records), and nothing
/// touches the host filesystem.
#[test]
fn fs_facade_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-facade-sim");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"fsfacadesim\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::fs::File;
use std::fs::close;
use std::fs::exists;
use std::fs::OpenErr;
use std::fs::SeekFrom;
use std::sim::fs::drop_mem;
use std::sim::fs::file_of;
use std::sim::fs::mem4;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 8192, work <= 8192, mem <= 4096)
{
    let mut m = mem4(
        file_of("a.txt", 0x2au8, 4u64),
        file_of("b.txt", 1u8, 2u64),
        file_of("c.txt", 2u8, 0u64),
        file_of("d.txt", 3u8, 1u64)
    );
    let mut f: own File = match File::open("a.txt", &mut m) {
        Ok(f0) => f0,
        Err(OpenErr::Failed) => { drop_mem(m); return -11i64; }
    };
    let mut total: u64 = 0u64;
    match f.read_to_end(&mut m) {
        Ok(v) => {
            total = v.len();
            if v.len() > 0u64 { if v[0u64] != 0x2au8 { total = 99u64; } }
            v.free();
        }
        Err(_) => { total = 98u64; }
    }
    match f.seek(SeekFrom::Start(1u64), &mut m) {
        Ok(p) => { if p != 1u64 { total = 97u64; } }
        Err(_) => { total = 96u64; }
    }
    let mut buf: own ByteBuf[4] = ByteBuf::new();
    match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    let view = buf.as_mut_bytes();
    let mut nr: u64 = 0u64;
    match f.read(view, &mut m) {
        Ok(n) => { nr = n; }
        Err(_) => { nr = 99u64; }
    }
    let bv = buf.as_bytes();
    if bv.len() > 0u64 { if bv[0u64] != 0x2au8 { nr = 98u64; } }
    buf.free();
    match close(f, &mut m) {
        Ok(_) => {}
        Err(_) => { total = 95u64; }
    }
    let ex = exists("a.txt", &mut m);
    let nex = exists("missing.txt", &mut m);
    let mut w: own File = match File::create("a.txt", &mut m) {
        Ok(f0) => f0,
        Err(OpenErr::Failed) => { drop_mem(m); return -12i64; }
    };
    let mut src: own ByteBuf[4] = ByteBuf::new();
    match src.try_push(88u8) { Ok(_) => {} Err(_) => {} }
    match src.try_push(89u8) { Ok(_) => {} Err(_) => {} }
    let mut wok: bool = false;
    match w.write_all(src.as_bytes(), &mut m) {
        Ok(_) => { wok = true; }
        Err(_) => {}
    }
    src.free();
    match close(w, &mut m) {
        Ok(_) => {}
        Err(_) => { wok = false; }
    }
    let mut rlen: u64 = 0u64;
    match std::fs::read("a.txt", &mut m) {
        Ok(v) => {
            rlen = v.len();
            if v.len() > 0u64 { if v[0u64] != 88u8 { rlen = 99u64; } }
            v.free();
        }
        Err(_) => { rlen = 98u64; }
    }
    drop_mem(m);
    if total == 4u64 && nr == 3u64 && ex && !nex && wok && rlen == 2u64 { 42i64 } else { -13i64 }
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("fsfacadesim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// Dynamic `Mem` rows over the facade (D-119): `File::create` on a name
/// the table does not have mints the fifth row, a seek past the written
/// bytes leaves a zero gap, and the file reads back whole through
/// `std::fs::read` — every answer computed by the provider, so the trace
/// holds no binds and the replay is identical.
#[test]
fn fs_dynamic_names_execute_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-dyn-names");
    package(
        &dir,
        r#"use std::fs::File;
use std::fs::close;
use std::fs::exists;
use std::fs::OpenErr;
use std::fs::SeekFrom;
use std::sim::fs::drop_mem;
use std::sim::fs::file_of;
use std::sim::fs::mem4;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 16384, work <= 16384, mem <= 8192)
{
  let mut m = mem4(
    file_of("a.txt", 0x2au8, 4u64),
    file_of("b.txt", 1u8, 2u64),
    file_of("c.txt", 2u8, 0u64),
    file_of("d.txt", 3u8, 1u64)
  );
  let mut verdict: i64 = 42i64;
  let mut w: own File = match File::create("new.txt", &mut m) {
    Ok(f0) => f0,
    Err(OpenErr::Failed) => { drop_mem(m); return -11i64; }
  };
  let mut src: own ByteBuf[8] = ByteBuf::new();
  match src.try_push(65u8) { Ok(_) => {} Err(_) => {} }
  match src.try_push(66u8) { Ok(_) => {} Err(_) => {} }
  match w.write_all(src.as_bytes(), &mut m) {
    Ok(_) => {}
    Err(_) => { verdict = -12i64; }
  }
  src.free();
  match w.seek(SeekFrom::Start(5u64), &mut m) {
    Ok(p) => { if p != 5u64 { verdict = -13i64; } }
    Err(_) => { verdict = -14i64; }
  }
  let mut src2: own ByteBuf[2] = ByteBuf::new();
  match src2.try_push(88u8) { Ok(_) => {} Err(_) => {} }
  match src2.try_push(89u8) { Ok(_) => {} Err(_) => {} }
  match w.write_all(src2.as_bytes(), &mut m) {
    Ok(_) => {}
    Err(_) => { verdict = -15i64; }
  }
  src2.free();
  match close(w, &mut m) {
    Ok(_) => {}
    Err(_) => { verdict = -16i64; }
  }
  if verdict == 42i64 && !exists("new.txt", &mut m) { verdict = -17i64; }
  match std::fs::read("new.txt", &mut m) {
    Ok(v) => {
      if v.len() != 7u64 { verdict = -18i64; }
      if v.len() >= 7u64 {
        if v[0u64] != 65u8 || v[1u64] != 66u8 || v[2u64] != 0u8 || v[5u64] != 88u8 || v[6u64] != 89u8 { verdict = -19i64; }
      }
      v.free();
    }
    Err(_) => { if verdict == 42i64 { verdict = -20i64; } }
  }
  if verdict == 42i64 && exists("nope.txt", &mut m) { verdict = -21i64; }
  drop_mem(m);
  verdict
}"#,
    );
    let manifest = dir.join("lat.toml");
    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");
    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);
    let exe = dir.join("fsdynnames_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// `sim::fs::TmpDir` over the facade: `fresh_name` hands out `tmp0`,
/// `tmp1`, … — names the table does not have yet — and creating the
/// first of them through the facade mints its row in the delegated
/// `Mem`, so it exists and reads back while the second fresh name still
/// does not. The two names differ (checked with the consuming `!=` last,
/// after their last use as paths), and no bind crosses either leg.
#[test]
fn fs_tmpdir_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-tmpdir-names");
    package(
        &dir,
        r#"use std::fs::File;
use std::fs::close;
use std::fs::exists;
use std::fs::OpenErr;
use std::sim::fs::drop_tmpdir;
use std::sim::fs::tmpdir;

pub fn main() -> i64
  provides(fs = std::sim::fs::TmpDir)
  eff(fs) cost(time <= 16384, work <= 16384, mem <= 8192)
{
  let mut d = tmpdir();
  let n1 = d.fresh_name();
  let n2 = d.fresh_name();
  let mut verdict: i64 = 42i64;
  if n1.len() != 4u64 || n2.len() != 4u64 { verdict = -11i64; }
  let mut w: own File = match File::create(n1.as_str(), &mut d) {
    Ok(f0) => f0,
    Err(OpenErr::Failed) => { n1.free(); n2.free(); drop_tmpdir(d); return -12i64; }
  };
  let mut src: own ByteBuf[4] = ByteBuf::new();
  match src.try_push(104u8) { Ok(_) => {} Err(_) => {} }
  match src.try_push(105u8) { Ok(_) => {} Err(_) => {} }
  match w.write_all(src.as_bytes(), &mut d) {
    Ok(_) => {}
    Err(_) => { verdict = -13i64; }
  }
  src.free();
  match close(w, &mut d) {
    Ok(_) => {}
    Err(_) => { verdict = -14i64; }
  }
  if verdict == 42i64 && !exists(n1.as_str(), &mut d) { verdict = -15i64; }
  if verdict == 42i64 && exists(n2.as_str(), &mut d) { verdict = -16i64; }
  if verdict == 42i64 {
    match std::fs::read(n1.as_str(), &mut d) {
      Ok(v) => {
        if v.len() != 2u64 { verdict = -17i64; }
        if v.len() >= 2u64 {
          if v[0u64] != 104u8 || v[1u64] != 105u8 { verdict = -18i64; }
        }
        v.free();
      }
      Err(_) => { verdict = -19i64; }
    }
  }
  let ne = n1 != n2;
  drop_tmpdir(d);
  if verdict == 42i64 && ne { 42i64 } else { verdict }
}"#,
    );
    let manifest = dir.join("lat.toml");
    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");
    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);
    let exe = dir.join("fstmpdir_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119 step 0 continued: the `std::rand` facade over `std::sys::rand`
/// executes on both legs — two `fill`s of an 8-byte buffer, asserting
/// only what entropy guarantees: the bytes are not all zero and two
/// fills differ (each failure is a 2^-64-class event; the assertions
/// are on the *shape* of the crossing, never on values). The trace
/// replay is the determinism leg: the recorded bytes are written back,
/// so the replayed program recomputes the same verdicts and answers
/// identical without touching the kernel source.
#[test]
fn rand_facade_executes_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("rand-facade");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"randfacade\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(dir.join("src/main.lat"), r#"use std::rand::RandErr;
use std::rand::fill;

pub fn main(cap: &mut Cap[rand]) -> i64 eff(rand) cost(time <= 4096, work <= 4096, mem <= 4096) {
    let mut b: own ByteBuf[8] = ByteBuf::new();
    let mut i: u64 = 0u64;
    while i < 8u64 {
        match b.try_push(0u8) { Ok(_) => {} Err(_) => {} }
        i = i + 1u64;
    }
    let v = b.as_mut_bytes();
    let mut ok1: bool = false;
    match fill(v, cap) {
        Ok(_) => { ok1 = true; }
        Err(RandErr::Failed) => { ok1 = false; }
    }
    let s1 = b.as_bytes();
    let w1: u8 = if s1.len() > 0u64 { s1[0u64] } else { 0u8 };
    let w2: u8 = if s1.len() > 1u64 { s1[1u64] } else { 0u8 };
    let w3: u8 = if s1.len() > 2u64 { s1[2u64] } else { 0u8 };
    let w4: u8 = if s1.len() > 3u64 { s1[3u64] } else { 0u8 };
    let w5: u8 = if s1.len() > 4u64 { s1[4u64] } else { 1u8 };
    let w6: u8 = if s1.len() > 5u64 { s1[5u64] } else { 2u8 };
    let w7: u8 = if s1.len() > 6u64 { s1[6u64] } else { 3u8 };
    let w8: u8 = if s1.len() > 7u64 { s1[7u64] } else { 4u8 };
    let v2 = b.as_mut_bytes();
    let mut ok2: bool = false;
    match fill(v2, cap) {
        Ok(_) => { ok2 = true; }
        Err(RandErr::Failed) => { ok2 = false; }
    }
    let s2 = b.as_bytes();
    let x1: u8 = if s2.len() > 0u64 { s2[0u64] } else { 0u8 };
    let x2: u8 = if s2.len() > 1u64 { s2[1u64] } else { 0u8 };
    let x3: u8 = if s2.len() > 2u64 { s2[2u64] } else { 0u8 };
    let x4: u8 = if s2.len() > 3u64 { s2[3u64] } else { 0u8 };
    let x5: u8 = if s2.len() > 4u64 { s2[4u64] } else { 1u8 };
    let x6: u8 = if s2.len() > 5u64 { s2[5u64] } else { 2u8 };
    let x7: u8 = if s2.len() > 6u64 { s2[6u64] } else { 3u8 };
    let x8: u8 = if s2.len() > 7u64 { s2[7u64] } else { 4u8 };
    b.free();
    let nonzero = w1 != 0u8 || w2 != 0u8 || w3 != 0u8 || w4 != 0u8 || w5 != 0u8 || w6 != 0u8 || w7 != 0u8 || w8 != 0u8;
    let differs = w1 != x1 || w2 != x2 || w3 != x3 || w4 != x4 || w5 != x5 || w6 != x6 || w7 != x7 || w8 != x8;
    if ok1 && ok2 && nonzero && differs { 42i64 } else { -1i64 }
}"#).unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|getrandom|").count(), 2, "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("randfacade_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119 step 2, kind `rand`: the same `std::rand::fill` facade over a
/// root's `provides(rand = std::sim::rand::Tape)` — the trait call on the
/// elaborated `&mut Tape` borrow resolves to the tape's `fill`, the sys
/// handler and its `getrandom` bind are not linked into this expansion
/// (zero `b1|` trace records), two tapes seeded alike fill alike, and a
/// differently seeded tape differs. Identical on both legs and across
/// runs, because the bytes are a function of the seed alone.
#[test]
fn rand_facade_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("rand-facade-sim");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"randfacadesim\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::rand::RandErr;
use std::rand::fill;
use std::sim::rand::seeded;

pub fn main() -> i64
  provides(rand = std::sim::rand::Tape)
  eff(rand) cost(time <= 4096, work <= 4096, mem <= 4096)
{
    let mut b1: own ByteBuf[8] = ByteBuf::new();
    let mut b2: own ByteBuf[8] = ByteBuf::new();
    let mut b3: own ByteBuf[8] = ByteBuf::new();
    let mut i: u64 = 0u64;
    while i < 8u64 {
        match b1.try_push(0u8) { Ok(_) => {} Err(_) => {} }
        match b2.try_push(0u8) { Ok(_) => {} Err(_) => {} }
        match b3.try_push(0u8) { Ok(_) => {} Err(_) => {} }
        i = i + 1u64;
    }
    let mut t1 = seeded(7u64);
    let mut t2 = seeded(7u64);
    let mut t3 = seeded(8u64);
    let v1 = b1.as_mut_bytes();
    let mut ok1: bool = false;
    match fill(v1, &mut t1) {
        Ok(_) => { ok1 = true; }
        Err(RandErr::Failed) => { ok1 = false; }
    }
    let v2 = b2.as_mut_bytes();
    let mut ok2: bool = false;
    match fill(v2, &mut t2) {
        Ok(_) => { ok2 = true; }
        Err(RandErr::Failed) => { ok2 = false; }
    }
    let v3 = b3.as_mut_bytes();
    let mut ok3: bool = false;
    match fill(v3, &mut t3) {
        Ok(_) => { ok3 = true; }
        Err(RandErr::Failed) => { ok3 = false; }
    }
    let s1 = b1.as_bytes();
    let s2 = b2.as_bytes();
    let s3 = b3.as_bytes();
    let mut same: bool = true;
    let mut differs: bool = false;
    if s1.len() > 0u64 && s2.len() > 0u64 && s3.len() > 0u64 {
        if s1[0u64] != s2[0u64] { same = false; }
        if s1[0u64] != s3[0u64] { differs = true; }
    } else { same = false; }
    if s1.len() > 1u64 && s2.len() > 1u64 && s3.len() > 1u64 {
        if s1[1u64] != s2[1u64] { same = false; }
        if s1[1u64] != s3[1u64] { differs = true; }
    } else { same = false; }
    if s1.len() > 2u64 && s2.len() > 2u64 && s3.len() > 2u64 {
        if s1[2u64] != s2[2u64] { same = false; }
        if s1[2u64] != s3[2u64] { differs = true; }
    } else { same = false; }
    if s1.len() > 3u64 && s2.len() > 3u64 && s3.len() > 3u64 {
        if s1[3u64] != s2[3u64] { same = false; }
        if s1[3u64] != s3[3u64] { differs = true; }
    } else { same = false; }
    if s1.len() > 4u64 && s2.len() > 4u64 && s3.len() > 4u64 {
        if s1[4u64] != s2[4u64] { same = false; }
        if s1[4u64] != s3[4u64] { differs = true; }
    } else { same = false; }
    if s1.len() > 5u64 && s2.len() > 5u64 && s3.len() > 5u64 {
        if s1[5u64] != s2[5u64] { same = false; }
        if s1[5u64] != s3[5u64] { differs = true; }
    } else { same = false; }
    if s1.len() > 6u64 && s2.len() > 6u64 && s3.len() > 6u64 {
        if s1[6u64] != s2[6u64] { same = false; }
        if s1[6u64] != s3[6u64] { differs = true; }
    } else { same = false; }
    if s1.len() > 7u64 && s2.len() > 7u64 && s3.len() > 7u64 {
        if s1[7u64] != s2[7u64] { same = false; }
        if s1[7u64] != s3[7u64] { differs = true; }
    } else { same = false; }
    b1.free();
    b2.free();
    b3.free();
    if ok1 && ok2 && ok3 && same && differs { 42i64 } else { -1i64 }
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    // No bind of the kind is linked into a provider instantiation.
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("randfacadesim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// The `std::io` facade over the sealed `std::sys::stdio` descriptors
/// (D-119 step 0): `Stderr::write`/`write_all` cross `write`, both
/// output handles' `flush` answer `Ok` without crossing, `Stdout::write`
/// of an empty slice crosses and counts 0, and `Stdin::read` at EOF
/// counts 0. The VM leg runs with a null stdin, so the read is EOF by
/// construction; replay must reproduce the counts from the recorded
/// payloads alone.
#[test]
fn stdio_facade_executes_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("stdio-facade");
    package(
        &dir,
        r#"use std::io::StdioErr;
use std::io::stderr;
use std::io::stdin;
use std::io::stdout;

pub fn main(cap: &mut Cap[stdio]) -> i64 eff(stdio) cost(time <= 4096, work <= 4096, mem <= 4096) {
    let mut err = stderr();
    let mut msg: own ByteBuf[4] = ByteBuf::new();
    match msg.try_push(111u8) { Ok(_) => {} Err(_) => {} }
    match msg.try_push(107u8) { Ok(_) => {} Err(_) => {} }
    match msg.try_push(10u8) { Ok(_) => {} Err(_) => {} }
    let mv = msg.as_bytes();
    let mut ok: bool = false;
    let mut nw: u64 = 0u64;
    match err.write(mv, cap) {
        Ok(c) => { nw = c; }
        Err(StdioErr::Failed) => { nw = 0u64; }
        Err(StdioErr::UnexpectedEof) => { nw = 0u64; }
    }
    match err.write_all(mv, cap) {
        Ok(_) => { ok = true; }
        Err(StdioErr::Failed) => { ok = false; }
        Err(StdioErr::UnexpectedEof) => { ok = false; }
    }
    match err.flush(cap) {
        Ok(_) => {}
        Err(_) => { ok = false; }
    }
    msg.free();
    let mut out = stdout();
    let mut empty: own ByteBuf[1] = ByteBuf::new();
    let ev = empty.as_bytes();
    let mut ne: u64 = 99u64;
    match out.write(ev, cap) {
        Ok(c) => { ne = c; }
        Err(StdioErr::Failed) => { ne = 98u64; }
        Err(StdioErr::UnexpectedEof) => { ne = 97u64; }
    }
    match out.flush(cap) {
        Ok(_) => {}
        Err(_) => { ok = false; }
    }
    empty.free();
    let mut inp = stdin();
    let mut buf: own ByteBuf[4] = ByteBuf::new();
    match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    let bv = buf.as_mut_bytes();
    let mut n: u64 = 99u64;
    match inp.read(bv, cap) {
        Ok(c) => { n = c; }
        Err(StdioErr::Failed) => { n = 98u64; }
        Err(StdioErr::UnexpectedEof) => { n = 97u64; }
    }
    buf.free();
    if ok && nw == 3u64 && ne == 0u64 && n == 0u64 { 42i64 } else { -1i64 }
}
"#,
    );
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 4, "trace:\n{trace}");
    assert!(trace.contains("b1|stdio_write|"), "trace:\n{trace}");
    assert!(trace.contains("b1|stdio_read|"), "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("stdiofacade_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).stdin(Stdio::null()).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119 step 2, kind `stdio`: the same `std::io` facade over a root's
/// `provides(stdio = std::sim::stdio::Sink)` — the trait calls on the
/// elaborated `&Sink` borrow resolve to the sink's impl (writes count,
/// reads end), the sys handler and its `stdio_read`/`stdio_write` binds
/// are not linked into this expansion (zero `b1|` trace records), and
/// nothing reaches the process's real streams.
#[test]
fn stdio_facade_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("stdio-facade-sim");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"stdiofacadesim\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::io::stdin;
use std::io::stdout;
use std::io::stderr;
use std::sim::stdio::sink;

pub fn main() -> i64
  provides(stdio = std::sim::stdio::Sink)
  eff(stdio) cost(time <= 1024, work <= 1024, mem <= 256)
{
    let mut s = sink();
    let out = stdout();
    let errh = stderr();
    let inp = stdin();
    let mut b: own ByteBuf[8] = ByteBuf::new();
    let mut i: u64 = 0u64;
    while i < 8u64 {
        match b.try_push(0u8) { Ok(_) => {} Err(_) => {} }
        i = i + 1u64;
    }
    let w1 = match out.write(b.as_bytes(), &mut s) {
        Result::Ok(n) => n,
        Result::Err(_) => 999u64,
    };
    let w2 = match out.write_all(b.as_bytes(), &mut s) {
        Result::Ok(_) => 1u64,
        Result::Err(_) => 0u64,
    };
    let w3 = match errh.write(b.as_bytes(), &mut s) {
        Result::Ok(n) => n,
        Result::Err(_) => 999u64,
    };
    let f1 = match out.flush(&mut s) {
        Result::Ok(_) => 1u64,
        Result::Err(_) => 0u64,
    };
    let v = b.as_mut_bytes();
    let r1 = match inp.read(v, &mut s) {
        Result::Ok(n) => n,
        Result::Err(_) => 999u64,
    };
    b.free();
    if w1 == 8u64 && w2 == 1u64 && w3 == 8u64 && f1 == 1u64 && r1 == 0u64 { 42i64 } else { -1i64 }
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("stdiofacadesim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).stdin(Stdio::null()).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119 step 2, kind `stdio`, recording provider: the same facade over
/// `provides(stdio = std::sim::stdio::Capture)` — writes through both
/// output handles accumulate (merged, in call order) and are asserted
/// byte for byte, reads serve the scripted input in order then EOF, and
/// a trait call on a wrong descriptor is refused (`-1`). Zero `b1|`
/// records: no bind of the kind is linked into the instantiation.
#[test]
fn stdio_capture_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("stdio-capture-sim");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"capturesim\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::io::stdin;
use std::io::stdout;
use std::io::stderr;
use std::sim::stdio::Stdio;
use std::sim::stdio::capture_with;

pub fn main() -> i64
  provides(stdio = std::sim::stdio::Capture)
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 1024)
{
  let mut inp: own ByteBuf[3] = ByteBuf::new();
  match inp.try_push(97u8) { Ok(_) => {} Err(_) => {} }
  match inp.try_push(98u8) { Ok(_) => {} Err(_) => {} }
  match inp.try_push(99u8) { Ok(_) => {} Err(_) => {} }
  let mut cap = capture_with(inp.as_bytes());
  inp.free();
  let out = stdout();
  let errh = stderr();
  let inn = stdin();
  let mut b: own ByteBuf[2] = ByteBuf::new();
  match b.try_push(111u8) { Ok(_) => {} Err(_) => {} }
  match b.try_push(107u8) { Ok(_) => {} Err(_) => {} }
  let w1 = match out.write_all(b.as_bytes(), &mut cap) {
    Result::Ok(_) => 1u64,
    Result::Err(_) => 0u64,
  };
  let w2 = match errh.write(b.as_bytes(), &mut cap) {
    Result::Ok(n) => n,
    Result::Err(_) => 99u64,
  };
  b.free();
  let mut rb: own ByteBuf[4] = ByteBuf::new();
  match rb.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match rb.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match rb.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match rb.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  let v = rb.as_mut_bytes();
  let r1 = match inn.read(v, &mut cap) {
    Result::Ok(n) => n,
    Result::Err(_) => 99u64,
  };
  let v2 = rb.as_mut_bytes();
  let r2 = match inn.read(v2, &mut cap) {
    Result::Ok(n) => n,
    Result::Err(_) => 99u64,
  };
  let content_ok = if rb.len() >= 4u64 {
    let view = rb.as_bytes();
    view.len() == 4u64 && view[0] == 97u8 && view[2] == 99u8
  } else { false };
  rb.free();
  let mut exp: own ByteBuf[4] = ByteBuf::new();
  match exp.try_push(111u8) { Ok(_) => {} Err(_) => {} }
  match exp.try_push(107u8) { Ok(_) => {} Err(_) => {} }
  match exp.try_push(111u8) { Ok(_) => {} Err(_) => {} }
  match exp.try_push(107u8) { Ok(_) => {} Err(_) => {} }
  let merged_ok = cap.output_is(exp.as_bytes());
  let bad_w = cap.write_to(7i32, exp.as_bytes());
  exp.free();
  let mut scratch: own ByteBuf[1] = ByteBuf::new();
  let sv = scratch.as_mut_bytes();
  let bad_r = cap.read_from(1i32, sv);
  scratch.free();
  cap.free();
  if w1 == 1u64 && w2 == 2u64 && r1 == 3u64 && r2 == 0u64 && content_ok && merged_ok && bad_w == -1i64 && bad_r == -1i64 { 42i64 } else { -1i64 }
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("capturesim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).stdin(Stdio::null()).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// Per-root instantiation (SPEC §4.4): one program, three roots, three
/// elaborations — `main` over the sys clock token, one test over
/// `sim::clock::Fixed`, one over `sim::fs::Mem`. The facades are written
/// once over `&Cap[k]` and instantiated per root; the sys instantiation's
/// handler bodies must not leak into the provider instantiations (their
/// bare-named binds would trip the elaboration door), and the provider
/// bodies must not flatten the sys instantiation. `main` runs to 42 and
/// both tests pass on both executors.
#[test]
fn per_root_instantiations_of_different_kinds_run_side_by_side() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("per-root");
    package(
        &dir,
        r#"use std::time::{Duration, Instant};
use std::sim::clock::fixed;
use std::fs::File;
use std::fs::close;
use std::sim::fs::drop_mem;
use std::sim::fs::file_of;
use std::sim::fs::mem4;

pub fn main(cap: &Cap[clock]) -> i64
  eff(clock) cost(time <= 512, work <= 512, mem <= 64)
{
  let t0 = Instant::now(cap);
  let e = t0.elapsed(cap);
  if e.as_secs() > 3600u64 { return -4i64; }
  let d = Duration::from_millis(1500u64);
  if d.as_millis() != 1500u64 { return -1i64; }
  42i64
}

#[test]
pub fn sim_clock() -> bool
  provides(clock = std::sim::clock::Fixed)
  eff(clock) cost(time <= 512, work <= 512, mem <= 64)
{
  let c = fixed(500u64);
  let t0 = Instant::now(&c);
  t0.elapsed(&c).as_millis() == 0u64
}

#[test]
pub fn sim_fs() -> bool
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 8192, work <= 8192, mem <= 4096)
{
  let mut m = mem4(
      file_of("a.txt", 0x2au8, 4u64),
      file_of("b.txt", 1u8, 2u64),
      file_of("c.txt", 2u8, 0u64),
      file_of("d.txt", 3u8, 1u64)
  );
  let mut f: own File = match File::open("a.txt", &mut m) {
    Ok(f0) => f0,
    Err(_) => { drop_mem(m); return false; }
  };
  let mut ok = false;
  match f.read_to_end(&mut m) {
    Ok(v) => { ok = v.len() == 4u64; v.free(); }
    Err(_) => { ok = false; }
  }
  match close(f, &mut m) {
    Ok(_) => {}
    Err(_) => { ok = false; }
  }
  drop_mem(m);
  ok
}
"#,
    );
    let manifest = dir.join("lat.toml");

    let run = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "sys main over the clock token");

    for backend in ["vm", "native"] {
        let t = lat(
            &dir,
            &["test", manifest.to_str().unwrap(), "--backend", backend],
            &clang,
        );
        assert_eq!(t.code, 0, "test {backend} stderr: {}", t.stderr);
        assert!(
            t.stdout.contains("2 passed"),
            "test {backend} stdout: {}",
            t.stdout
        );
    }
}

/// The `std::fs` path surface over a `sim` provider (D-119): `write`,
/// then `metadata` answers the length and kind the table holds (and
/// `modified = None` — a fixture has no clock), one-step `mkdir`
/// mints directory rows `metadata` then reads as directories, `rename`
/// moves the name, `remove_file` frees it, and the freed name's
/// metadata refuses. `PathBuf`'s `join` answers the rooted/relative
/// spellings. No bind crosses either leg: the trace holds no `b1|`
/// lines and the replay is identical.
#[test]
fn fs_path_surface_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-path-sim");
    package(
        &dir,
        r#"use std::fs::metadata;
use std::fs::remove_file;
use std::fs::rename;
use std::fs::exists;
use std::fs::write;
use std::fs::PathBuf;
use std::fs::drop_path_buf;
use std::fs::Metadata;
use std::sim::fs::Fs;
use std::sim::fs::drop_mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 4000000, work <= 4000000, mem <= 4000000)
{
  let mut cap = std::sim::fs::mem();
  let mut verdict: i64 = 42i64;
  let mut hello: own ByteBuf[8] = ByteBuf::new();
  match hello.try_push(104u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(101u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(108u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(108u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(111u8) { Ok(_) => {} Err(_) => {} }
  match write("a.txt", hello.as_bytes(), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -1i64; }
  }
  hello.free();
  let m: Metadata = match metadata("a.txt", &mut cap) {
    Ok(m) => m,
    Err(_) => { verdict = -2i64; Metadata { len: 0u64, is_dir: false, is_file: false, modified: Option::None } }
  };
  if m.len != 5u64 || !m.is_file || m.is_dir { verdict = -3i64; }
  match m.modified { Option::Some(_) => { verdict = -4i64; } Option::None => {} }
  if cap.mkdir_path("x") != 0i32 { verdict = -5i64; }
  if cap.mkdir_path("x/y") != 0i32 { verdict = -5i64; }
  if cap.mkdir_path("x/y/z") != 0i32 { verdict = -5i64; }
  let md: Metadata = match metadata("x/y", &mut cap) {
    Ok(m2) => m2,
    Err(_) => { verdict = -6i64; Metadata { len: 0u64, is_dir: false, is_file: false, modified: Option::None } }
  };
  if !md.is_dir || md.is_file { verdict = -7i64; }
  match rename("a.txt", "x/y/b.txt", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -8i64; }
  }
  if exists("a.txt", &mut cap) { verdict = -9i64; }
  if !exists("x/y/b.txt", &mut cap) { verdict = -10i64; }
  match remove_file("x/y/b.txt", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -11i64; }
  }
  if exists("x/y/b.txt", &mut cap) { verdict = -12i64; }
  match metadata("x/y/b.txt", &mut cap) {
    Ok(_) => { verdict = -13i64; }
    Err(_) => {}
  }
  let p = PathBuf::from_str("logs");
  let j = p.join("app.log");
  if j.as_str().len() != 12u64 { verdict = -14i64; }
  let rooted = p.join("/abs.txt");
  if rooted.as_str().len() != 8u64 { verdict = -15i64; }
  let empty = PathBuf::from_str("");
  let ej = empty.join("rel.txt");
  if ej.as_str().len() != 7u64 { verdict = -16i64; }
  drop_path_buf(p);
  drop_path_buf(j);
  drop_path_buf(rooted);
  drop_path_buf(empty);
  drop_path_buf(ej);
  drop_mem(cap);
  verdict
}"#,
    );
    let manifest = dir.join("lat.toml");
    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");
    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);
    let exe = dir.join("fspathsim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// The `std::fs` path surface over the sys handler: `metadata` reads a
/// real `stat` (length, kind bits, a real modification time — the
/// substrate's timestamps exist, so `modified` is `Some`),
/// `File::metadata`/`sync_all` go through the descriptor, one-step
/// `mkdir` refuses a taken name, `rename` moves the file, `remove_file`
/// frees it, and removing a directory refuses. This leg is also the
/// regression for the extern-block naming collision: `std::sys::fs`
/// now spells four bind blocks in one module, two of them (`fcntl.h`,
/// `stdio.h`) with a single function each — named by a running count
/// they elaborate; named by block size they collided as `extern#1`.
#[test]
fn fs_path_surface_executes_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-path-sys");
    let base = dir.to_str().unwrap().to_string();
    let source = r#"use std::fs::metadata;
use std::fs::remove_file;
use std::fs::rename;
use std::fs::exists;
use std::fs::write;
use std::fs::File;
use std::fs::close;
use std::fs::OpenErr;
use std::sim::fs::Fs;

pub fn main(cap: &mut Cap[fs]) -> i64
  eff(fs) cost(time <= 4000000, work <= 4000000, mem <= 4000000)
{
  let mut verdict: i64 = 42i64;
  let mut hello: own ByteBuf[8] = ByteBuf::new();
  match hello.try_push(104u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(101u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(108u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(108u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(111u8) { Ok(_) => {} Err(_) => {} }
  match write("__DIR__/a.txt", hello.as_bytes(), cap) {
    Ok(_) => {}
    Err(_) => { verdict = -1i64; }
  }
  hello.free();
  let m = match metadata("__DIR__/a.txt", cap) {
    Ok(m) => m,
    Err(_) => { verdict = -2i64; return verdict; }
  };
  if m.len != 5u64 || !m.is_file || m.is_dir { verdict = -3i64; }
  match m.modified { Option::Some(_) => {} Option::None => { verdict = -4i64; } }
  let mut f: own File = match File::create("__DIR__/b.txt", cap) {
    Ok(f0) => f0,
    Err(OpenErr::Failed) => { return -5i64; }
  };
  match f.sync_all(cap) {
    Ok(_) => {}
    Err(_) => { verdict = -6i64; }
  }
  let fm = match f.metadata(cap) {
    Ok(m2) => m2,
    Err(_) => { verdict = -7i64; std::fs::Metadata { len: 99u64, is_dir: false, is_file: false, modified: Option::None } }
  };
  if fm.len != 0u64 || !fm.is_file { verdict = -8i64; }
  match close(f, cap) {
    Ok(_) => {}
    Err(_) => { verdict = -9i64; }
  }
  if cap.mkdir_path("__DIR__/sub") != 0i32 { verdict = -10i64; }
  if cap.mkdir_path("__DIR__/sub") == 0i32 { verdict = -11i64; }
  match metadata("__DIR__/sub", cap) {
    Ok(md) => { if !md.is_dir || md.is_file { verdict = -12i64; } }
    Err(_) => { verdict = -13i64; }
  }
  match rename("__DIR__/a.txt", "__DIR__/sub/a.txt", cap) {
    Ok(_) => {}
    Err(_) => { verdict = -14i64; }
  }
  if exists("__DIR__/a.txt", cap) { verdict = -15i64; }
  if !exists("__DIR__/sub/a.txt", cap) { verdict = -16i64; }
  match remove_file("__DIR__/sub/a.txt", cap) {
    Ok(_) => {}
    Err(_) => { verdict = -17i64; }
  }
  match metadata("__DIR__/sub/a.txt", cap) {
    Ok(_) => { verdict = -18i64; }
    Err(_) => {}
  }
  match remove_file("__DIR__/sub", cap) {
    Ok(_) => { verdict = -19i64; }
    Err(_) => {}
  }
  verdict
}"#;
    package(&dir, &source.replace("__DIR__", &base));
    let manifest = dir.join("lat.toml");
    let run = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    // The VM leg already created `sub` in this scratch dir; clear it so
    // the native leg's first mkdir is a creation, not an EEXIST.
    let _ = std::fs::remove_dir_all(dir.join("sub"));
    let exe = dir.join("fspathsys_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119, kind `net`: the `std::net` facade over the sealed sys handler
/// — bind, send_all_to, recv_into and close cross to the real syscalls
/// (`b1|` trace records for socket/bind/sendto/recvfrom/net_close), and the
/// native artifact talks real loopback UDP to itself.
#[test]
fn net_datagrams_execute_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("net-facade-sys");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"netfacadesys\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::net::close;
use std::net::Ipv4Addr;
use std::net::SockAddr;
use std::net::UdpSocket;
use std::net::IoErr;

fn addr(port: u16) -> SockAddr
  eff() cost(time <= 64, work <= 64, mem <= 32)
{
  SockAddr::v4(Ipv4Addr::new(127u8, 0u8, 0u8, 1u8), port)
}

pub fn main(cap: &mut Cap[net]) -> i64
  eff(net) cost(time <= 1048576, work <= 1048576, mem <= 1048576)
{
  let mut verdict: i64 = 42i64;
  let mut hello: own ByteBuf[16] = ByteBuf::new();
  match hello.try_push(104u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(105u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(10u8) { Ok(_) => {} Err(_) => {} }
  let mut a: own UdpSocket = match UdpSocket::bind(addr(19101u16), cap) {
    Ok(s) => s,
    Err(_) => { hello.free(); return -1i64; }
  };
  match a.send_all_to(hello.as_bytes(), addr(19101u16), cap) {
    Ok(_) => {}
    Err(_) => { verdict = -3i64; }
  }
  let mut buf: own ByteBuf[16] = ByteBuf::new();
  match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match a.recv_into(buf.as_mut_bytes(), cap) {
    Ok((n, src, meta)) => {
      if n != 3u64 { verdict = -8i64; }
      if src.port() != 19101u16 { verdict = -9i64; }
      if meta.src.port() != 19101u16 { verdict = -10i64; }
    }
    Err(IoErr::Failed) => { verdict = -13i64; }
    Err(IoErr::UnexpectedEof) => { verdict = -14i64; }
    Err(IoErr::InvalidData) => { verdict = -14i64; }
  }
  let rb = buf.as_bytes();
  if rb.len() > 2u64 {
    if rb[0u64] != 104u8 || rb[1u64] != 105u8 || rb[2u64] != 10u8 { verdict = -15i64; }
  }
  match close(a, cap) {
    Ok(_) => {}
    Err(_) => { verdict = -30i64; }
  }
  buf.free();
  hello.free();
  verdict
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    for symbol in ["socket", "bind", "sendto", "recvfrom", "net_close"] {
        assert!(
            trace.contains(&format!("b1|{symbol}|")),
            "no {symbol} crossing:\n{trace}"
        );
    }

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("netfacadesys_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119, kind `net`: the same `std::net` facade over a root's
/// `provides(net = std::sim::net::Loopback)` — the trait calls resolve
/// to the loopback provider's datagram table (binds mint descriptors,
/// sends queue by destination, receives drain in order, scripted
/// arrivals land on their bound port), the sys handler and its binds
/// are not linked into this expansion (zero `b1|` trace records), and
/// nothing touches the host network.
#[test]
fn net_datagrams_execute_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("net-facade-sim");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"netfacadesim\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::net::capabilities;
use std::net::close;
use std::net::parse_sock_addr;
use std::net::Ecn;
use std::net::IoErr;
use std::net::Ipv4Addr;
use std::net::SockAddr;
use std::net::UdpSocket;
use std::sim::net::drop_loopback;
use std::sim::net::loopback;

fn addr(port: u16) -> SockAddr
  eff() cost(time <= 64, work <= 64, mem <= 32)
{
  SockAddr::v4(Ipv4Addr::new(127u8, 0u8, 0u8, 1u8), port)
}

pub fn main() -> i64
  provides(net = std::sim::net::Loopback)
  eff(net) cost(time <= 1048576, work <= 1048576, mem <= 1048576)
{
  let mut verdict: i64 = 42i64;
  let mut cap = loopback();
  let mut hello: own ByteBuf[16] = ByteBuf::new();
  match hello.try_push(104u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(105u8) { Ok(_) => {} Err(_) => {} }
  match hello.try_push(10u8) { Ok(_) => {} Err(_) => {} }
  let mut a: own UdpSocket = match UdpSocket::bind(addr(9101u16), &mut cap) {
    Ok(s) => s,
    Err(_) => { hello.free(); drop_loopback(cap); return -1i64; }
  };
  let mut b: own UdpSocket = match UdpSocket::bind(addr(9102u16), &mut cap) {
    Ok(s) => s,
    Err(_) => {
      match close(a, &mut cap) { Ok(_) => {} Err(_) => {} }
      hello.free();
      drop_loopback(cap);
      return -2i64;
    }
  };
  match a.send_all_to(hello.as_bytes(), addr(9102u16), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -3i64; }
  }
  if cap.datagram_count() != 1u64 { verdict = -4i64; }
  if cap.datagram_dst_port(0u64) != 9102u16 { verdict = -5i64; }
  if cap.datagram_src_port(0u64) != 9101u16 { verdict = -6i64; }
  if cap.datagram_dst_ip(0u64) != 2130706433u32 { verdict = -35i64; }
  if cap.datagram_byte(0u64, 2u64) != 10u8 { verdict = -7i64; }
  let mut buf: own ByteBuf[16] = ByteBuf::new();
  match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match buf.try_push(0u8) { Ok(_) => {} Err(_) => {} }
  match b.recv_into(buf.as_mut_bytes(), &mut cap) {
    Ok((n, src, meta)) => {
      if n != 3u64 { verdict = -8i64; }
      if src.port() != 9101u16 { verdict = -9i64; }
      if meta.src.port() != 9101u16 { verdict = -10i64; }
      if meta.truncated { verdict = -33i64; }
      match meta.ecn { Ecn::NotEct => {} _ => { verdict = -34i64; } }
      match meta.dst { Option::Some(_) => { verdict = -11i64; } Option::None => {} }
      match meta.ts { Option::Some(_) => { verdict = -12i64; } Option::None => {} }
    }
    Err(IoErr::Failed) => { verdict = -13i64; }
    Err(IoErr::UnexpectedEof) => { verdict = -14i64; }
    Err(IoErr::InvalidData) => { verdict = -14i64; }
  }
  let rb = buf.as_bytes();
  if rb.len() > 2u64 {
    if rb[0u64] != 104u8 || rb[1u64] != 105u8 || rb[2u64] != 10u8 { verdict = -15i64; }
  }
  match b.send_to(hello.as_bytes(), addr(9101u16), &mut cap) {
    Ok(3u64) => {}
    Ok(_) => { verdict = -16i64; }
    Err(_) => { verdict = -17i64; }
  }
  match a.recv_into(buf.as_mut_bytes(), &mut cap) {
    Ok((3u64, _, _)) => {}
    Ok(_) => { verdict = -18i64; }
    Err(_) => { verdict = -19i64; }
  }
  match a.recv_into(buf.as_mut_bytes(), &mut cap) {
    Ok(_) => { verdict = -20i64; }
    Err(_) => {}
  }
  cap.add_datagram(2130706433u32, 9103u16, 2130706433u32, 7777u16, hello.as_bytes());
  let mut c: own UdpSocket = match UdpSocket::bind(addr(9103u16), &mut cap) {
    Ok(s) => s,
    Err(_) => {
      match close(a, &mut cap) { Ok(_) => {} Err(_) => {} }
      match close(b, &mut cap) { Ok(_) => {} Err(_) => {} }
      buf.free();
      hello.free();
      drop_loopback(cap);
      return -21i64;
    }
  };
  match c.recv_into(buf.as_mut_bytes(), &mut cap) {
    Ok((3u64, src, _)) => { if src.port() != 7777u16 { verdict = -22i64; } }
    Ok(_) => { verdict = -23i64; }
    Err(_) => { verdict = -24i64; }
  }
  let caps = capabilities();
  if caps.scatter_gather || caps.gso || caps.ecn || caps.dst_addr { verdict = -25i64; }
  match parse_sock_addr("127.0.0.1:8080") {
    Ok((ip, port)) => {
      if ip != 2130706433u32 { verdict = -36i64; }
      if port != 8080u16 { verdict = -26i64; }
    }
    Err(_) => { verdict = -27i64; }
  }
  match parse_sock_addr("127.0.0.256:80") {
    Ok(_) => { verdict = -28i64; }
    Err(_) => {}
  }
  match parse_sock_addr("127.0.0.1:99999") {
    Ok(_) => { verdict = -29i64; }
    Err(_) => {}
  }
  match close(a, &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -30i64; }
  }
  match close(b, &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -31i64; }
  }
  match close(c, &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -32i64; }
  }
  drop_loopback(cap);
  buf.free();
  hello.free();
  verdict
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");

    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);

    let exe = dir.join("netfacadesim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// The UTF-8 crossing executes: `std::text::validate` over a
/// buffer-backed slice answers the valid view and the `valid_up_to`
/// position (payload read downstream), and `String::from_utf8` over a
/// `Vec` — whose index-slice views the container header in this build,
/// so the conversion walks by direct index instead (see
/// `stdlib/std/text.lat`) — owns valid text byte-for-byte and refuses
/// invalid bytes at the first bad sequence, truncated tails naming
/// their head. VM, native and jit legs must agree.
#[test]
fn text_utf8_validation_executes() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("text-utf8");
    package(
        &dir,
        r#"use std::text::validate;
use std::text::Utf8Err;
use std::text::FromUtf8Err;

pub fn main() -> i64
  eff() cost(time <= 100000, work <= 100000, mem <= 100000)
{
    let mut score: i64 = 0i64;
    let mut b: own ByteBuf[16] = ByteBuf::new();
    match b.try_push(104u8) { Ok(_) => {} Err(_) => {} }
    match b.try_push(0xC3u8) { Ok(_) => {} Err(_) => {} }
    match b.try_push(0xA9u8) { Ok(_) => {} Err(_) => {} }
    match validate(b.as_bytes()) {
        Ok(s) => { if s.len() == 3u64 { score = score + 1i64; } }
        Err(_) => {}
    }
    b.free();
    let mut c: own ByteBuf[16] = ByteBuf::new();
    match c.try_push(97u8) { Ok(_) => {} Err(_) => {} }
    match c.try_push(0xFFu8) { Ok(_) => {} Err(_) => {} }
    match validate(c.as_bytes()) {
        Ok(_) => {}
        Err(Utf8Err::Invalid(at)) => { if at == 1u64 { score = score + 2i64; } }
    }
    c.free();
    let mut v: own Vec[u8] = Vec::new();
    v.push(104u8);
    v.push(105u8);
    let oklen: u64 = match String::from_utf8(v) {
        Ok(s) => { let n = s.len(); s.free(); n }
        Err(_) => 999u64,
    };
    if oklen == 2u64 { score = score + 4i64; }
    let mut u: own Vec[u8] = Vec::new();
    u.push(104u8);
    u.push(0xC3u8);
    u.push(0xA9u8);
    u.push(33u8);
    let good: bool = match String::from_utf8(u) {
        Ok(s) => {
            let sv = s.as_str();
            let ok: bool = if sv.len() == 4u64 {
                sv[1u64] == 0xC3u8 && sv[2u64] == 0xA9u8 && sv[3u64] == 33u8 && sv[0u64] == 104u8
            } else { false };
            s.free();
            ok
        }
        Err(_) => false,
    };
    if good { score = score + 8i64; }
    let mut w: own Vec[u8] = Vec::new();
    w.push(97u8);
    w.push(0xC3u8);
    w.push(0x28u8);
    let at: u64 = match String::from_utf8(w) {
        Ok(s) => { s.free(); 999u64 }
        Err(FromUtf8Err::Invalid(a)) => a,
    };
    if at == 1u64 { score = score + 16i64; }
    let mut x: own Vec[u8] = Vec::new();
    x.push(0xF0u8);
    x.push(0x9Fu8);
    x.push(0x92u8);
    let at2: u64 = match String::from_utf8(x) {
        Ok(s) => { s.free(); 999u64 }
        Err(FromUtf8Err::Invalid(a)) => a,
    };
    if at2 == 0u64 { score = score + 32i64; }
    if score == 63i64 { 42i64 } else { score }
}

#[test]
pub fn text_from_utf8_refuses_truncated_tail() -> bool
  eff() cost(time <= 100000, work <= 100000, mem <= 100000)
{
    let mut x: own Vec[u8] = Vec::new();
    x.push(0x61u8);
    x.push(0xE2u8);
    x.push(0x82u8);
    match String::from_utf8(x) {
        Ok(s) => { s.free(); false }
        Err(FromUtf8Err::Invalid(a)) => a == 1u64,
    }
}
"#,
    );
    let manifest = dir.join("lat.toml");
    let run = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let exe = dir.join("textutf8_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");

    let jit = lat(
        &dir,
        &["test", manifest.to_str().unwrap(), "--backend", "jit"],
        &clang,
    );
    assert_eq!(jit.code, 0, "jit stderr: {}", jit.stderr);
    assert!(
        jit.stdout.contains("1 passed"),
        "jit stdout: {}",
        jit.stdout
    );
}

/// `fs::read_to_string` over a `sim` provider: valid text comes back
/// owned, invalid bytes answer `IoErr::InvalidData` (the kind
/// `read_to_string`'s own validation produces), and a missing path
/// answers `IoErr::Failed` — all three answers of the bytes crossing,
/// on both executors, with no bind crossed.
#[test]
fn fs_read_to_string_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-read-string-sim");
    package(
        &dir,
        r#"use std::fs::IoErr;
use std::sim::fs::drop_mem;
use std::sim::fs::file_of;
use std::sim::fs::mem4;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 8192, work <= 8192, mem <= 4096)
{
    let mut m = mem4(
        file_of("a.txt", 0x61u8, 3u64),
        file_of("bad.bin", 0xFFu8, 2u64),
        file_of("c.txt", 2u8, 0u64),
        file_of("d.txt", 3u8, 1u64)
    );
    let mut score: i64 = 0i64;
    match std::fs::read_to_string("a.txt", &mut m) {
        Ok(s) => {
            let sv = s.as_str();
            if sv.len() == 3u64 { if sv[0u64] == 0x61u8 { score = score + 1i64; } }
            s.free();
        }
        Err(_) => {}
    }
    match std::fs::read_to_string("bad.bin", &mut m) {
        Ok(s) => { s.free(); }
        Err(IoErr::InvalidData) => { score = score + 2i64; }
        Err(IoErr::Failed) => {}
        Err(IoErr::UnexpectedEof) => {}
    }
    match std::fs::read_to_string("missing.txt", &mut m) {
        Ok(s) => { s.free(); }
        Err(IoErr::Failed) => { score = score + 4i64; }
        Err(_) => {}
    }
    drop_mem(m);
    if score == 7i64 { 42i64 } else { score }
}
"#,
    );
    let manifest = dir.join("lat.toml");
    let run = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let exe = dir.join("fsreadstring_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// `fs::read_to_string` over the sys handler: the same three answers
/// through real descriptors — invalid bytes written to a file answer
/// `InvalidData`, valid multibyte text answers owned and byte-exact,
/// and a missing path answers `Failed`.
#[test]
fn fs_read_to_string_executes_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-read-string-sys");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"fsreadstring\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    let good = dir.join("good.txt");
    let bad = dir.join("bad.bin");
    let missing = dir.join("missing.txt");
    let source = r#"use std::fs::IoErr;

pub fn main(cap: &mut Cap[fs]) -> i64 eff(fs) cost(time <= 4000000, work <= 4000000, mem <= 4000000) {
    let mut score: i64 = 0i64;
    let mut bb: own ByteBuf[4] = ByteBuf::new();
    match bb.try_push(0xFFu8) { Ok(_) => {} Err(_) => {} }
    match bb.try_push(0x41u8) { Ok(_) => {} Err(_) => {} }
    match std::fs::write("__BAD__", bb.as_bytes(), cap) {
        Ok(_) => {}
        Err(_) => {}
    }
    bb.free();
    match std::fs::read_to_string("__BAD__", cap) {
        Ok(s) => { s.free(); }
        Err(IoErr::InvalidData) => { score = score + 1i64; }
        Err(_) => {}
    }
    let mut gb: own ByteBuf[4] = ByteBuf::new();
    match gb.try_push(104u8) { Ok(_) => {} Err(_) => {} }
    match gb.try_push(0xC3u8) { Ok(_) => {} Err(_) => {} }
    match gb.try_push(0xA9u8) { Ok(_) => {} Err(_) => {} }
    match std::fs::write("__GOOD__", gb.as_bytes(), cap) {
        Ok(_) => {}
        Err(_) => {}
    }
    gb.free();
    match std::fs::read_to_string("__GOOD__", cap) {
        Ok(s) => {
            let sv = s.as_str();
            let ok: bool = if sv.len() == 3u64 {
                sv[0u64] == 104u8 && sv[1u64] == 0xC3u8 && sv[2u64] == 0xA9u8
            } else { false };
            if ok { score = score + 2i64; }
            s.free();
        }
        Err(_) => {}
    }
    match std::fs::read_to_string("__MISSING__", cap) {
        Ok(s) => { s.free(); }
        Err(IoErr::Failed) => { score = score + 4i64; }
        Err(_) => {}
    }
    if score == 7i64 { 42i64 } else { score }
}"#
    .replace("__MISSING__", missing.to_str().unwrap())
    .replace("__GOOD__", good.to_str().unwrap())
    .replace("__BAD__", bad.to_str().unwrap());
    std::fs::write(dir.join("src/main.lat"), source).unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    assert_eq!(std::fs::read(&bad).unwrap(), vec![0xFFu8, 0x41u8]);

    let exe = dir.join("fsreadstring_sys_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// The `fs::create_dir_all` prefix walk and the `PathBuf` component
/// queries over the sim provider: nested creation lands every
/// ancestor as a directory row, a second walk over existing
/// directories answers `Ok`, a plain file keeping a prefix name
/// refuses `IoErr::Failed` (at the file and below it), the empty
/// path and a root alone answer `Ok`, trailing slashes are ignored,
/// and `parent`/`file_name`/`extension` answer the §12.2 component
/// rules (owned values — the methods' doc comments record why the
/// SPEC's borrowed views are not spelled). Trace carries no bind
/// records (`b1|`), replay identical — the walk is facade logic over
/// the provider trait, not new syscalls.
#[test]
fn fs_create_dir_all_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-create-dir-all-sim");
    package(
        &dir,
        r#"use std::fs::IoErr;
use std::fs::PathBuf;
use std::fs::create_dir_all;
use std::fs::drop_path_buf;
use std::fs::metadata;
use std::fs::read;
use std::fs::write;
use std::sim::fs::drop_mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 4000000, work <= 4000000, mem <= 4000000)
{
  let mut cap = std::sim::fs::mem();
  let mut verdict: i64 = 42i64;
  match create_dir_all("logs/2027/01", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -1i64; }
  }
  match metadata("logs/2027/01", &mut cap) {
    Ok(m) => { if !m.is_dir { verdict = -2i64; } }
    Err(_) => { verdict = -2i64; }
  }
  match metadata("logs/2027", &mut cap) {
    Ok(m) => { if !m.is_dir { verdict = -3i64; } }
    Err(_) => { verdict = -3i64; }
  }
  match create_dir_all("logs/2027/01", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -4i64; }
  }
  let mut wb: own ByteBuf[8] = ByteBuf::new();
  match wb.try_push(104u8) { Ok(_) => {} Err(_) => {} }
  match wb.try_push(105u8) { Ok(_) => {} Err(_) => {} }
  match write("logs/2027/01/a.txt", wb.as_bytes(), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -5i64; }
  }
  wb.free();
  match read("logs/2027/01/a.txt", &mut cap) {
    Ok(v) => { if v.len() != 2u64 { verdict = -6i64; } v.free(); }
    Err(_) => { verdict = -6i64; }
  }
  let mut fb: own ByteBuf[4] = ByteBuf::new();
  match fb.try_push(120u8) { Ok(_) => {} Err(_) => {} }
  match write("plain", fb.as_bytes(), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -7i64; }
  }
  fb.free();
  match create_dir_all("plain", &mut cap) {
    Ok(_) => { verdict = -8i64; }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -8i64; }
  }
  match create_dir_all("plain/sub", &mut cap) {
    Ok(_) => { verdict = -9i64; }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -9i64; }
  }
  match create_dir_all("", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -10i64; }
  }
  match create_dir_all("/", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -11i64; }
  }
  match create_dir_all("x/y/", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -12i64; }
  }
  match metadata("x/y", &mut cap) {
    Ok(m) => { if !m.is_dir { verdict = -13i64; } }
    Err(_) => { verdict = -13i64; }
  }
  let pb = PathBuf::from_str("a/b.tar.gz");
  match pb.parent() {
    Option::Some(parb) => {
      let sv = parb.as_str();
      if sv.len() == 1u64 {
        if sv[0u64] != 97u8 { verdict = -14i64; }
      } else { verdict = -14i64; }
      drop_path_buf(parb);
    }
    Option::None => { verdict = -14i64; }
  }
  match pb.file_name() {
    Option::Some(s) => {
      let sv = s.as_str();
      if sv.len() == 8u64 {
        if sv[0u64] != 98u8 { verdict = -15i64; }
        if sv[7u64] != 122u8 { verdict = -15i64; }
      } else { verdict = -15i64; }
      s.free();
    }
    Option::None => { verdict = -15i64; }
  }
  match pb.extension() {
    Option::Some(s) => {
      let sv = s.as_str();
      if sv.len() == 2u64 {
        if sv[0u64] != 103u8 { verdict = -16i64; }
        if sv[1u64] != 122u8 { verdict = -16i64; }
      } else { verdict = -16i64; }
      s.free();
    }
    Option::None => { verdict = -16i64; }
  }
  drop_path_buf(pb);
  let solo = PathBuf::from_str("solo");
  match solo.parent() {
    Option::Some(parb) => {
      if parb.as_str().len() != 0u64 { verdict = -17i64; }
      drop_path_buf(parb);
    }
    Option::None => { verdict = -17i64; }
  }
  drop_path_buf(solo);
  let hid = PathBuf::from_str(".gitignore");
  match hid.extension() {
    Option::Some(s) => { verdict = -18i64; s.free(); }
    Option::None => {}
  }
  match hid.parent() {
    Option::Some(parb) => {
      if parb.as_str().len() != 0u64 { verdict = -19i64; }
      drop_path_buf(parb);
    }
    Option::None => { verdict = -19i64; }
  }
  drop_path_buf(hid);
  let root = PathBuf::from_str("/");
  match root.parent() {
    Option::Some(parb) => { verdict = -20i64; drop_path_buf(parb); }
    Option::None => {}
  }
  match root.file_name() {
    Option::Some(s) => { verdict = -21i64; s.free(); }
    Option::None => {}
  }
  drop_path_buf(root);
  let dot = PathBuf::from_str(".");
  match dot.file_name() {
    Option::Some(s) => { verdict = -22i64; s.free(); }
    Option::None => {}
  }
  match dot.parent() {
    Option::Some(parb) => {
      if parb.as_str().len() != 0u64 { verdict = -23i64; }
      drop_path_buf(parb);
    }
    Option::None => { verdict = -23i64; }
  }
  drop_path_buf(dot);
  drop_mem(cap);
  verdict
}"#,
    );
    let manifest = dir.join("lat.toml");
    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");
    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);
    let exe = dir.join("fscdasim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// The same walk over the sys handler: `mkdir` binds create the
/// ancestors for real, an existing directory prefix reads back
/// through `stat` as success, a plain file in the way refuses
/// `IoErr::Failed`, and a file written into the created tree reads
/// back whole. No cleanup between the legs: the walk is idempotent
/// by construction, so the native leg re-walking the VM leg's tree
/// is itself part of the claim.
#[test]
fn fs_create_dir_all_executes_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-create-dir-all-sys");
    let base = dir.to_str().unwrap().to_string();
    let source = r#"use std::fs::IoErr;
use std::fs::PathBuf;
use std::fs::create_dir_all;
use std::fs::drop_path_buf;
use std::fs::metadata;
use std::fs::read;
use std::fs::write;

pub fn main(cap: &mut Cap[fs]) -> i64
  eff(fs) cost(time <= 4000000, work <= 4000000, mem <= 4000000)
{
  let mut verdict: i64 = 42i64;
  match create_dir_all("__DIR__/deep/deeper", cap) {
    Ok(_) => {}
    Err(_) => { verdict = -1i64; }
  }
  match metadata("__DIR__/deep/deeper", cap) {
    Ok(m) => { if !m.is_dir || m.is_file { verdict = -2i64; } }
    Err(_) => { verdict = -2i64; }
  }
  match metadata("__DIR__/deep", cap) {
    Ok(m) => { if !m.is_dir { verdict = -3i64; } }
    Err(_) => { verdict = -3i64; }
  }
  match create_dir_all("__DIR__/deep/deeper", cap) {
    Ok(_) => {}
    Err(_) => { verdict = -4i64; }
  }
  let mut wb: own ByteBuf[8] = ByteBuf::new();
  match wb.try_push(104u8) { Ok(_) => {} Err(_) => {} }
  match wb.try_push(105u8) { Ok(_) => {} Err(_) => {} }
  match write("__DIR__/deep/deeper/f.txt", wb.as_bytes(), cap) {
    Ok(_) => {}
    Err(_) => { verdict = -5i64; }
  }
  wb.free();
  match read("__DIR__/deep/deeper/f.txt", cap) {
    Ok(v) => { if v.len() != 2u64 { verdict = -6i64; } v.free(); }
    Err(_) => { verdict = -6i64; }
  }
  let mut fb: own ByteBuf[4] = ByteBuf::new();
  match fb.try_push(120u8) { Ok(_) => {} Err(_) => {} }
  match write("__DIR__/blocker", fb.as_bytes(), cap) {
    Ok(_) => {}
    Err(_) => { verdict = -7i64; }
  }
  fb.free();
  match create_dir_all("__DIR__/blocker", cap) {
    Ok(_) => { verdict = -8i64; }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -8i64; }
  }
  match create_dir_all("__DIR__/blocker/sub", cap) {
    Ok(_) => { verdict = -9i64; }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -9i64; }
  }
  match create_dir_all("__DIR__/trail/", cap) {
    Ok(_) => {}
    Err(_) => { verdict = -10i64; }
  }
  match metadata("__DIR__/trail", cap) {
    Ok(m) => { if !m.is_dir { verdict = -11i64; } }
    Err(_) => { verdict = -11i64; }
  }
  let pb = PathBuf::from_str("a/b.tar.gz");
  match pb.extension() {
    Option::Some(s) => {
      let sv = s.as_str();
      if sv.len() == 2u64 {
        if sv[0u64] != 103u8 { verdict = -12i64; }
        if sv[1u64] != 122u8 { verdict = -12i64; }
      } else { verdict = -12i64; }
      s.free();
    }
    Option::None => { verdict = -12i64; }
  }
  drop_path_buf(pb);
  verdict
}"#;
    package(&dir, &source.replace("__DIR__", &base));
    let manifest = dir.join("lat.toml");
    let run = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    let exe = dir.join("fscdasy_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// `fs::read_dir` over the sim provider: `Mem` rows keyed by spelled
/// path give direct children only (a grandchild never lists), the
/// facade joins and sorts ascending by path bytes, trailing slashes
/// are ignored, a missing path and a plain file refuse
/// `IoErr::Failed`, an empty directory lists zero entries, the empty
/// path refuses, and `.` lists the table's root rows. Trace carries
/// no bind records (`b1|`), replay identical — the walk is facade
/// logic over the trait's `dir_count`/`dir_entry` verbs.
#[test]
fn fs_read_dir_executes_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-read-dir-sim");
    package(
        &dir,
        r#"use std::fs::IoErr;
use std::fs::create_dir_all;
use std::fs::read_dir;
use std::fs::PathBuf;
use std::fs::write;
use std::sim::fs::drop_mem;

pub fn main() -> i64
  provides(fs = std::sim::fs::Mem)
  eff(fs) cost(time <= 100000000, work <= 100000000, mem <= 10000000)
{
  let mut cap = std::sim::fs::mem();
  let mut verdict: i64 = 42i64;
  match create_dir_all("s", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -1i64; }
  }
  let mut b: own ByteBuf[4] = ByteBuf::new();
  match b.try_push(120u8) { Ok(_) => {} Err(_) => {} }
  match write("s/m.txt", b.as_bytes(), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -2i64; }
  }
  match write("s/z.txt", b.as_bytes(), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -3i64; }
  }
  match write("s/a.txt", b.as_bytes(), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -4i64; }
  }
  b.free();
  match create_dir_all("s/sub", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -5i64; }
  }
  let mut b2: own ByteBuf[4] = ByteBuf::new();
  match b2.try_push(120u8) { Ok(_) => {} Err(_) => {} }
  match write("s/sub/deep.txt", b2.as_bytes(), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -6i64; }
  }
  match write("top.txt", b2.as_bytes(), &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -7i64; }
  }
  b2.free();
  match read_dir("s", &mut cap) {
    Ok(v) => {
      if v.len() != 4u64 { verdict = -8i64; }
      let mut w: own Vec[own PathBuf] = v;
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == 7u64 {
            if sv[6u64] != 116u8 { verdict = -9i64; }
          } else { verdict = -9i64; }
          p.free();
        }
        Option::None => { verdict = -9i64; }
      }
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == 7u64 {
            if sv[2u64] != 109u8 { verdict = -10i64; }
          } else { verdict = -10i64; }
          p.free();
        }
        Option::None => { verdict = -10i64; }
      }
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == 5u64 {
            if sv[4u64] != 98u8 { verdict = -11i64; }
          } else { verdict = -11i64; }
          p.free();
        }
        Option::None => { verdict = -11i64; }
      }
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == 7u64 {
            if sv[2u64] != 122u8 { verdict = -12i64; }
          } else { verdict = -12i64; }
          p.free();
        }
        Option::None => { verdict = -12i64; }
      }
      w.free();
    }
    Err(_) => { verdict = -8i64; }
  }
  match read_dir("s/", &mut cap) {
    Ok(v) => { if v.len() != 4u64 { verdict = -13i64; } v.free(); }
    Err(_) => { verdict = -13i64; }
  }
  match read_dir("nope", &mut cap) {
    Ok(v) => { verdict = -14i64; v.free(); }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -14i64; }
  }
  match read_dir("s/a.txt", &mut cap) {
    Ok(v) => { verdict = -15i64; v.free(); }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -15i64; }
  }
  match create_dir_all("empty", &mut cap) {
    Ok(_) => {}
    Err(_) => { verdict = -16i64; }
  }
  match read_dir("empty", &mut cap) {
    Ok(v) => { if v.len() != 0u64 { verdict = -17i64; } v.free(); }
    Err(_) => { verdict = -17i64; }
  }
  match read_dir("", &mut cap) {
    Ok(v) => { verdict = -18i64; v.free(); }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -18i64; }
  }
  match read_dir(".", &mut cap) {
    Ok(v) => {
      if v.len() != 3u64 { verdict = -19i64; }
      let mut w: own Vec[own PathBuf] = v;
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == 7u64 {
            if sv[6u64] != 121u8 { verdict = -20i64; }
          } else { verdict = -20i64; }
          p.free();
        }
        Option::None => { verdict = -20i64; }
      }
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == 3u64 {
            if sv[2u64] != 115u8 { verdict = -21i64; }
          } else { verdict = -21i64; }
          p.free();
        }
        Option::None => { verdict = -21i64; }
      }
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == 9u64 {
            if sv[8u64] != 116u8 { verdict = -22i64; }
          } else { verdict = -22i64; }
          p.free();
        }
        Option::None => { verdict = -22i64; }
      }
      w.free();
    }
    Err(_) => { verdict = -19i64; }
  }
  drop_mem(cap);
  verdict
}"#,
    );
    let manifest = dir.join("lat.toml");
    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");
    let replay = lat(
        &dir,
        &[
            "replay",
            manifest.to_str().unwrap(),
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(replay.code, 0, "replay stderr: {}", replay.stderr);
    assert!(replay.stdout.contains("identical"), "{}", replay.stdout);
    let exe = dir.join("fsreadsim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// The same listing over the sys handler: the program builds its own
/// tree (`__DIR__/tree` with files written out of order and a nested
/// directory two levels down), then `read_dir` must answer the
/// direct entries only, full paths sorted ascending by bytes,
/// whatever order the kernel enumerated them in; a missing path, a
/// plain file and the empty path refuse `IoErr::Failed`. The native
/// leg re-reads the VM leg's tree — listing is read-only, so no
/// cleanup between legs.
#[test]
fn fs_read_dir_executes_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("fs-read-dir-sys");
    let base = dir.to_str().unwrap().to_string();
    let plen = base.len();
    let source = r#"use std::fs::IoErr;
use std::fs::create_dir_all;
use std::fs::read_dir;
use std::fs::PathBuf;
use std::fs::write;

pub fn main(cap: &mut Cap[fs]) -> i64
  eff(fs) cost(time <= 100000000, work <= 100000000, mem <= 10000000)
{
  let mut verdict: i64 = 42i64;
  match create_dir_all("__DIR__/tree/sub", cap) {
    Ok(_) => {}
    Err(_) => { verdict = -1i64; }
  }
  let mut b: own ByteBuf[4] = ByteBuf::new();
  match b.try_push(120u8) { Ok(_) => {} Err(_) => {} }
  match write("__DIR__/tree/z.txt", b.as_bytes(), cap) {
    Ok(_) => {}
    Err(_) => { verdict = -2i64; }
  }
  match write("__DIR__/tree/a.txt", b.as_bytes(), cap) {
    Ok(_) => {}
    Err(_) => { verdict = -3i64; }
  }
  match write("__DIR__/tree/mid.txt", b.as_bytes(), cap) {
    Ok(_) => {}
    Err(_) => { verdict = -4i64; }
  }
  match write("__DIR__/tree/sub/deep.txt", b.as_bytes(), cap) {
    Ok(_) => {}
    Err(_) => { verdict = -5i64; }
  }
  b.free();
  match read_dir("__DIR__/tree", cap) {
    Ok(v) => {
      if v.len() != 4u64 { verdict = -6i64; }
      let mut w: own Vec[own PathBuf] = v;
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == PLEN + 11u64 {
            if sv[PLEN + 10u64] != 116u8 { verdict = -7i64; }
          } else { verdict = -7i64; }
          p.free();
        }
        Option::None => { verdict = -7i64; }
      }
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == PLEN + 13u64 {
            if sv[PLEN + 12u64] != 116u8 { verdict = -8i64; }
            if sv[PLEN + 6u64] != 109u8 { verdict = -8i64; }
          } else { verdict = -8i64; }
          p.free();
        }
        Option::None => { verdict = -8i64; }
      }
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == PLEN + 9u64 {
            if sv[PLEN + 8u64] != 98u8 { verdict = -9i64; }
          } else { verdict = -9i64; }
          p.free();
        }
        Option::None => { verdict = -9i64; }
      }
      match w.remove(0u64) {
        Option::Some(p) => {
          let sv = p.as_str();
          if sv.len() == PLEN + 11u64 {
            if sv[PLEN + 6u64] != 122u8 { verdict = -10i64; }
          } else { verdict = -10i64; }
          p.free();
        }
        Option::None => { verdict = -10i64; }
      }
      w.free();
    }
    Err(_) => { verdict = -6i64; }
  }
  match read_dir("__DIR__/tree/sub/", cap) {
    Ok(v) => { if v.len() != 1u64 { verdict = -11i64; } v.free(); }
    Err(_) => { verdict = -11i64; }
  }
  match read_dir("__DIR__/tree/nope", cap) {
    Ok(v) => { verdict = -12i64; v.free(); }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -12i64; }
  }
  match read_dir("__DIR__/tree/a.txt", cap) {
    Ok(v) => { verdict = -13i64; v.free(); }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -13i64; }
  }
  match read_dir("", cap) {
    Ok(v) => { verdict = -14i64; v.free(); }
    Err(IoErr::Failed) => {}
    Err(_) => { verdict = -14i64; }
  }
  verdict
}"#;
    let source = source
        .replace("__DIR__", &base)
        .replace("PLEN", &plen.to_string());
    package(&dir, &source);
    let manifest = dir.join("lat.toml");
    let run = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");
    let exe = dir.join("fsreadsys_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// The buffered layer over the sealed sys handler: a `BufReader` over
/// `Stdin` answers EOF (`Ok(0)`) through the trait `read`, and a
/// `BufWriter` over `Stderr` holds its bytes until `flush` crosses the
/// write bind once, after which `close` flushes nothing more. The VM
/// leg runs with null stdin, so the read is EOF by construction; the
/// trace must show exactly the fill read and the flush write crossing.
#[test]
fn stdio_buffers_execute_over_sys() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("stdio-buffers-sys");
    package(
        &dir,
        r#"use std::io::BufReader;
use std::io::BufWriter;
use std::io::stderr;
use std::io::stdin;

pub fn main(cap: &mut Cap[stdio]) -> i64 eff(stdio) cost(time <= 1000000, work <= 1000000, mem <= 1000000) {
    let mut ok: bool = true;
    let inp = stdin();
    let mut br: own BufReader[Stdin] = BufReader::new(inp);
    let mut dst: own ByteBuf[4] = ByteBuf::new();
    match dst.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match dst.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match dst.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    match dst.try_push(0u8) { Ok(_) => {} Err(_) => {} }
    let view = dst.as_mut_bytes();
    let mut br_view = &mut br;
    match br_view.read(view, cap) {
        Ok(n) => { if n != 0u64 { ok = false; } }
        Err(_) => { ok = false; }
        _ => { ok = false; }
    }
    dst.free();
    let back = br.into_inner();
    back.free();
    let mut bw: own BufWriter[Stderr] = BufWriter::new(stderr());
    let mut msg: own ByteBuf[2] = ByteBuf::new();
    match msg.try_push(111u8) { Ok(_) => {} Err(_) => {} }
    match msg.try_push(107u8) { Ok(_) => {} Err(_) => {} }
    let mut bw_view = &mut bw;
    match bw_view.write(msg.as_bytes(), cap) {
        Ok(n) => { if n != 2u64 { ok = false; } }
        Err(_) => { ok = false; }
        _ => { ok = false; }
    }
    match bw.flush(cap) {
        Ok(_) => {}
        Err(_) => { ok = false; }
        _ => { ok = false; }
    }
    msg.free();
    match bw.close(cap) {
        Ok(_) => {}
        Err(_) => { ok = false; }
        _ => { ok = false; }
    }
    if ok { 42i64 } else { -1i64 }
}
"#,
    );
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "42", "VM leg");

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 2, "trace:\n{trace}");
    assert!(trace.contains("b1|stdio_read|"), "trace:\n{trace}");
    assert!(trace.contains("b1|stdio_write|"), "trace:\n{trace}");

    let exe = dir.join("stdiobuffers_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).stdin(Stdio::null()).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
}

/// D-119 print-macro slice: under `provides(stdio = …Capture)` the
/// `println!`/`eprintln!` macros lower to the provider's
/// `Stdio::write_to` (fd 1 and 2), so the text lands in the capture —
/// 12 bytes of stdout line plus 10 of stderr line — and nothing reaches
/// the host streams on either leg. Before the routing, the macros
/// emitted the builtin io write and the capture stayed empty while the
/// text leaked to real stdout (measured in D-119).
#[test]
fn print_macros_execute_over_sim_provider() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("print-macros-sim");
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"printmacrossim\"\nedition = \"3.0.6\"\nkind = \"bin\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        r#"use std::sim::stdio::capture_with;

pub fn main() -> i64
  provides(stdio = std::sim::stdio::Capture)
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 4096)
{
  let mut inp_bytes: own ByteBuf[1] = ByteBuf::new();
  match inp_bytes.try_push(0u8) { Result::Ok(_) => {} Result::Err(_) => {} }
  let mut cap = capture_with(inp_bytes.as_bytes());
  inp_bytes.free();
  println!("hello-probe");
  eprintln!("err-probe");
  let n = cap.written_len();
  cap.free();
  n as i64
}
"#,
    )
    .unwrap();
    let manifest = dir.join("lat.toml");

    let run = lat(
        &dir,
        &[
            "run",
            manifest.to_str().unwrap(),
            "--trace",
            dir.join("trace.latr").to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert_eq!(run.stdout.trim(), "22", "VM leg");
    assert!(
        !run.stdout.contains("hello-probe"),
        "VM leak: {}",
        run.stdout
    );

    let trace = std::fs::read_to_string(dir.join("trace.latr")).unwrap();
    assert_eq!(trace.matches("b1|").count(), 0, "trace:\n{trace}");

    let exe = dir.join("printmacrossim_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).stdin(Stdio::null()).output().unwrap();
    assert_eq!(native.status.code(), Some(22), "native exit code");
    assert!(native.stdout.is_empty(), "native leaked to stdout");
    assert!(native.stderr.is_empty(), "native leaked to stderr");
}

/// The sys instantiation is unchanged: with only the sealed
/// `&Cap[stdio]` token in scope there is no elaborated provider value,
/// so the macros keep the builtin write to the process streams.
#[test]
fn print_macros_execute_over_sys_cap() {
    let Some(clang) = frontend() else { return };
    let dir = scratch("print-macros-sys");
    package(
        &dir,
        r#"pub fn main(cap: &Cap[stdio]) -> i64
  eff(stdio) cost(time <= 4096, work <= 4096, mem <= 4096)
{
  println!("hello-probe");
  42i64
}
"#,
    );
    let manifest = dir.join("lat.toml");

    let run = lat(&dir, &["run", manifest.to_str().unwrap()], &clang);
    assert_eq!(run.code, 0, "run stderr: {}", run.stderr);
    assert!(run.stdout.contains("hello-probe"), "VM leg: {}", run.stdout);
    assert!(run.stdout.trim().ends_with("42"), "VM leg: {}", run.stdout);

    let exe = dir.join("printmacrossys_native");
    let build = lat(
        &dir,
        &[
            "build",
            manifest.to_str().unwrap(),
            "--target",
            "llvm",
            "-o",
            exe.to_str().unwrap(),
        ],
        &clang,
    );
    assert_eq!(build.code, 0, "build stderr: {}", build.stderr);
    let native = Command::new(&exe).stdin(Stdio::null()).output().unwrap();
    assert_eq!(native.status.code(), Some(42), "native exit code");
    assert!(
        String::from_utf8_lossy(&native.stdout).contains("hello-probe"),
        "native leg lost the sys write"
    );
}
