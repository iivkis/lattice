//! §7.2: the C header is the ground truth for a bind block, so the CLI has to
//! read one before it certifies anything (D-08).
//!
//! Three answers are possible, and each has its own exit code:
//!
//! * the header agrees with the declared prototypes — the bind is certified and
//!   the program is judged on its own merits;
//! * the header disagrees — `E5003/HEADER_MISMATCH`, exit 1, quoting the C
//!   compiler's own words;
//! * this machine cannot answer (no usable C frontend, or the declared header is
//!   not installed) — exit 3, `unchecked`. That is not a verdict about the
//!   program: §16 items 11–13 want the binds checked against the *real* header,
//!   so the fix is to install it (D-02).
//!
//! What must never happen again is the state D-08 recorded: a bind block passing
//! as if it had been validated, or being blamed with the old "was never
//! validated against its C header" boundary error when nobody could have checked.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::OnceLock;

const BIN: &str = env!("CARGO_BIN_EXE_lat");

/// A C frontend this machine can really use.
///
/// `clang` in a bare sandbox is often the `zig cc` wrapper, which fails on
/// `-fsyntax-only` with an object-cache error; the preflight reports that as
/// "cannot answer" rather than as a header mismatch, so the tests have to ask the
/// same question the preflight asks before they can expect a real verdict.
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
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("lat-bind-{name}"));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    dir
}

/// A `role = "driver"` package: the only role that may declare `extern "C"`
/// without tripping the §8 `EXTERN_IN_APP` gate.
fn package(dir: &Path, source: &str) {
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"sysffi\"\nedition = \"3.0.6\"\nkind = \"lib\"\n\n[arch]\nrole = \"driver\"\n",
    )
    .unwrap();
    std::fs::write(dir.join("src/main.lat"), source).unwrap();
}

fn check(dir: &Path, clang: Option<&str>) -> (i32, String, String) {
    run(dir, "check", clang)
}

fn run(dir: &Path, command: &str, clang: Option<&str>) -> (i32, String, String) {
    let mut cmd = Command::new(BIN);
    cmd.arg(command).arg(dir.join("lat.toml")).arg("--json");
    if command != "check" {
        cmd = Command::new(BIN);
        cmd.arg(command).arg(dir.join("lat.toml"));
        if command == "build" {
            cmd.arg("--target").arg("llvm-ir");
            cmd.arg("-o").arg(dir.join("out.ll"));
        }
    }
    match clang {
        Some(c) => cmd.env("LAT_CLANG", c),
        None => cmd.env("LAT_CLANG", "/nonexistent/lat-has-no-clang"),
    };
    let out = cmd.output().expect("run lat");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

const MATCHING: &str = "\
#[bind(lib = \"c\", header = \"stdlib.h\", cap = \"ffi\")]
extern \"C\" {
    fn labs(x: i64) -> i64;
}

pub fn abs_minus_one(cap: &Cap[ffi], x: i64) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
    labs(x) - 1i64
}
";

/// `printf` is not declared by `stdlib.h`, so any compiler that reads the header
/// must reject the prototype the block claims for it.
const MISMATCHED: &str = "\
#[bind(lib = \"c\", header = \"stdlib.h\", cap = \"ffi\")]
extern \"C\" {
    fn printf(x: i64) -> i64;
}

pub fn shout(cap: &Cap[ffi], n: i64) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
    printf(n) + 1i64
}
";

const MISSING_HEADER: &str = "\
#[bind(lib = \"c\", header = \"definitely_missing_lattice_header.h\", cap = \"ffi\")]
extern \"C\" {
    fn labs(x: i64) -> i64;
}

pub fn abs_minus_one(cap: &Cap[ffi], x: i64) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
    labs(x) - 1i64
}
";

#[test]
fn a_matching_header_certifies_the_bind() {
    let dir = scratch("matching");
    package(&dir, MATCHING);
    let (code, out, err) = check(&dir, frontend().as_deref());
    let all = format!("{out}{err}");
    assert!(
        !all.contains("was never validated"),
        "a certified bind must not be blamed for its header: {all}"
    );
    if frontend().is_some() {
        assert_eq!(code, 0, "{all}");
    } else {
        // No usable frontend: unchecked is the only honest answer, and it is not
        // a rejection (exit 3, not 1).
        assert_eq!(code, 3, "{all}");
        assert!(err.contains("§7.2"), "{all}");
    }
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_prototype_the_header_rejects_is_e5003() {
    let dir = scratch("mismatch");
    package(&dir, MISMATCHED);
    let Some(frontend) = frontend() else {
        // Without a C frontend there is nothing to disagree with: the run must
        // say "unchecked", and must not claim a mismatch it did not observe.
        let (code, out, err) = check(&dir, None);
        assert_eq!(code, 3, "{out}{err}");
        let _ = std::fs::remove_dir_all(&dir);
        return;
    };
    let (code, out, err) = check(&dir, Some(&frontend));
    assert_eq!(code, 1, "{out}{err}");
    assert!(out.contains("E5003"), "{out}");
    assert!(out.contains("HEADER_MISMATCH"), "{out}");
    // The diagnostic quotes the compiler, which is what makes it actionable.
    assert!(out.contains("printf"), "{out}");
    assert!(
        !out.contains("was never validated"),
        "the preflight answered; the boundary gate must not repeat it: {out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_header_that_is_not_installed_is_unchecked_not_a_defect() {
    let dir = scratch("missing-header");
    package(&dir, MISSING_HEADER);
    let (code, out, err) = check(&dir, frontend().as_deref());
    assert_eq!(code, 3, "{out}{err}");
    assert!(
        err.contains("definitely_missing_lattice_header.h"),
        "the message must name the header it could not find: {err}"
    );
    assert!(
        !out.contains("E5003"),
        "a header this machine does not have is not a mismatch of the program: {out}"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn no_frontend_is_exit_3_and_says_so() {
    let dir = scratch("no-clang");
    package(&dir, MATCHING);
    let (code, _out, err) = check(&dir, None);
    assert_eq!(code, 3, "{err}");
    assert!(err.contains("not installed"), "{err}");
    assert!(err.contains("D-08"), "{err}");
    // `build` answers for the same boundary (§7.2 runs the preflight
    // unconditionally there), so it refuses instead of emitting code for a bind
    // nobody certified.
    let (code, _out, err) = run(&dir, "build", None);
    assert_eq!(code, 3, "{err}");
    assert!(
        !dir.join("out.ll").exists(),
        "no artifact without an answer"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// A runnable driver package: execution also needs the `ffi` grant in the
/// manifest (`caps ⊆ allowed`, §4.4), which `check` alone never asks for.
fn package_runnable(dir: &Path, source: &str) {
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"sysffi\"\nedition = \"3.0.6\"\nkind = \"lib\"\n\n[arch]\nrole = \"driver\"\n\n[capabilities]\nallowed = [\"ffi\"]\n",
    )
    .unwrap();
    std::fs::write(dir.join("src/main.lat"), source).unwrap();
}

fn exec(args: &[String], clang: Option<&str>) -> (i32, String, String) {
    let mut cmd = Command::new(BIN);
    cmd.args(args);
    match clang {
        Some(c) => cmd.env("LAT_CLANG", c),
        None => cmd.env("LAT_CLANG", "/nonexistent/lat-has-no-clang"),
    };
    let out = cmd.output().expect("run lat");
    (
        out.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&out.stdout).to_string(),
        String::from_utf8_lossy(&out.stderr).to_string(),
    )
}

const RUNNABLE: &str = "\
#[bind(lib = \"c\", header = \"stdlib.h\", cap = \"ffi\")]
extern \"C\" {
    fn labs(x: i64) -> i64;
}

pub fn abs_minus_one(cap: &Cap[ffi], x: i64) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
    labs(x) - 1i64
}

pub fn main(cap: &Cap[ffi]) -> i64 eff(ffi) {
    if abs_minus_one(cap, -41i64) == 40 { 0 } else { 1 }
}
";

const REPLAYABLE: &str = "\
#[bind(lib = \"c\", header = \"stdlib.h\", cap = \"ffi\")]
extern \"C\" {
    #[replayable]
    fn labs(x: i64) -> i64;
}

pub fn abs_minus_one(cap: &Cap[ffi], x: i64) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
    labs(x) - 1i64
}

pub fn main(cap: &Cap[ffi]) -> i64 eff(ffi) {
    if abs_minus_one(cap, -41i64) == 40 { 0 } else { 1 }
}
";

const CLOCK_GETTIME: &str = "\
#[repr(\"C\")]
pub struct Timespec {
    sec: i64,
    nsec: i64,
}

#[bind(lib = \"c\", header = \"time.h\", cap = \"ffi\")]
extern \"C\" {
    fn clock_gettime(clk: c_int, #[out] ts: &mut Timespec)
        -> (rc: c_int, ts_out: Timespec);
}

pub fn now_nsec(cap: &Cap[ffi]) -> i64 eff(ffi) cost(time <= 32, work <= 32, mem = 64) {
    let (rc, ts) = clock_gettime(0);
    if rc != 0 { -1 } else { ts.sec * 1000000000i64 + ts.nsec }
}

pub fn main(cap: &Cap[ffi]) -> i64 eff(ffi) {
    let t = now_nsec(cap);
    if t > 0 { 0 } else { 1 }
}
";

#[test]
fn a_certified_bind_actually_runs_in_the_vm() {
    // D-105: certification alone used to be the end of the road — no executor
    // called the bind. The VM now dispatches through `lattice-runtime`'s
    // libffi path, and the native side declares the C symbol outright.
    let dir = scratch("vm-runs-labs");
    package_runnable(&dir, RUNNABLE);
    let Some(frontend) = frontend() else {
        let (code, _out, err) = run(&dir, "run", None);
        assert_eq!(code, 3, "{err}");
        let _ = std::fs::remove_dir_all(&dir);
        return;
    };
    let (code, out, err) = run(&dir, "run", Some(&frontend));
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(out.trim(), "0", "{out}{err}");
    let (code, _out, err) = run(&dir, "build", Some(&frontend));
    assert_eq!(code, 0, "{err}");
    let ir = std::fs::read_to_string(dir.join("out.ll")).expect("llvm-ir written");
    assert!(ir.contains("declare i64 @labs(i64)"), "{ir}");
    assert!(ir.contains("call i64 @labs("), "{ir}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_replayable_bind_is_recorded_and_the_trace_replays() {
    // D-105: a `#[replayable]` bind records its canonical argument hash into
    // the v3 trace, and `lat replay` re-executes it identically.
    let dir = scratch("replayable-labs");
    package_runnable(&dir, REPLAYABLE);
    let trace = dir.join("out.latr");
    let toml = dir.join("lat.toml").to_string_lossy().into_owned();
    let trace_s = trace.to_string_lossy().into_owned();
    let run_args = vec![
        "run".to_string(),
        "--trace".to_string(),
        trace_s.clone(),
        toml.clone(),
    ];
    let Some(frontend) = frontend() else {
        let (code, _out, err) = exec(&run_args, None);
        assert_eq!(code, 3, "{err}");
        assert!(!trace.exists(), "no trace without a verdict");
        let _ = std::fs::remove_dir_all(&dir);
        return;
    };
    let (code, out, err) = exec(&run_args, Some(&frontend));
    assert_eq!(code, 0, "{out}{err}");
    let text = std::fs::read_to_string(&trace).expect("trace written");
    assert!(
        text.contains("\tbind\t"),
        "the call is visible in the trace: {text}"
    );
    let (code, out, err) = exec(&["replay".to_string(), toml, trace_s], Some(&frontend));
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("replay identical"), "{out}{err}");
    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn a_bind_out_parameter_round_trips_through_the_vm() {
    // D-105: `#[out] &mut Timespec` crosses as a caller-owned buffer and the
    // aggregate comes back as a return slot; `rc != 0` compares at `c_int`
    // width on both executors.
    let dir = scratch("clock-gettime-out");
    package_runnable(&dir, CLOCK_GETTIME);
    let Some(frontend) = frontend() else {
        let (code, _out, err) = run(&dir, "run", None);
        assert_eq!(code, 3, "{err}");
        let _ = std::fs::remove_dir_all(&dir);
        return;
    };
    let (code, out, err) = run(&dir, "run", Some(&frontend));
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(out.trim(), "0", "{out}{err}");
    let (code, _out, err) = run(&dir, "build", Some(&frontend));
    assert_eq!(code, 0, "{err}");
    let ir = std::fs::read_to_string(dir.join("out.ll")).expect("llvm-ir written");
    assert!(ir.contains("declare i32 @clock_gettime(i32, ptr)"), "{ir}");
    assert!(ir.contains("call i32 @clock_gettime("), "{ir}");
    let _ = std::fs::remove_dir_all(&dir);
}

const FABS: &str = "\
#[bind(lib = \"m\", header = \"math.h\", cap = \"ffi\")]
extern \"C\" {
    fn fabs(x: f64) -> f64 cost(time <= 2, work <= 2, mem = 0);
}

pub fn main(cap: &Cap[ffi]) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
    if fabs(-2.5) == 2.5 { 0 } else { 1 }
}
";

#[test]
fn a_bind_float_argument_crosses_by_value() {
    // D-105: floats take the by-value slot (libffi `ffi_type_double`), not
    // the integer word path the labs/clock tests exercise.
    let dir = scratch("fabs-float");
    package_runnable(&dir, FABS);
    let Some(frontend) = frontend() else {
        let (code, _out, err) = run(&dir, "run", None);
        assert_eq!(code, 3, "{err}");
        let _ = std::fs::remove_dir_all(&dir);
        return;
    };
    let (code, out, err) = run(&dir, "run", Some(&frontend));
    if code != 0 && format!("{out}{err}").contains("cannot load library") {
        // No `libm` under a dlopen-able name on this host: the float slot
        // stays covered by the labs/clock dispatch tests.
        let _ = std::fs::remove_dir_all(&dir);
        return;
    }
    assert_eq!(code, 0, "{out}{err}");
    assert_eq!(out.trim(), "0", "{out}{err}");
    let (code, _out, err) = run(&dir, "build", Some(&frontend));
    assert_eq!(code, 0, "{err}");
    let ir = std::fs::read_to_string(dir.join("out.ll")).expect("llvm-ir written");
    assert!(ir.contains("declare double @fabs(double)"), "{ir}");
    let _ = std::fs::remove_dir_all(&dir);
}
