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
    let manifest = dir.join("lat.toml");
    let manifest = manifest.to_str().unwrap();
    let out_ll = dir.join("out.ll");
    let out_ll = out_ll.to_str().unwrap();
    let clang = clang.unwrap_or("/nonexistent/lat-has-no-clang");
    let out = lattice_tool::driver::with_driver(BIN, |d| {
        if command == "check" {
            d.run(
                &[command, manifest, "--json"],
                &[("LAT_CLANG", clang)],
                None,
            )
            .into_output()
        } else if command == "build" {
            d.run(
                &[command, manifest, "--target", "llvm-ir", "-o", out_ll],
                &[("LAT_CLANG", clang)],
                None,
            )
            .into_output()
        } else {
            d.run(&[command, manifest], &[("LAT_CLANG", clang)], None)
                .into_output()
        }
    });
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

pub fn abs_minus_one(x: i64, cap: &Cap[ffi]) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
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

pub fn shout(n: i64, cap: &Cap[ffi]) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
    printf(n) + 1i64
}
";

const MISSING_HEADER: &str = "\
#[bind(lib = \"c\", header = \"definitely_missing_lattice_header.h\", cap = \"ffi\")]
extern \"C\" {
    fn labs(x: i64) -> i64;
}

pub fn abs_minus_one(x: i64, cap: &Cap[ffi]) -> i64 eff(ffi) cost(time <= 8, work <= 8, mem = 0) {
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
