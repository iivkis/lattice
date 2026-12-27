//! §16 suite 31 — grammar/config, measured.
//!
//! The suite's own definition is a list, so the table below is that list:
//! parser decision points §3.1 (a)–(c), soft keywords as names, `#[cfg]`
//! cross-target, the `lat.toml`/`lat.lock` multi-file build and `#[test]` runs.
//! Each row is a fixture in `corpus/suite31/` with the verdict it must produce;
//! rows with an expected refusal or partial package state assert that boundary,
//! so the row flips when the corresponding behaviour lands.
//!
//! What the suite does **not** claim: that the whole parser is LL(1)-conformant
//! (only the three named decision points), or that package git/vendor/MVS
//! resolution is complete (the rest of D-06/D-39).

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    Command::new(BIN).args(args).output().expect("run lat")
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn corpus() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../corpus")
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from("../../corpus"))
}

/// One row: fixture, extra arguments, exit code, and a substring the output must
/// contain (empty when silence is the point).
struct Row {
    file: &'static str,
    args: &'static [&'static str],
    exit: i32,
    want: &'static str,
    why: &'static str,
}

#[test]
fn the_suite_31_table_holds() {
    let rows = [
        // §3.1 (a) — block items.
        Row {
            file: "a_if_value_stmt.lat",
            args: &[],
            exit: 1,
            want: "E2001/VALUE_STMT",
            why: "a block-like statement without `;` must have type `()` or `!`",
        },
        Row {
            file: "a_if_unit_stmt.lat",
            args: &[],
            exit: 0,
            want: "",
            why: "the same shape with a unit body is legal",
        },
        Row {
            file: "a_no_semi.lat",
            args: &[],
            exit: 1,
            want: "E1002",
            why: "a non-block expression without `;` or `}` is E1002",
        },
        Row {
            file: "a_block_tail.lat",
            args: &[],
            exit: 0,
            want: "",
            why: "a block in value position keeps its tail",
        },
        // §3.1 (b) — generic arguments by declared kind.
        Row {
            file: "b_generic_args.lat",
            args: &[],
            exit: 0,
            want: "",
            why: "`Arr[T, n]` type/const arguments and `a[i]` index argument",
        },
        // §3.1 (c) — macro invocations.
        Row {
            file: "c_macro_item.lat",
            args: &[],
            exit: 0,
            want: "",
            why: "an item-level invocation expands",
        },
        Row {
            file: "c_macro_expr.lat",
            args: &[],
            exit: 1,
            want: "E1003/UNEXPANDED",
            why: "an expression-level invocation is recognised but not expanded (D-25)",
        },
        // §2.1 — soft keywords as ordinary names.
        Row {
            file: "soft_keywords.lat",
            args: &[],
            exit: 0,
            want: "",
            why: "all eighteen soft keywords as functions, parameters and `let` names",
        },
        // §3.2 — `#[cfg]`.
        Row {
            file: "cfg_expr.lat",
            args: &[],
            exit: 0,
            want: "",
            why: "`!` > `&&` > `||`, parentheses, comma sugar",
        },
        Row {
            file: "cfg_unknown_fact.lat",
            args: &[],
            exit: 1,
            want: "E1005/CFG_UNKNOWN_FACT",
            why: "an unknown fact is never silently false",
        },
        Row {
            file: "cfg_target.lat",
            args: &["--triple", "x86_64-unknown-linux-gnu"],
            exit: 0,
            want: "",
            why: "the linux definitions are selected",
        },
        Row {
            file: "cfg_target.lat",
            args: &["--triple", "x86_64-pc-windows-msvc"],
            exit: 0,
            want: "",
            why: "the windows definitions are selected",
        },
        Row {
            file: "cfg_dead_root.lat",
            args: &["--triple", "x86_64-unknown-linux-gnu"],
            exit: 0,
            want: "",
            why: "a cfg-disabled item is not a dead-code root (§8)",
        },
        Row {
            file: "cfg_dead_root.lat",
            args: &["--triple", "x86_64-pc-windows-msvc"],
            exit: 1,
            want: "E7001/DEAD_DECL",
            why: "…and is an ordinary unreachable private function when enabled",
        },
    ];
    let dir = corpus().join("suite31");
    let mut bad = Vec::new();
    for r in rows {
        let p = dir.join(r.file);
        let mut args = vec!["check", p.to_str().unwrap()];
        args.extend_from_slice(r.args);
        let o = lat(&args);
        let text = stdout(&o);
        let code = o.status.code().unwrap_or(-1);
        if code != r.exit {
            bad.push(format!(
                "{} {:?}: expected exit {}, got {code} ({})\n{text}",
                r.file, r.args, r.exit, r.why
            ));
        } else if !r.want.is_empty() && !text.contains(r.want) {
            bad.push(format!(
                "{} {:?}: expected `{}` ({})\n{text}",
                r.file, r.args, r.want, r.why
            ));
        }
    }
    assert!(
        bad.is_empty(),
        "suite 31's table is out of date (corpus/suite31/README.md):\n{}",
        bad.join("\n")
    );
}

/// `#[test]` functions are run by `lat test`, and a failing one fails the
/// command — otherwise "the suite runs" would mean "the binary exits 0".
#[test]
fn test_attributes_are_run_and_can_fail() {
    let p = corpus().join("suite31/test_attr.lat");
    let o = lat(&["test", p.to_str().unwrap()]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(1), "{text}");
    assert!(text.contains("t_add") && text.contains("ok"), "{text}");
    assert!(
        text.contains("t_wrong") && text.contains("FAILED"),
        "{text}"
    );
    assert!(text.contains("1 passed, 1 failed"), "{text}");
}

/// The multi-file half of suite 31 distinguishes implemented file modules from
/// incomplete package resolution. A path dependency without a lock is rejected
/// loudly with `LOCK_STALE`; without that dependency, `mod x;` resolves and the
/// package checks instead of silently becoming an empty module.
#[test]
fn file_modules_and_package_boundaries_are_checked() {
    let dir = lattice_tool::scratch::base().join(format!("lat-suite31-pkg-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"pkg\"\nedition = \"3.0.6\"\nkind = \"lib\"\nentry = \"src/main.lat\"\n\n[dependencies]\nhelper = { path = \"helper\" }\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/main.lat"),
        "mod helper;\n\npub fn main() -> u64\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  helper::value() + 1\n}\n",
    )
    .unwrap();
    std::fs::write(
        dir.join("src/helper.lat"),
        "pub fn value() -> u64\n  eff() cost(time <= 4, work <= 4, mem = 0)\n{\n  1\n}\n",
    )
    .unwrap();

    let manifest = dir.join("lat.toml");
    let o = lat(&["check", manifest.to_str().unwrap()]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(1), "{text}");
    // §1.3.12 order: manifest → lock → resolution. A path dependency with no
    // lat.lock is stopped by the lock stage before any module is read, so the
    // answer is LOCK_STALE and MODULE_FILE must not appear at all. This is the
    // stricter form of the earlier `LOCK_STALE`-or-nothing check: it proves the
    // stage order, not merely that some error was printed.
    assert!(text.contains("LOCK_STALE"), "{text}");
    assert!(!text.contains("MODULE_FILE"), "{text}");

    // Without the path dependency, `mod helper;` resolves to `src/helper.lat`
    // (§3.2) and the package checks.
    std::fs::write(
        dir.join("lat.toml"),
        "[package]\nname = \"pkg\"\nedition = \"3.0.6\"\nkind = \"lib\"\nentry = \"src/main.lat\"\n",
    )
    .unwrap();
    let o = lat(&["check", manifest.to_str().unwrap()]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(0), "{text}");
    assert!(!text.contains("MODULE_FILE"), "{text}");

    // A `mod` with no module file is `MODULE_FILE_NOT_FOUND` (§3.2).
    std::fs::write(
        dir.join("src/main.lat"),
        "mod absent;\n\npub fn main() -> u64\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  1\n}\n",
    )
    .unwrap();
    let o = lat(&["check", manifest.to_str().unwrap()]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(1), "{text}");
    assert!(text.contains("MODULE_FILE_NOT_FOUND"), "{text}");
    std::fs::write(
        dir.join("src/main.lat"),
        "mod helper;\n\npub fn main() -> u64\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  helper::value() + 1\n}\n",
    )
    .unwrap();

    // An *inline* module is a single-file construct and does work.
    let inline = dir.join("src/inline.lat");
    std::fs::write(
        &inline,
        "mod helper {\n  pub fn value() -> u64\n    eff() cost(time <= 4, work <= 4, mem = 0)\n  {\n    1\n  }\n}\n\npub fn main() -> u64\n  eff() cost(time <= 8, work <= 8, mem = 0)\n{\n  helper::value() + 1\n}\n",
    )
    .unwrap();
    let o = lat(&["check", inline.to_str().unwrap()]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let _ = std::fs::remove_dir_all(&dir);
}
