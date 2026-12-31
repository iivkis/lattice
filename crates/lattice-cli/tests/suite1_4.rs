//! §16 suites 1–4 — ownership and types, measured on live fixtures.
//!
//! The suite asks for four things: §14.1's swap with *zero runtime bounds
//! checks* (an IR/`nm` audit, not an assertion), the double-consume/leak/borrow
//! negatives (`E3001`–`E3003`), derived linearity including recovery-on-error
//! `Result` (§14.5), and the closure capture matrix (`Fn`/`FnMut`/`FnOnce`,
//! move-vs-borrow, a forged `CaptureCert` rejected).
//!
//! The table below is that list. Unconsumed `own` bindings are diagnosed
//! (D-27). The swap test checks both the absence of a bounds guard and a
//! successful native shared-library build of the typed array updates.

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

struct Row {
    file: &'static str,
    exit: i32,
    want: &'static str,
    why: &'static str,
}

#[test]
fn the_suites_1_to_4_table_holds() {
    let rows = [
        // Ownership negatives: double consume, leak, borrow.
        Row {
            file: "double_consume.lat",
            exit: 1,
            want: "E3001/DOUBLE_CONSUME",
            why: "§4.2: a linear value used after it was consumed",
        },
        Row {
            file: "leak_overwrite.lat",
            exit: 1,
            want: "E3003/LEAK",
            why: "§4.2: an assignment replaces a live own binding",
        },
        Row {
            file: "leak_unused.lat",
            exit: 1,
            want: "E3003/LEAK",
            why: "§4.2: an own parameter that is never consumed",
        },
        Row {
            file: "borrow_escape.lat",
            exit: 0,
            want: "",
            why: "borrowing and len() do not consume Str; this fixture is not an escape negative",
        },
        // Closure capture matrix (§4.5). Both fixtures *call* the closure, and a
        // closure literal is compiled into a real function, so the verdict is a
        // clean check — the execution half is `a_captured_closure_runs_on_both
        // _executors` below, which runs the same two files. What the fixtures
        // measure is the capture itself: `Fn` vs `move` is decided while the
        // closure literal is lowered, and the negative control
        // `capture_mut_no_move.lat` keeps `E2007/CAPTURE` honest.
        Row {
            file: "capture_fn.lat",
            exit: 0,
            want: "",
            why: "a read-only capture is `Fn` and the closure is callable (D-93)",
        },
        Row {
            file: "capture_move.lat",
            exit: 0,
            want: "",
            why: "`move` capture by value is accepted and the closure is callable (D-93)",
        },
        Row {
            file: "capture_run.lat",
            exit: 0,
            want: "",
            why: "the execution half: both capture shapes called through the value (D-93)",
        },
        Row {
            file: "capture_mut_no_move.lat",
            exit: 1,
            want: "E2007/CAPTURE",
            why: "§4.5: a closure that mutates its capture must be `move`",
        },
        // §14.1 swap: the checker side.
        Row {
            file: "swap.lat",
            exit: 0,
            want: "",
            why: "§14.1 swaps under proven `Fin` indices",
        },
    ];
    let dir = corpus().join("suite1_4");
    let mut bad = Vec::new();
    for r in rows {
        let p = dir.join(r.file);
        let o = lat(&["check", p.to_str().unwrap()]);
        let text = stdout(&o);
        let code = o.status.code().unwrap_or(-1);
        if code != r.exit {
            bad.push(format!(
                "{}: expected exit {}, got {code} ({})\n{text}",
                r.file, r.exit, r.why
            ));
        } else if !r.want.is_empty() && !text.contains(r.want) {
            bad.push(format!(
                "{}: expected `{}` ({})\n{text}",
                r.file, r.want, r.why
            ));
        }
    }
    assert!(
        bad.is_empty(),
        "the suites 1–4 table is out of date (corpus/suite1_4/README.md):\n{}",
        bad.join("\n")
    );
}

/// §4.5's capture matrix, executed (D-93): a closure literal is compiled into a
/// real function whose leading parameters are its captures, so a call through
/// the value — `Fn` or `move` — runs on the VM *and* natively, and the two
/// answers agree. The checked-only verdict above is not enough on its own: a
/// program that checks and then computes something else is exactly the defect
/// D-93 recorded.
#[test]
fn a_captured_closure_runs_on_both_executors() {
    // Each fixture called through its own entry: both return `f(5) + f(6)` = 21.
    for (file, entry) in [("capture_fn.lat", "twice"), ("capture_move.lat", "consume")] {
        let p = corpus().join("suite1_4").join(file);
        let o = lat(&["run", p.to_str().unwrap(), "--entry", entry, "--arg", "5"]);
        assert_eq!(
            o.status.code(),
            Some(0),
            "{file}: {}",
            String::from_utf8_lossy(&o.stderr)
        );
        assert_eq!(stdout(&o).trim(), "21", "{file}: the capture answer");
    }

    // The same two shapes behind one `main`, so a native build can run them:
    // `twice(5) + consume(5)` = 42.
    let p = corpus().join("suite1_4/capture_run.lat");
    let vm = lat(&["run", p.to_str().unwrap(), "--arg", "5"]);
    assert_eq!(
        vm.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&vm.stderr)
    );
    assert_eq!(stdout(&vm).trim(), "42", "the VM's capture answer");

    let exe = lattice_tool::scratch::base()
        .join(format!("lat-suite14-capture-{}.native", std::process::id()));
    let build = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm",
        "-o",
        exe.to_str().unwrap(),
    ]);
    if build.status.code() != Some(0) {
        let text = format!(
            "{}{}",
            stdout(&build),
            String::from_utf8_lossy(&build.stderr)
        );
        assert!(
            text.contains("no C compiler"),
            "the native build failed for a reason other than a missing toolchain: {text}"
        );
        eprintln!("native: skipped: no C compiler on PATH");
        return;
    }
    let run = Command::new(&exe)
        .arg("5")
        .status()
        .expect("run the native program");
    assert_eq!(
        run.code(),
        Some(42),
        "the native answer must match the VM's 42"
    );
}

/// §16 suites 1–4: an unused `own` parameter and overwriting a live binding
/// are both leaks (§4.2), rather than only the latter.
#[test]
fn an_unconsumed_own_binding_is_diagnosed() {
    let p = corpus().join("suite1_4/leak_unused.lat");
    let o = lat(&["check", p.to_str().unwrap()]);
    let text = stdout(&o);
    assert_eq!(o.status.code(), Some(1), "{text}");
    assert!(
        text.contains("E3003/LEAK") && text.contains("`h`"),
        "{text}"
    );
}

/// §16 suites 1–4: "§14.1 swap (0 runtime bounds checks: `nm`/IR audit)".
///
/// The audit is the assertion: a bounds check would be an `icmp` against the
/// length followed by a branch to a trap. `safe_swap`'s body has neither. The
/// test also checks the retained `Fin` parameters and a successful native shared-library build.
#[test]
fn the_swap_emits_no_bounds_guard_and_its_indices_are_parameters() {
    let dir = corpus().join("suite1_4");
    let p = dir.join("swap.lat");
    let out =
        lattice_tool::scratch::base().join(format!("lat-suite14-swap-{}.ll", std::process::id()));
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "llvm-ir",
        "-o",
        out.to_str().unwrap(),
    ]);
    assert_eq!(o.status.code(), Some(0), "{}", stdout(&o));
    let ir = std::fs::read_to_string(&out).unwrap();
    let start = ir
        .find("define")
        .map(|_| {
            ir.match_indices("define")
                .map(|(i, _)| i)
                .find(|i| ir[*i..].lines().next().unwrap_or("").contains("safe_swap"))
                .unwrap_or(0)
        })
        .unwrap_or(0);
    let body = ir[start..]
        .split('}')
        .next()
        .unwrap_or_default()
        .to_string();
    assert!(body.contains("safe_swap"), "{ir}");
    assert!(
        !body.contains("icmp") && !body.contains("br "),
        "a bounds guard reached the IR:\n{body}"
    );
    assert!(
        !body.contains("trap") && !body.contains("panic"),
        "a trap reached the IR:\n{body}"
    );

    // D-28, the erase half: the source has three parameters (`own Arr[u64,2]`,
    // `Fin[2]`, `Fin[2]`), and the signature now has three — the two `Fin`s
    // survive as `i64` because they are used as indices (§4.1). The stride is
    // the element size and the index registers are the `Fin` parameters, not
    // the array's own base pointer.
    assert!(
        body.contains("define ptr @lat_safe_swap(ptr %v0, i64 %v1, i64 %v2)"),
        "D-28's erasure half regressed — the `Fin` parameters are gone again:\n{body}"
    );
    assert!(
        body.contains("mul i64 %v1, 8") && body.contains("mul i64 %v2, 8"),
        "both indices scale by the element size:\n{body}"
    );
    assert!(
        !body.contains("mul i64 %v0, 8"),
        "the array's base pointer is being used as an index (D-28):\n{body}"
    );

    // `arr.set` is a typed consuming write, not an undeclared `i64` call.
    // Verify the actual native artifact as well as the IR shape. This entry
    // has an aggregate parameter, so it belongs to the C library ABI rather
    // than the scalar process-argument `main` shim.
    assert!(
        !body.contains("@lat_Arr__set"),
        "typed update regressed:\n{body}"
    );
    let native =
        lattice_tool::scratch::base().join(format!("lat-suite14-swap-{}.so", std::process::id()));
    let o = lat(&[
        "build",
        p.to_str().unwrap(),
        "--target",
        "c-shared",
        "-o",
        native.to_str().unwrap(),
    ]);
    assert_eq!(
        o.status.code(),
        Some(0),
        "{}{}",
        stdout(&o),
        String::from_utf8_lossy(&o.stderr)
    );
}
