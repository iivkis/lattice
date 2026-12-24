//! §16 suites 1–4 — ownership and types, measured on live fixtures.
//!
//! The suite asks for four things: §14.1's swap with *zero runtime bounds
//! checks* (an IR/`nm` audit, not an assertion), the double-consume/leak/borrow
//! negatives (`E3001`–`E3003`), derived linearity including recovery-on-error
//! `Result` (§14.5), and the closure capture matrix (`Fn`/`FnMut`/`FnOnce`,
//! move-vs-borrow, a forged `CaptureCert` rejected).
//!
//! The table below is that list. Two rows are honest negatives rather than
//! passes: the leak of an unconsumed `own` binding is **not** diagnosed (D-27),
//! and the emitted IR for an array index does not compile (D-28), so the
//! bounds-check claim is pinned as "no guard is emitted, and the IR that would
//! have carried the proof is invalid" — it becomes a claim the day D-28 closes.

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
            file: "borrow_escape.lat",
            exit: 1,
            want: "E3001/DOUBLE_CONSUME",
            why: "a borrow used after its owner was consumed — reported as a \
                  consume, not as E3002/borrow (recorded, see README)",
        },
        // Closure capture matrix (§4.5).
        Row {
            file: "capture_fn.lat",
            exit: 0,
            want: "",
            why: "a read-only capture called twice is `Fn`",
        },
        Row {
            file: "capture_move.lat",
            exit: 0,
            want: "",
            why: "`move` capture by value, called twice",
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

/// §16 suites 1–4 also ask for the leak negative (`E3003`). One leak is
/// diagnosed (an assignment over a live binding); the other — an `own` binding
/// that is simply never consumed — is not, and §4.2 forbids both alike. The row
/// is pinned as today's behaviour so it flips the day the checker learns it.
#[test]
fn an_unconsumed_own_binding_is_not_diagnosed_yet() {
    let p = corpus().join("suite1_4/leak_unused.lat");
    let o = lat(&["check", p.to_str().unwrap()]);
    let text = stdout(&o);
    assert_eq!(
        o.status.code(),
        Some(0),
        "D-27 is fixed: `leak_unused.lat` is now diagnosed. Move the row into \
         the table above as `E3003/LEAK` and drop this test.\n{text}"
    );
}

/// §16 suites 1–4: "§14.1 swap (0 runtime bounds checks: `nm`/IR audit)".
///
/// The audit is the assertion: a bounds check would be an `icmp` against the
/// length followed by a branch to a trap. `safe_swap`'s body has neither. The
/// second half of the test records D-28: the IR that carries this proof does not
/// compile, because an array argument is used as an index and `Fin` parameters
/// vanish from the signature — so the claim today is "no guard is emitted", not
/// "the guarded program runs".
#[test]
fn the_swap_emits_no_bounds_guard_and_its_indices_are_parameters() {
    let dir = corpus().join("suite1_4");
    let p = dir.join("swap.lat");
    let out = std::env::temp_dir().join(format!("lat-suite14-swap-{}.ll", std::process::id()));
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

    // The module is still not valid, and this test says so instead of pretending
    // otherwise: `arr.set` reaches the backend as a call whose aggregate
    // argument is typed `i64` while the value is a `ptr`, and whose result is
    // `i64` while the function returns `ptr`. LIR calls carry no types (D-30).
    assert!(
        body.contains("@lat_Arr__set(i64 %v0"),
        "D-30 may be fixed: check whether `lat build --target llvm` now succeeds \
         for corpus/suite1_4/swap.lat and update corpus/suite1_4/README.md.\n{body}"
    );
}
