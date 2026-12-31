//! A builtin container's method set is closed, and a name outside it is a
//! diagnostic — not a call to a symbol no backend defines.
//!
//! Before this test, `v.nonsense()` on `Vec[u64]` passed `lat check` in silence:
//! the receiver was a builtin head, the earlier `E1004` guard covered only
//! nominal and scalar receivers, and the fallback arm emitted
//! `Builtin("Vec::nonsense")` typed `?`. `u64::nonsense` was already refused, so
//! the hole was exactly the builtin vocabulary — the place where a typo is
//! cheapest to make and the hardest to see.
//!
//! The positive controls matter as much as the negatives: a guard that refuses
//! real methods (`String::push_str` resolves through the stdlib impl,
//! `StringBuf::from_str` through the associated-constructor path, `Vec::push`
//! through `lower_vec_method`) would be a worse bug than the silence.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(sub: &str, name: &str, src: &str) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-unknown-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    Command::new(BIN)
        .args([sub, p.to_str().unwrap()])
        .output()
        .expect("run lat")
}

fn text(o: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    )
}

/// A program per receiver kind. Each one is separate: two identical skeletons in
/// one file are `E7006/CLONE`, and a shape collision would hide the method error.
const CASES: &[(&str, &str, &str)] = &[
    (
        "vec",
        "vec",
        "pub fn f() -> u64 eff() cost(time <= 4, work <= 4, mem <= 8) {\n\
         \x20 let mut v: own Vec[u64] = Vec::new();\n\
         \x20 v.nonsense(1u64);\n\
         \x20 v.free();\n\
         \x20 0u64\n\
         }\n",
    ),
    (
        "deque",
        "deque",
        "pub fn f() -> u64 eff() cost(time <= 4, work <= 4, mem <= 8) {\n\
         \x20 let mut q: own VecDeque[u64] = VecDeque::new();\n\
         \x20 q.nonsense();\n\
         \x20 q.free();\n\
         \x20 0u64\n\
         }\n",
    ),
    (
        "string",
        "string",
        "pub fn f() -> u64 eff() cost(time <= 4, work <= 4, mem <= 8) {\n\
         \x20 let s: own String = String::new();\n\
         \x20 s.nonsense();\n\
         \x20 s.free();\n\
         \x20 0u64\n\
         }\n",
    ),
    (
        "stringbuf",
        "stringbuf",
        "pub fn f() -> u64 eff() cost(time <= 4, work <= 4, mem = 0) {\n\
         \x20 let b: own StringBuf[8] = StringBuf::new();\n\
         \x20 b.nonsense();\n\
         \x20 b.free();\n\
         \x20 0u64\n\
         }\n",
    ),
    (
        "bytebuf",
        "bytebuf",
        "pub fn f() -> u64 eff() cost(time <= 4, work <= 4, mem = 0) {\n\
         \x20 let b: own ByteBuf[8] = ByteBuf::new();\n\
         \x20 b.nonsense();\n\
         \x20 b.free();\n\
         \x20 0u64\n\
         }\n",
    ),
    (
        "box",
        "boxed",
        "pub fn f() -> u64 eff() cost(time <= 4, work <= 4, mem <= 8) {\n\
         \x20 let x: own Box[u64] = Box::new(1u64);\n\
         \x20 x.nonsense();\n\
         \x20 x.free();\n\
         \x20 0u64\n\
         }\n",
    ),
    (
        "arr",
        "arr",
        "pub fn f(a: &Arr[u64, 4]) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {\n\
         \x20 a.nonsense();\n\
         \x20 0u64\n\
         }\n",
    ),
    (
        "slice",
        "slice",
        "pub fn f(s: &Slice[u64]) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {\n\
         \x20 s.nonsense();\n\
         \x20 0u64\n\
         }\n",
    ),
    (
        "bytes",
        "bytes",
        "pub fn f(b: &Bytes) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {\n\
         \x20 b.nonsense();\n\
         \x20 0u64\n\
         }\n",
    ),
];

#[test]
fn an_unknown_builtin_method_is_refused_by_name() {
    for (label, file, src) in CASES {
        let out = run("check", file, src);
        let t = text(&out);
        assert!(
            !out.status.success(),
            "`{label}`: an unknown method was accepted (rc=0): {t}"
        );
        assert!(
            t.contains("E1004/UNKNOWN_NAME"),
            "`{label}`: expected E1004/UNKNOWN_NAME, got: {t}"
        );
        assert!(
            t.contains("::nonsense"),
            "`{label}`: the diagnostic must name the method the user wrote: {t}"
        );
    }
}

/// The vocabulary the guard is supposed to leave alone. Each of these resolves
/// through a different path (stdlib impl, associated constructor, the
/// `lower_vec_method`/`lower_buffer_method` planners), so the set covers all of
/// them rather than one.
const POSITIVE: &str = "pub fn vec_ok() -> u64 eff() cost(time <= 8, work <= 8, mem <= 8) {\n\
                        \x20 let mut v: own Vec[u64] = Vec::new();\n\
                        \x20 v.push(1u64);\n\
                        \x20 let n = v.len();\n\
                        \x20 v.free();\n\
                        \x20 n\n\
                        }\n\
                        pub fn str_ok() -> u64 eff() cost(time <= 4, work <= 4, mem <= 8) {\n\
                        \x20 let mut s: own String = String::new();\n\
                        \x20 s.push_str(\"ab\");\n\
                        \x20 let n = s.len();\n\
                        \x20 s.free();\n\
                        \x20 n\n\
                        }\n\
                        pub fn buf_ok() -> u64 eff() cost(time <= 16, work <= 16, mem = 0) {\n\
                        \x20 let r: Result[own StringBuf[8], u64] = StringBuf::from_str(\"ab\");\n\
                        \x20 match r {\n\
                        \x20   Ok(b) => { let n = b.len(); b.free(); n }\n\
                        \x20   Err(_) => 0u64,\n\
                        \x20 }\n\
                        }\n\
                        pub fn arr_ok(a: &Arr[u64, 4]) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) {\n\
                        \x20 a.len()\n\
                        }\n";

#[test]
fn the_real_vocabulary_still_checks() {
    let out = run("check", "positive", POSITIVE);
    assert!(
        out.status.success(),
        "a real builtin method was refused: {}",
        text(&out)
    );
}

/// The same vocabulary, in a program with a `main` — `lat run` needs an entry
/// point, and `E7004/VACUOUS_WRAPPER` refuses a `main` that only forwards to a
/// helper, so the control does the work itself.
const RUNTIME: &str = "pub fn main() -> u64 eff() cost(time <= 16, work <= 16, mem <= 16) {\n\
                       \x20 let mut v: own Vec[u64] = Vec::new();\n\
                       \x20 v.push(2u64);\n\
                       \x20 v.push(3u64);\n\
                       \x20 let n = v.len();\n\
                       \x20 v.free();\n\
                       \x20 let mut s: own String = String::new();\n\
                       \x20 s.push_str(\"ab\");\n\
                       \x20 let m = s.len();\n\
                       \x20 s.free();\n\
                       \x20 n + m\n\
                       }\n";

#[test]
fn the_positive_control_also_runs() {
    // Checking clean is not the same as executing: the point of 1.1 is that a
    // name the compiler accepts must exist at run time too.
    let out = run("run", "positive-run", RUNTIME);
    assert!(
        out.status.success(),
        "the control did not run: {}",
        text(&out)
    );
    assert!(
        text(&out).trim().ends_with('4'),
        "expected `4` (two elements plus two bytes): {}",
        text(&out)
    );
}
