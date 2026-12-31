//! A suspension point is refused by `check`, not discovered by `run`.
//!
//! Before this test the two legs disagreed: `.await` erased to
//! `LirTerm::PollPending`, the machine answered `pending`, and the *runtime* was
//! the first thing to say no —
//!
//! ```text
//! $ lat check a.lat     # rc=0, no diagnostics
//! $ lat run a.lat
//! REJECT a.lat:1 [E3007/VM]: future.poll requires the runtime, which is not attached
//! ```
//!
//! — while a `stream fn` *call* was worse than a refusal: `stream fn s(x) ->
//! u64 { yield x }` called as `s(1) + 1` printed `1`, because the body stops at
//! the first `yield` and nothing resumes it (D-104).
//!
//! The boundary this test draws: the *declaration* of a `stream fn` stays legal
//! (it is what §14.9 and `corpus/min/cap_in_stream_state.lat` measure — a state
//! binding's capabilities), and so does creating an `async fn` future, because
//! an unpolled future is not a wrong answer. What is refused is the construct
//! that promises a value no leg can produce.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(sub: &str, name: &str, src: &str) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-suspend-{}", std::process::id()));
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

/// The reproduction from D-104, verbatim.
const AWAIT: &str = "async fn fetch() -> i64 { 41 }\n\
                     pub fn main() -> i64 { fetch().await + 1 }\n";

/// A `stream fn` that is *called*. `s(1) + 1` used to print `1`: the body stops
/// at `yield 1` and the caller receives a placeholder.
const STREAM_CALL: &str = "pub stream fn s(x: u64) -> u64\n\
                           \x20 eff() cost(time <= 2, work <= 2, mem = 0)\n\
                           {\n\
                           \x20 yield x;\n\
                           }\n\
                           pub fn main() -> u64 {\n\
                           \x20 let v = s(1);\n\
                           \x20 v + 1\n\
                           }\n";

#[test]
fn await_is_refused_by_the_frontend() {
    let out = run("check", "await", AWAIT);
    let t = text(&out);
    assert!(!out.status.success(), "`.await` was accepted: {t}");
    assert!(t.contains("E3007/SUSPEND_UNEXECUTED"), "got: {t}");
    assert!(
        t.contains("docs/WEB.md"),
        "the refusal must name the plan that closes it: {t}"
    );
}

#[test]
fn check_refuses_before_run_does() {
    // The same verdict from both legs, and the frontend one comes first.
    let check = text(&run("check", "await-run", AWAIT));
    let run = text(&run("run", "await-run2", AWAIT));
    assert!(
        check.contains("SUSPEND_UNEXECUTED"),
        "check did not refuse: {check}"
    );
    assert!(
        !run.contains("E3007/VM"),
        "`run` still reached the VM, which means `check` let it through: {run}"
    );
    assert!(run.contains("SUSPEND_UNEXECUTED"), "run said: {run}");
}

#[test]
fn calling_a_stream_fn_is_refused() {
    let out = run("check", "stream-call", STREAM_CALL);
    let t = text(&out);
    assert!(
        !out.status.success(),
        "a `stream fn` call was accepted: {t}"
    );
    assert!(t.contains("E3007/SUSPEND_UNEXECUTED"), "got: {t}");
    assert!(
        t.contains("stream fn"),
        "the refusal must say what the callee is: {t}"
    );
}

/// Declaration only — the shape §14.9 and `corpus/min/cap_in_stream_state.lat`
/// use. If this ever stops checking clean, a capability measurement was traded
/// for a rule that did not need it.
const STREAM_DECL: &str =
    "trait BotApi eff(net) cost(time <= 300000, work <= 300000, mem <= 65536) {\n\
                           \x20 fn send_text(&self, chat_id: i64, text: &str) -> bool;\n\
                           }\n\
                           pub stream fn step[Api: BotApi](chat_id: i64, is_start: bool) -> bool\n\
                           \x20 state(api: own Api, net_cap: &Cap[net])\n\
                           \x20 inv true\n\
                           \x20 eff(net) cost(time <= 500000, work <= 500000, mem <= 131072)\n\
                           {\n\
                           \x20 let sent = api.send_text(chat_id, \"hi\");\n\
                           \x20 yield sent && is_start;\n\
                           }\n";

#[test]
fn a_stream_declaration_still_checks() {
    let out = run("check", "stream-decl", STREAM_DECL);
    assert!(
        out.status.success(),
        "a `stream fn` declaration must stay checkable: {}",
        text(&out)
    );
}

#[test]
fn an_unpolled_future_is_not_a_wrong_answer() {
    // Creating the future runs nothing; there is no value to get wrong. Refusing
    // this would be a rule against dead code, which the language has elsewhere
    // (`E7001`/`E7004`) and not a reason to touch the async type.
    let out = run(
        "check",
        "future",
        "pub async fn f(x: u64) -> u64 {\n\x20 x + 1\n}\n\
         pub fn main() -> u64 {\n\x20 let fut = f(1);\n\x20 2u64\n}\n",
    );
    assert!(
        out.status.success(),
        "an unpolled future was refused: {}",
        text(&out)
    );
}

#[test]
fn async_trait_methods_are_refused_not_silently_sync() {
    // D-121: §4.6.3/H-2 promise a per-impl `Self::m::Fut`. There is no
    // executor driver to poll it with (D-104), and the trait `async` prefix
    // used to be parsed and discarded, so the call silently returned `Out`.
    // What the build cannot keep, it now refuses by name: at the trait
    // declaration and at an async impl of a sync trait method. When §4.6.3
    // gets real semantics, this pin changes with DEVIATIONS D-121.
    let decl = "trait T {
    async fn m(&self, x: u64) -> u64;
}
struct S { x: u64 }
impl T for S {
    fn m(&self, x: u64) -> u64 { x + 1u64 }
}
fn main() -> u64 {
    let s = S { x: 0u64 };
    s.m(41u64)
}
";
    let out = run("run", "trait-async-decl", decl);
    let t = text(&out);
    assert!(
        !out.status.success(),
        "trait async declaration accepted: {t}"
    );
    assert!(t.contains("E1004/ASYNC_TRAIT_UNSUPPORTED"), "got: {t}");

    let imp = "trait T {
    fn m(&self, x: u64) -> u64;
}
struct S { x: u64 }
impl T for S {
    async fn m(&self, x: u64) -> u64 { x + 1u64 }
}
fn main() -> u64 {
    let s = S { x: 0u64 };
    s.m(41u64)
}
";
    let out = run("run", "trait-async-impl", imp);
    let t = text(&out);
    assert!(!out.status.success(), "async trait impl accepted: {t}");
    assert!(t.contains("E1004/ASYNC_TRAIT_UNSUPPORTED"), "got: {t}");
}

#[test]
fn unsafe_trait_and_impl_methods_are_refused_not_silently_safe() {
    // D-87 refused free `unsafe fn`; the same keyword on a trait declaration
    // or an impl method (inherent included) dispatched as safe code. All
    // sites refuse as `E5001/RAW_ESCAPE` now.
    let decl = "trait T {
    unsafe fn m(&self, x: u64) -> u64;
}
struct S { x: u64 }
impl T for S {
    fn m(&self, x: u64) -> u64 { x + 1u64 }
}
fn main() -> u64 {
    let s = S { x: 0u64 };
    s.m(41u64)
}
";
    let out = run("run", "trait-unsafe-decl", decl);
    let t = text(&out);
    assert!(
        !out.status.success(),
        "unsafe trait declaration accepted: {t}"
    );
    assert!(t.contains("E5001/RAW_ESCAPE"), "got: {t}");

    let imp = "struct S { x: u64 }
impl S {
    unsafe fn m(&self, x: u64) -> u64 { x + 1u64 }
}
fn main() -> u64 {
    let s = S { x: 0u64 };
    s.m(41u64)
}
";
    let out = run("run", "impl-unsafe-method", imp);
    let t = text(&out);
    assert!(!out.status.success(), "unsafe impl method accepted: {t}");
    assert!(t.contains("E5001/RAW_ESCAPE"), "got: {t}");
}

#[test]
fn the_sync_control_still_runs() {
    let out = run(
        "run",
        "sync",
        "pub fn main() -> u64 {\n\x20 let x = 41u64;\n\x20 x + 1\n}\n",
    );
    assert!(
        out.status.success(),
        "a plain program stopped working: {}",
        text(&out)
    );
    assert!(
        text(&out).trim().ends_with("42"),
        "expected 42: {}",
        text(&out)
    );
}
