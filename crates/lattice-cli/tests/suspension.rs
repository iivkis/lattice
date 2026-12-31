//! The language has no async model, and every piece of async surface is
//! refused by `check` rather than claimed and silently dropped (SPEC
//! §4.6.3).
//!
//! History in one paragraph: an earlier draft of the spec modelled futures,
//! polling and an executor, and this build carried fragments of that model —
//! `async fn` declarations typechecked as future constructors, `.await`
//! erased to a poll that answered `pending` forever, and a trait `async`
//! prefix was parsed and discarded so async trait methods dispatched
//! synchronously. The model was then cut rather than built (D-104, D-121):
//! `async fn` (free, inherent, trait declaration, trait impl) is
//! `E1004/ASYNC_*_UNSUPPORTED`, `.await` is `E3007/ASYNC_EXPRESSION`, an
//! async closure is `E5006/FNPTR_UNEXECUTED`, and none of it reaches a run
//! leg.
//!
//! What is *not* async and stays: `stream fn` declarations (a step is a
//! total segment, §4.6.6), and sync code, which these refusals must not
//! touch. Calling a `stream fn` directly is still refused
//! (`E3007/STREAM_CALL`): the body stops at the first `yield`, so the call
//! would return a placeholder instead of the computed value.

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

/// An `async fn` declaration and a `.await` on its result: both must be
/// refused by name.
const AWAIT: &str = "async fn fetch() -> i64 { 41 }\n\
                     pub fn main() -> i64 { fetch().await + 1 }\n";

/// A `stream fn` that is *called*. `s(1) + 1` would return a placeholder:
/// the body stops at `yield 1` and nothing resumes it.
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
fn async_declaration_and_await_are_refused_by_the_frontend() {
    let out = run("check", "await", AWAIT);
    let t = text(&out);
    assert!(!out.status.success(), "`async fn` was accepted: {t}");
    assert!(
        t.contains("E1004/ASYNC_DECL_UNSUPPORTED"),
        "the declaration must be refused by name: {t}"
    );
    assert!(
        t.contains("E3007/ASYNC_EXPRESSION"),
        "the `.await` must be refused by name: {t}"
    );
}

#[test]
fn await_in_sync_code_is_refused() {
    // There is no async context to step outside of: `.await` is refused in
    // plain sync code too, not reported as a context error.
    let out = run(
        "check",
        "await-sync",
        "pub fn main() -> u64 {\n\x20 let n = 41u64;\n\x20 n.await\n}\n",
    );
    let t = text(&out);
    assert!(!out.status.success(), "`.await` in sync code accepted: {t}");
    assert!(t.contains("E3007/ASYNC_EXPRESSION"), "got: {t}");
}

#[test]
fn check_refuses_before_run_does() {
    // The same verdict from both legs, and the frontend one comes first:
    // `run` must never reach an executor that does not exist.
    let check = text(&run("check", "await-run", AWAIT));
    let run = text(&run("run", "await-run2", AWAIT));
    assert!(
        check.contains("ASYNC_DECL_UNSUPPORTED"),
        "check did not refuse: {check}"
    );
    assert!(
        !run.contains("E3007/VM"),
        "`run` still reached a runtime leg, which means `check` let it through: {run}"
    );
    assert!(
        run.contains("ASYNC_DECL_UNSUPPORTED"),
        "run said: {run}"
    );
}

#[test]
fn async_fn_declaration_is_refused_everywhere() {
    // Free function: an unpolled future is no longer a thing the language
    // can express, so the declaration itself is the refusal site.
    let free = run(
        "check",
        "async-free",
        "pub async fn f(x: u64) -> u64 {\n\x20 x + 1\n}\n\
         pub fn main() -> u64 {\n\x20 2u64\n}\n",
    );
    let t = text(&free);
    assert!(!free.status.success(), "free `async fn` accepted: {t}");
    assert!(t.contains("E1004/ASYNC_DECL_UNSUPPORTED"), "got: {t}");

    // Inherent method: same refusal, same code.
    let inherent = run(
        "check",
        "async-inherent",
        "struct S { x: u64 }\n\
         impl S {\n\x20 async fn m(&self, y: u64) -> u64 { self.x + y }\n}\n\
         fn main() -> u64 { 2u64 }\n",
    );
    let t = text(&inherent);
    assert!(
        !inherent.status.success(),
        "inherent `async fn` method accepted: {t}"
    );
    assert!(t.contains("E1004/ASYNC_DECL_UNSUPPORTED"), "got: {t}");
}

#[test]
fn calling_a_stream_fn_is_refused() {
    let out = run("check", "stream-call", STREAM_CALL);
    let t = text(&out);
    assert!(
        !out.status.success(),
        "a `stream fn` call was accepted: {t}"
    );
    assert!(t.contains("E3007/STREAM_CALL"), "got: {t}");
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
fn async_trait_methods_are_refused_not_silently_sync() {
    // D-121: §4.6.3 once promised a per-impl `Self::m::Fut`. There is no
    // such type — the async model was cut — and the trait `async` prefix
    // used to be parsed and discarded, so the call silently returned `Out`.
    // Both sites refuse by name now.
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
