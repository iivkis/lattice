//! `.await` executes in the VM (D-104 phase 1, `docs/design/ASYNC.md`).
//!
//! Before phase 1 the two legs disagreed twice over: `.await` erased to
//! `LirTerm::PollPending`, the machine answered `pending`, and the *runtime*
//! was the first thing to say no — while a `stream fn` *call* was worse than
//! a refusal: `stream fn s(x) -> u64 { yield x }` called as `s(1) + 1`
//! printed `1`, because the body stops at its first `yield` and nothing
//! resumes it. Both were refused by `check` (`E3007/SUSPEND_UNEXECUTED`).
//!
//! Phase 1 keeps the §4.6.3 surface (`async fn`, `Future[T]`, `.await`) and
//! makes it real in the VM: an async call constructs a future value and
//! executes nothing; `.await` polls it by running the body, so nested
//! awaits compose and a discarded future never runs (the laziness tests
//! below pin both with a body that traps when executed). Boundaries that
//! stay refused, loudly and at `check`: calling a `stream fn`, awaiting
//! outside an async context or on a non-future, `&mut` captures (writeback
//! through a poll is phase 2), and async methods (nursery surface, phase
//! 3). The declaration of a `stream fn` stays legal — it is what §14.9 and
//! `corpus/min/cap_in_stream_state.lat` measure.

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

/// The D-104 reproduction, completed: `fetch` returns 41, the awaited sum
/// is 42. `main` is `async` because §4.6.3 allows `.await` only there.
const AWAIT: &str = "pub async fn fetch(x: u64) -> u64\n\
                     \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
                     {\n\
                     \x20 x + 1\n\
                     }\n\
                     pub async fn main() -> u64\n\
                     \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
                     {\n\
                     \x20 fetch(41).await\n\
                     }\n";

#[test]
fn await_executes_and_check_agrees() {
    let check = run("check", "await-check", AWAIT);
    assert!(check.status.success(), "check refused: {}", text(&check));
    let out = run("run", "await", AWAIT);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert!(t.trim().ends_with("42"), "expected 42: {t}");
}

const NESTED: &str = "pub async fn fetch(x: u64) -> u64\n\
                      \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
                      {\n\
                      \x20 x + 1\n\
                      }\n\
                      pub async fn wrapper(x: u64) -> u64\n\
                      \x20 eff() cost(time <= 12, work <= 12, mem = 0)\n\
                      {\n\
                      \x20 fetch(x).await + 1\n\
                      }\n\
                      pub async fn main() -> u64\n\
                      \x20 eff() cost(time <= 16, work <= 16, mem = 0)\n\
                      {\n\
                      \x20 wrapper(40).await\n\
                      }\n";

#[test]
fn nested_awaits_compose() {
    let out = run("run", "nested", NESTED);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert!(t.trim().ends_with("42"), "expected 42: {t}");
}

/// A body that traps when executed (u64 underflow at 0 is an operational
/// trap, not a static reject): discarded, it must not run; awaited, it
/// must. Together the pair pins laziness — construction executes nothing.
const BOOM: &str = "pub async fn boom(x: u64) -> u64\n\
                    \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
                    {\n\
                    \x20 x - 1\n\
                    }\n";

#[test]
fn a_discarded_future_runs_nothing() {
    let src = format!(
        "{BOOM}pub fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {{\n\
         \x20 let fut = boom(0);\n\
         \x20 42\n\
         }}\n"
    );
    let check = run("check", "lazy-check", &src);
    assert!(check.status.success(), "check refused: {}", text(&check));
    let out = run("run", "lazy", &src);
    let t = text(&out);
    assert!(
        out.status.success(),
        "discarded future executed its body: {t}"
    );
    assert!(t.trim().ends_with("42"), "expected 42: {t}");
}

#[test]
fn an_awaited_future_runs_its_body() {
    let src = format!(
        "{BOOM}pub async fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {{\n\
         \x20 boom(0).await\n\
         }}\n"
    );
    let check = run("check", "boom-check", &src);
    assert!(check.status.success(), "check refused: {}", text(&check));
    let out = run("run", "boom", &src);
    assert!(!out.status.success(), "awaited trap did not trap");
}

#[test]
fn arithmetic_on_a_future_is_a_type_error() {
    // Before phase 1 `fetch(41) + 0` checked and printed 42: the async
    // call was secretly a sync call returning `u64`.
    let src = format!(
        "{AWAIT_HEADER}pub async fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {{\n\
         \x20 fetch(41) + 0\n\
         }}\n"
    );
    let out = run("check", "arith", &src);
    let t = text(&out);
    assert!(!out.status.success(), "future arithmetic accepted: {t}");
    assert!(t.contains("Future[u64]"), "got: {t}");
}

const AWAIT_HEADER: &str = "pub async fn fetch(x: u64) -> u64\n\
                            \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
                            {\n\
                            \x20 x + 1\n\
                            }\n";

#[test]
fn await_outside_an_async_context_is_refused() {
    let src = format!(
        "{AWAIT_HEADER}pub fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {{\n\
         \x20 fetch(41).await\n\
         }}\n"
    );
    let out = run("check", "sync-main", &src);
    let t = text(&out);
    assert!(!out.status.success(), "sync await accepted: {t}");
    assert!(t.contains("E3007/AWAIT_CONTEXT"), "got: {t}");
}

#[test]
fn await_on_a_non_future_is_refused() {
    let out = run(
        "check",
        "notfuture",
        "pub async fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {\n\
         \x20 let v = 41u64;\n\
         \x20 v.await\n\
         }\n",
    );
    let t = text(&out);
    assert!(!out.status.success(), "non-future await accepted: {t}");
    assert!(t.contains("AWAIT_NON_FUTURE"), "got: {t}");
}

#[test]
fn a_mut_capture_is_refused_until_writeback_exists() {
    let src = "pub async fn sink(m: &mut u64) -> u64\n\
               \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
               {\n\
               \x20 0\n\
               }\n\
               pub async fn main() -> u64\n\
               \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
               {\n\
               \x20 let mut v = 41u64;\n\
               \x20 sink(&mut v).await\n\
               }\n";
    let out = run("check", "mutcap", src);
    let t = text(&out);
    assert!(!out.status.success(), "&mut capture accepted: {t}");
    assert!(t.contains("ASYNC_MUT_CAPTURE"), "got: {t}");
}

#[test]
fn an_async_method_is_refused_at_the_call() {
    let src = "struct Counter { n: u64 }\n\
               impl Counter {\n\
               \x20 async fn get(&self) -> u64\n\
               \x20   eff() cost(time <= 4, work <= 4, mem = 0)\n\
               \x20 {\n\
               \x20   self.n\n\
               \x20 }\n\
               }\n\
               pub async fn main() -> u64\n\
               \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
               {\n\
               \x20 let c = Counter { n: 41 };\n\
               \x20 c.get().await + 1\n\
               }\n";
    let out = run("check", "method", src);
    let t = text(&out);
    assert!(!out.status.success(), "async method accepted: {t}");
    assert!(t.contains("ASYNC_METHOD_UNEXECUTED"), "got: {t}");
}

#[test]
fn generic_async_fns_poll_their_instance() {
    // The FutureNew target must be rewritten to the monomorphised
    // instance name, exactly like a Call target.
    let src = "pub async fn ident[T](x: T) -> T\n\
               \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
               {\n\
               \x20 x\n\
               }\n\
               pub async fn main() -> u64\n\
               \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
               {\n\
               \x20 ident(41u64).await + 1\n\
               }\n";
    let out = run("run", "generic", src);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert!(t.trim().ends_with("42"), "expected 42: {t}");
}

#[test]
fn a_tuple_output_polls_back_as_one_aggregate() {
    let src = "pub async fn pair(x: u64) -> (u64, u64)\n\
               \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
               {\n\
               \x20 (x, x + 1)\n\
               }\n\
               pub async fn main() -> u64\n\
               \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
               {\n\
               \x20 let p = pair(20).await;\n\
               \x20 match p {\n\
               \x20   (a, b) => a + b,\n\
               \x20 }\n\
               }\n";
    let out = run("run", "tuple", src);
    let t = text(&out);
    assert!(out.status.success(), "run failed: {t}");
    assert!(t.trim().ends_with("41"), "expected 41: {t}");
}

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
