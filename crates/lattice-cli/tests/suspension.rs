//! `async`/`await` were removed from the surface (no-legacy, D-104).
//!
//! The §4.6.3 surface (`async fn`, `Future[T]`, `.await`) briefly executed
//! in the VM (phase 1), but the approved model is strands, not futures
//! (`docs/design/ASYNC.md`): suspension is an effect, a suspending function
//! is called directly in direct style, and concurrency is born only in a
//! `task::scope` nursery. Keeping the old keywords as a compatibility
//! surface would be exactly the legacy retention this project deletes
//! (D-61, D-84), so every spelling of the removed surface now answers
//! `E1002/ASYNC_REMOVED` — like a retired flag, the removal explains itself
//! and names the replacement instead of failing with a bare parse error.
//!
//! What did *not* change: a `stream fn` *call* is still refused at `check`
//! (`E3007/SUSPEND_UNEXECUTED`) until the nursery driver pumps it through a
//! bounded channel, and the *declaration* of a `stream fn` stays legal —
//! it is what §14.9 and `corpus/min/cap_in_stream_state.lat` measure. The
//! direct-style control at the bottom pins the target shape: a plain `fn`
//! called directly.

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

/// Assert the removed-surface refusal: `check` fails, and the diagnostic is
/// the explanatory `E1002/ASYNC_REMOVED` naming the strands replacement.
fn assert_removed(name: &str, src: &str) {
    let out = run("check", name, src);
    let t = text(&out);
    assert!(!out.status.success(), "removed surface accepted: {t}");
    assert!(t.contains("E1002/ASYNC_REMOVED"), "got: {t}");
    assert!(
        t.contains("strands"),
        "the removal must name its replacement: {t}"
    );
}

#[test]
fn an_async_fn_declaration_is_removed() {
    assert_removed(
        "async-fn",
        "pub async fn fetch(x: u64) -> u64\n\
         \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
         {\n\
         \x20 x + 1\n\
         }\n\
         pub fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {\n\
         \x20 fetch(41) + fetch(0) - 1\n\
         }\n",
    );
}

#[test]
fn the_await_postfix_is_removed() {
    assert_removed(
        "await",
        "pub fn fetch(x: u64) -> u64\n\
         \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
         {\n\
         \x20 x + 1\n\
         }\n\
         pub fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {\n\
         \x20 fetch(41).await + fetch(0) - 1\n\
         }\n",
    );
}

#[test]
fn an_async_closure_is_removed() {
    assert_removed(
        "async-closure",
        "pub fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {\n\
         \x20 let f = async |x: u64| x + 1;\n\
         \x20 42\n\
         }\n",
    );
}

#[test]
fn an_async_trait_method_is_removed() {
    assert_removed(
        "async-trait",
        "pub trait Greeter eff() cost(time <= 100, work <= 100, mem = 0) {\n\
         \x20 async fn greet(&self, x: u64) -> u64\n\
         \x20   eff() cost(time <= 4, work <= 4, mem = 0);\n\
         }\n\
         pub struct S { n: u64 }\n\
         impl Greeter for S {\n\
         \x20 async fn greet(&self, x: u64) -> u64\n\
         \x20   eff() cost(time <= 4, work <= 4, mem = 0)\n\
         \x20 {\n\
         \x20   x + self.n\n\
         \x20 }\n\
         }\n\
         pub fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {\n\
         \x20 let s = S { n: 1 };\n\
         \x20 s.greet(41) + s.greet(0)\n\
         }\n",
    );
}

#[test]
fn an_async_impl_method_is_removed() {
    assert_removed(
        "async-method",
        "struct Counter { n: u64 }\n\
         impl Counter {\n\
         \x20 async fn get(&self) -> u64\n\
         \x20   eff() cost(time <= 4, work <= 4, mem = 0)\n\
         \x20 {\n\
         \x20   self.n\n\
         \x20 }\n\
         }\n\
         pub fn main() -> u64\n\
         \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
         {\n\
         \x20 let c = Counter { n: 41 };\n\
         \x20 c.get() + c.get()\n\
         }\n",
    );
}

#[test]
fn the_old_program_is_rejected_wholesale() {
    // The complete pre-removal shape — `async fn` + `async main` + `.await` —
    // gets the removal diagnostic at every removed spelling, and no
    // `Future[T]` vocabulary leaks back in.
    let src = "pub async fn fetch(x: u64) -> u64\n\
               \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
               {\n\
               \x20 x + 1\n\
               }\n\
               pub async fn main() -> u64\n\
               \x20 eff() cost(time <= 8, work <= 8, mem = 0)\n\
               {\n\
               \x20 fetch(41).await\n\
               }\n";
    let out = run("check", "old-program", src);
    let t = text(&out);
    assert!(!out.status.success(), "the old surface was accepted: {t}");
    let removed = t.matches("E1002/ASYNC_REMOVED").count();
    assert!(
        removed >= 3,
        "expected a removal diagnostic per removed spelling, got {removed}: {t}"
    );
    assert!(
        !t.contains("Future["),
        "the removed Future type must not be named: {t}"
    );
    assert!(
        t.contains("task::scope"),
        "the removal must point at the nursery: {t}"
    );
}

/// A `stream fn` that is *called*. `s(1) + 1` used to print `1`: the body stops
/// at `yield 1` and the caller receives a placeholder. The call stays refused
/// until the nursery driver exists (D-104); refusal at `check` is the honest
/// boundary, and it is unchanged by the async-surface removal.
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
fn the_direct_style_call_still_runs() {
    // The target shape of the strands model: a suspending function is a
    // plain `fn` called directly. No keyword, no future, no postfix.
    let out = run(
        "run",
        "direct",
        "pub fn fetch(x: u64) -> u64\n\
         \x20 eff() cost(time <= 4, work <= 4, mem = 0)\n\
         {\n\
         \x20 x + 1\n\
         }\n\
         pub fn main() -> u64\n\
         \x20 eff() cost(time <= 12, work <= 12, mem = 0)\n\
         {\n\
         \x20 fetch(41) + fetch(0) - 1\n\
         }\n",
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
