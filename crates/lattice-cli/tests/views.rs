//! Views may not outlive their owner (D-67).
//!
//! `let text = s.as_str()` does not copy: `text` is a pointer into the block `s`
//! owns. Freeing `s` and then reading `text` was accepted, because the region table
//! had nothing to say about a place that borrows another place. The two executors
//! then disagreed — the VM answers from its own copy (`2`), the native build reads a
//! block that was returned and dies (`exit 1`) — so the program's meaning depended on
//! which backend ran it. That is exactly the kind of "meaning" LATTICE refuses to
//! invent: the program must be rejected, and the rejection must name the owner.
//!
//! The check is in `lattice-expand`: a binding whose type carries a borrow and whose
//! initialiser is a place rooted at a name is recorded as a view of that name; freeing
//! or reassigning the owner expires it; using it afterwards is `E3002/VIEW_EXPIRY`.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn stdout(o: &Output) -> String {
    String::from_utf8_lossy(&o.stdout).to_string()
}

fn stderr(o: &Output) -> String {
    String::from_utf8_lossy(&o.stderr).to_string()
}

fn scratch(name: &str, src: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-views-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    p
}

const STALE: &str = r#"
pub fn main() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut s: own String = String::new();
  s.push_str("ab");
  let text = s.as_str();
  s.free();
  text.len()
}
"#;

const IN_ORDER: &str = r#"
pub fn main() -> u64
  eff() cost(time <= 8, work <= 8, mem = 0)
{
  let mut s: own String = String::new();
  s.push_str("ab");
  let text = s.as_str();
  let n = text.len();
  s.free();
  n
}
"#;

/// Reading the view after the owner is freed is a compile error, and it says which
/// name died and why the value was not a copy.
#[test]
fn a_view_used_after_free_is_refused() {
    let p = scratch("stale", STALE);
    let out = lat(&["check", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("E3002/VIEW_EXPIRY"), "{text}");
    assert!(
        text.contains("`text` is a view of storage that no longer exists"),
        "the message must name the view: {text}"
    );
    assert!(
        text.contains("`s` was freed"),
        "the message must name the owner and what happened to it: {text}"
    );
}

/// The same program with the view read before the free is legal: the check is about
/// the order of the two events, not about using views at all.
#[test]
fn a_view_used_before_free_is_accepted() {
    let p = scratch("in-order", IN_ORDER);
    let out = lat(&["check", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(0), "{text}");
    let run = lat(&["run", p.to_str().unwrap(), "--entry", "main"]);
    assert_eq!(run.status.code(), Some(0), "{}", stdout(&run));
    assert_eq!(stdout(&run).trim(), "2");
}

/// The refusal happens before either executor is asked, so the old `DIVERGED` verdict
/// for this program is gone: there is nothing left to disagree about.
#[test]
fn the_refusal_precedes_the_backends() {
    let p = scratch("stale-test", STALE);
    let out = lat(&["test", p.to_str().unwrap()]);
    let text = format!("{}{}", stdout(&out), stderr(&out));
    assert_eq!(out.status.code(), Some(1), "{text}");
    assert!(text.contains("VIEW_EXPIRY"), "{text}");
    assert!(
        !text.contains("DIVERGED"),
        "a rejected program never reaches the executors: {text}"
    );
}
