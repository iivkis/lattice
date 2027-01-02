//! `?` propagation on `Result` (SPEC §3.3, §4.2).
//!
//! The enclosing function's error type must equal the propagated one, or
//! implement `From[E]` (`impl From[E] for T`, `tests/from_try.rs`). Two
//! distinct nominal error types with no `From` impl are rejected with
//! `E2001/PROPAGATE_ERROR`.
//!
//! Run-time results are checked in `variants.rs` and `from_try.rs`.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn lat(args: &[&str]) -> Output {
    lattice_tool::driver::with_driver(BIN, |d| d.run(args, &[], None).into_output())
}

fn check(name: &str, src: &str) -> (i32, String) {
    let dir = lattice_tool::scratch::base().join(format!("lat-try-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o = lat(&["check", p.to_str().unwrap()]);
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).to_string(),
    )
}

const LOW: &str = "pub enum LowErr {\n    Short,\n}\n\n\
pub type ResultI64LowErr = Result[i64, LowErr];\n\npub fn load(x: i64) -> ResultI64LowErr {\n    if x > 0 {\n        Ok(x)\n    } else {\n        Err(LowErr::Short)\n    }\n}\n\n";

#[test]
fn same_error_type_propagates() {
    let src = format!(
        "{LOW}pub fn both(x: i64, y: i64) -> ResultI64LowErr {{\n    let a = load(x)?;\n    let b = load(y)?;\n    Ok(a + b)\n}}\n\nfn main() -> i64 {{\n    0\n}}\n"
    );
    let (code, out) = check("same", &src);
    assert_eq!(code, 0, "{out}");
}

#[test]
fn distinct_error_types_without_from_are_rejected() {
    let src = format!(
        "{LOW}pub enum AppErr {{\n    Other,\n}}\n\n\
pub fn both(x: i64, y: i64) -> Result[i64, AppErr] {{\n    let a = load(x)?;\n    let b = load(y)?;\n    Ok(a + b)\n}}\n\nfn main() -> i64 {{\n    0\n}}\n"
    );
    let (code, out) = check("distinct", &src);
    assert_ne!(code, 0);
    assert!(out.contains("E2001/PROPAGATE_ERROR"), "{out}");
}
