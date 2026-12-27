//! `impl From[E] for T` and `?` conversion through it (SPEC §3.2, §3.3, §12.1),
//! and nested variant patterns (`Err(E::B(n))`, §4.1).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run_src(name: &str, src: &str, subcmd: &str) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-from-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    Command::new(BIN)
        .args([subcmd, p.to_str().unwrap()])
        .output()
        .expect("run lat")
}

const TYPES: &str = "pub enum LowErr {
    Bad(i64),
}

pub enum AppErr {
    Wrap(i64),
    Io(i64),
}

impl From[LowErr] for AppErr {
    fn from(v: LowErr) -> AppErr {
        match v {
            LowErr::Bad(n) => AppErr::Wrap(n),
        }
    }
}

pub fn low(x: i64) -> Result[i64, LowErr] {
    if x < 0 {
        Err(LowErr::Bad(x))
    } else {
        Ok(x)
    }
}
";

#[test]
fn question_mark_converts_through_from() {
    let src = format!(
        "{TYPES}
pub fn app(x: i64) -> Result[i64, AppErr] {{
    let v = low(x)?;
    Ok(v + 1)
}}

pub fn main() -> i64 {{
    let r = app(-4);
    match r {{
        Ok(v) => v,
        Err(AppErr::Wrap(n)) => n * 10,
        Err(AppErr::Io(n)) => n * 1000,
    }}
}}
"
    );
    let o = run_src("convert", &src, "run");
    assert_eq!(o.status.code(), Some(0), "{o:?}");
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "-40");
}

#[test]
fn success_path_does_not_convert() {
    let src = format!(
        "{TYPES}
pub fn app(x: i64) -> Result[i64, AppErr] {{
    let v = low(x)?;
    Ok(v + 1)
}}

pub fn main() -> i64 {{
    let r = app(3);
    match r {{
        Ok(v) => v,
        Err(AppErr::Wrap(n)) => n * 10,
        Err(AppErr::Io(n)) => n * 1000,
    }}
}}
"
    );
    let o = run_src("success", &src, "run");
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "4", "{o:?}");
}

#[test]
fn two_from_impls_for_one_target_select_by_source() {
    let src = "pub enum LowErr {
    Bad(i64),
}

pub enum IoErr {
    Closed(i64),
}

pub enum AppErr {
    Wrap(i64),
    Io(i64),
}

impl From[LowErr] for AppErr {
    fn from(v: LowErr) -> AppErr {
        match v {
            LowErr::Bad(n) => AppErr::Wrap(n),
        }
    }
}

impl From[IoErr] for AppErr {
    fn from(v: IoErr) -> AppErr {
        match v {
            IoErr::Closed(n) => AppErr::Io(n + 100),
        }
    }
}

pub fn low(x: i64) -> Result[i64, LowErr] {
    if x < 0 {
        Err(LowErr::Bad(x))
    } else {
        Ok(x)
    }
}

pub fn io(x: i64) -> Result[i64, IoErr] {
    if x == 0 {
        Err(IoErr::Closed(7))
    } else {
        Ok(x)
    }
}

pub fn app(x: i64) -> Result[i64, AppErr] {
    let a = low(x)?;
    let b = io(x)?;
    Ok(a + b)
}

pub fn pick(code: i64) -> i64 {
    let r = app(code);
    match r {
        Ok(v) => v,
        Err(AppErr::Wrap(n)) => n * 10,
        Err(AppErr::Io(n)) => n * 1000,
    }
}

pub fn main() -> i64 {
    pick(3) + pick(-4) + pick(0)
}
";
    let o = run_src("two", src, "run");
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "106966", "{o:?}");
}

#[test]
fn nested_variant_pattern_tests_the_payload_tag() {
    // Before the fix, `Err(AppErr::Wrap(n))` matched every `Err`.
    let src = "pub enum AppErr {
    Wrap(i64),
    Io(i64),
}

pub fn mk(c: i64) -> Result[i64, AppErr] {
    if c == 0 {
        Err(AppErr::Io(107))
    } else {
        Ok(c)
    }
}

pub fn pick(code: i64) -> i64 {
    let r = mk(code);
    match r {
        Ok(v) => v,
        Err(AppErr::Wrap(n)) => n * 10,
        Err(AppErr::Io(n)) => n * 1000,
    }
}

pub fn main() -> i64 {
    pick(0) + pick(1)
}
";
    let o = run_src("nested", src, "run");
    assert_eq!(String::from_utf8_lossy(&o.stdout).trim(), "107001", "{o:?}");
}

#[test]
fn duplicate_from_for_the_same_source_overlaps() {
    let src = format!(
        "{TYPES}
impl From[LowErr] for AppErr {{
    fn from(v: LowErr) -> AppErr {{
        match v {{
            LowErr::Bad(n) => AppErr::Io(n),
        }}
    }}
}}

pub fn main() -> i64 {{
    0
}}
"
    );
    let o = run_src("overlap", &src, "check");
    let out = String::from_utf8_lossy(&o.stdout).to_string();
    assert_ne!(o.status.code(), Some(0), "{out}");
    assert!(out.contains("OVERLAP"), "{out}");
}
