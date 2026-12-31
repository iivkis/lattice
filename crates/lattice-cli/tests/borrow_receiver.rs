//! A `&self` method borrows its receiver and does not consume it (SPEC §4.3),
//! so it can be called twice on a linear value. A by-value argument still
//! consumes, so linearity is not weakened. A manual `Clone` impl for a `Copy`
//! type is rejected (SPEC §3.2, `E1004/COPY_CLONE_OVERLAP`).

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn run(sub: &str, name: &str, src: &str) -> Output {
    let dir = lattice_tool::scratch::base().join(format!("lat-borrow-{}", std::process::id()));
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

const HOLDER: &str = "pub struct Holder { buf: own StringBuf[16], n: u64 }

pub trait Size eff() cost(time <= 2, work <= 2, mem = 0) {
  fn size(&self) -> u64;
}

impl Size for Holder {
  fn size(&self) -> u64 {
    self.n
  }
}

pub fn mk() -> own Holder eff() cost(time <= 4, work <= 4, mem = 0) {
  Holder { buf: StringBuf::new(), n: 2 }
}

pub fn close(h: own Holder) -> u64 eff() cost(time <= 4, work <= 4, mem = 0) {
  let Holder { buf, n } = h;
  buf.free();
  n
}
";

#[test]
fn a_borrowing_method_can_be_called_twice() {
    let src = format!(
        "{HOLDER}
pub fn main() -> u64 eff() cost(time <= 16, work <= 16, mem = 0) {{
  let h = mk();
  let a = h.size();
  let b = h.size();
  a + b + close(h)
}}
"
    );
    let o = run("check", "borrow_twice", &src);
    let out = text(&o);
    assert_eq!(o.status.code(), Some(0), "{out}");
    assert!(!out.contains("DOUBLE_CONSUME"), "{out}");
}

#[test]
fn moving_twice_is_still_a_double_consume() {
    let src = format!(
        "{HOLDER}
pub fn main() -> u64 eff() cost(time <= 8, work <= 8, mem = 0) {{
  let h = mk();
  let a = close(h);
  let b = close(h);
  a + b
}}
"
    );
    let o = run("check", "move_twice", &src);
    let out = text(&o);
    assert_ne!(o.status.code(), Some(0), "{out}");
    assert!(out.contains("DOUBLE_CONSUME"), "{out}");
}

#[test]
fn manual_clone_for_a_copy_type_is_rejected() {
    let src = "pub enum Shape {
    Dot,
    Line(i64),
}

impl Clone for Shape {
    fn clone(&self) -> Shape {
        Shape::Dot
    }
}

pub fn main() -> i64 {
    0
}
";
    let o = run("check", "copy_clone", src);
    let out = text(&o);
    assert_ne!(o.status.code(), Some(0), "{out}");
    assert!(out.contains("COPY_CLONE_OVERLAP"), "{out}");
}
