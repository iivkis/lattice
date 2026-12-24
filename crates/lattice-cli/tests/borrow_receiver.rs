//! A `&self` method borrows its receiver and does not consume it (SPEC §4.3),
//! so `s.clone()` can be called twice on a non-`Copy` value. A `self` method and
//! a by-value argument still consume: linearity is not weakened.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn check(name: &str, src: &str) -> Output {
    let dir = std::env::temp_dir().join(format!("lat-borrow-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    Command::new(BIN)
        .args(["check", p.to_str().unwrap()])
        .output()
        .expect("run lat")
}

const SHAPE: &str = "pub enum Shape {
    Dot,
    Line(i64),
}

impl Clone for Shape {
    fn clone(&self) -> Shape {
        Shape::Dot
    }
}

pub fn size(s: Shape) -> i64 {
    match s {
        Shape::Dot => 1,
        Shape::Line(n) => n,
    }
}
";

#[test]
fn clone_twice_leaves_the_receiver_live() {
    let src = format!(
        "{SHAPE}
pub fn main() -> i64 {{
    let s = Shape::Line(5);
    let a = s.clone();
    let b = s.clone();
    size(a) + size(b)
}}
"
    );
    let o = check("clone_twice", &src);
    let out = String::from_utf8_lossy(&o.stdout).to_string();
    assert_eq!(o.status.code(), Some(0), "{out}");
    assert!(!out.contains("DOUBLE_CONSUME"), "{out}");
}

#[test]
fn moving_twice_is_still_a_double_consume() {
    let src = format!(
        "{SHAPE}
pub fn main() -> i64 {{
    let s = Shape::Line(5);
    let a = size(s);
    let b = size(s);
    a + b
}}
"
    );
    let o = check("move_twice", &src);
    let out = String::from_utf8_lossy(&o.stdout).to_string();
    assert_ne!(o.status.code(), Some(0), "{out}");
    assert!(out.contains("DOUBLE_CONSUME"), "{out}");
}
