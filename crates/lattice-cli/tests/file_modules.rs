//! File modules (SPEC §3.2): `mod name;` loads `<dir>/name.lat` or
//! `<dir>/name/mod.lat`, exactly one of them. A loaded file's own `mod`
//! declarations resolve against the directory that file lives in.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn fresh(name: &str) -> PathBuf {
    let dir = lattice_tool::scratch::base().join(format!("lat-fmod-{name}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write(p: &Path, src: &str) {
    if let Some(parent) = p.parent() {
        std::fs::create_dir_all(parent).unwrap();
    }
    std::fs::write(p, src).unwrap();
}

fn run(root: &Path) -> (i32, String) {
    let o: Output = Command::new(BIN)
        .args(["run", "--entry", "main", root.to_str().unwrap()])
        .output()
        .expect("run lat");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&o.stdout),
        String::from_utf8_lossy(&o.stderr)
    );
    (o.status.code().unwrap_or(-1), text.trim().to_string())
}

#[test]
fn flat_module_file_is_loaded() {
    let dir = fresh("flat");
    write(
        &dir.join("geo.lat"),
        "pub fn area(x: i64) -> i64 {\n    x * 2\n}\n",
    );
    let root = dir.join("main.lat");
    write(
        &root,
        "mod geo;\npub fn main() -> i64 {\n    geo::area(3) + 1\n}\n",
    );
    assert_eq!(run(&root), (0, "7".to_string()));
}

#[test]
fn nested_module_file_is_loaded_from_its_directory() {
    let dir = fresh("nested");
    write(
        &dir.join("net/mod.lat"),
        "mod leaf;\npub fn top(x: i64) -> i64 {\n    leaf::twice(x) + 1\n}\n",
    );
    write(
        &dir.join("net/leaf.lat"),
        "pub fn twice(x: i64) -> i64 {\n    x * 2\n}\n",
    );
    let root = dir.join("main.lat");
    write(
        &root,
        "mod net;\npub fn main() -> i64 {\n    net::top(4) + 0\n}\n",
    );
    assert_eq!(run(&root), (0, "9".to_string()));
}

#[test]
fn missing_module_file_is_not_found() {
    let dir = fresh("missing");
    let root = dir.join("main.lat");
    write(&root, "mod absent;\npub fn main() -> i64 {\n    1 + 1\n}\n");
    let (code, text) = run(&root);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("MODULE_FILE_NOT_FOUND"), "{text}");
}

#[test]
fn both_module_files_are_ambiguous() {
    let dir = fresh("ambiguous");
    write(&dir.join("amb.lat"), "pub fn a() -> i64 {\n    1\n}\n");
    write(&dir.join("amb/mod.lat"), "pub fn a() -> i64 {\n    2\n}\n");
    let root = dir.join("main.lat");
    write(&root, "mod amb;\npub fn main() -> i64 {\n    1 + 1\n}\n");
    let (code, text) = run(&root);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("AMBIGUOUS_MODULE_FILE"), "{text}");
}
