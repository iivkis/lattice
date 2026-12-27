//! String and content imports (SPEC §1.3.9, §3.1, §14 `E1004`).
//!
//! In single-file mode there is no build list, so any string or content
//! import is `E1004/UNKNOWN_IMPORT`, with or without an `as` alias. The
//! alias rule (`E1004/IMPORT_ALIAS`) applies in package mode. Package-mode resolution
//! against `lat.lock` is covered by `mod_pkg.rs`.

use std::path::PathBuf;
use std::process::{Command, Output};

const BIN: &str = env!("CARGO_BIN_EXE_lat");

fn check(name: &str, src: &str) -> (i32, String) {
    let dir = lattice_tool::scratch::base().join(format!("lat-imports-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let p: PathBuf = dir.join(format!("{name}.lat"));
    std::fs::write(&p, src).unwrap();
    let o: Output = Command::new(BIN)
        .args(["check", "--json", p.to_str().unwrap()])
        .output()
        .expect("run lat");
    (
        o.status.code().unwrap_or(-1),
        String::from_utf8_lossy(&o.stdout).to_string(),
    )
}

const MAIN: &str = "pub fn main() -> i64 {\n    0\n}\n";

#[test]
fn string_import_in_single_file_mode_is_unknown() {
    let src = format!("use \"github.com/acme/httpie/client\" as hc;\n{MAIN}");
    let (code, out) = check("string_single", &src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("UNKNOWN_IMPORT"), "{out}");
}

#[test]
fn content_import_in_single_file_mode_is_unknown() {
    let h = "a".repeat(64);
    let src = format!("use \"#{h}\" as sql;\n{MAIN}");
    let (code, out) = check("content_single", &src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("UNKNOWN_IMPORT"), "{out}");
}

#[test]
fn bare_hash_content_import_is_unknown_too() {
    let h = "b".repeat(64);
    let src = format!("use #{h} as sql;\n{MAIN}");
    let (code, out) = check("bare_single", &src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("UNKNOWN_IMPORT"), "{out}");
}

#[test]
fn string_import_without_alias_is_unknown_in_single_file_mode() {
    // Single-file mode has no build list: UNKNOWN_IMPORT wins over the alias rule.
    let src = format!("use \"github.com/acme/httpie/client\";\n{MAIN}");
    let (code, out) = check("no_alias", &src);
    assert_eq!(code, 1, "{out}");
    assert!(out.contains("UNKNOWN_IMPORT"), "{out}");
    assert!(!out.contains("IMPORT_ALIAS"), "{out}");
}

#[test]
fn path_imports_are_not_checked_here() {
    let src = format!("use std::collections::Vec;\n{MAIN}");
    let (code, out) = check("path_import", &src);
    assert!(!out.contains("UNKNOWN_IMPORT"), "{out}");
    assert!(!out.contains("IMPORT_ALIAS"), "{out}");
    let _ = code;
}
