//! The subcode vocabulary is a published surface (`lat check --json` prints it),
//! so it is enumerated in `lattice_ast::subcodes::ALL` instead of being invented
//! as a free string at each construction site. This test holds the two sides
//! together, in both directions: every literal a construction site passes must
//! be registered, and every registered name must be passed somewhere.
//!
//! Limitation, stated rather than hidden: a site that passes the subcode through
//! a variable (`let sub = if … { "MANIFEST" } else { … }; …with_subcode(sub)`)
//! is not enumerated here. `settings.rs` is the one such family left; it is
//! covered by the malformed-manifest tests in `tests/manifest.rs` and recorded
//! in D-89. The check is never at run time: a diagnostic reports a broken
//! program and must not panic instead.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

/// Construction sites whose first argument (or the argument after the code) is
/// the subcode.
const SITES: &[&str] = &[".with_subcode(", "tool_diagnostic(", "PkgError::new("];

fn workspace_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let entries = std::fs::read_dir(dir).unwrap_or_else(|e| panic!("read {}: {e}", dir.display()));
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            rs_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(path);
        }
    }
}

/// The first all-caps string literal within a short window after each site.
///
/// `with_subcode("X")`, `tool_diagnostic(code, "X", …)` and
/// `PkgError::new(code, "X", …)` pass the subcode as their first string
/// literal; the window covers the newline a long call puts before it.
fn literals_after(text: &str, site: &str) -> Vec<String> {
    let mut found = Vec::new();
    let mut rest = text;
    while let Some(i) = rest.find(site) {
        rest = &rest[i + site.len()..];
        let mut cut = rest.len().min(400);
        while !rest.is_char_boundary(cut) {
            cut -= 1;
        }
        let mut chars = rest[..cut].chars();
        while let Some(c) = chars.next() {
            if c != '"' {
                continue;
            }
            let mut lit = String::new();
            loop {
                match chars.next() {
                    Some('"') | None => break,
                    Some(c) => lit.push(c),
                }
            }
            if !lit.is_empty()
                && lit
                    .chars()
                    .all(|c| c.is_ascii_uppercase() || c.is_ascii_digit() || c == '_')
            {
                found.push(lit);
            }
            break;
        }
    }
    found
}

#[test]
fn every_subcode_literal_is_registered_and_every_registered_name_is_used() {
    let mut files = Vec::new();
    rs_files(&workspace_root().join("crates"), &mut files);
    let mut used = BTreeSet::new();
    for path in &files {
        // These name the vocabulary; they do not use it.
        if path.ends_with("lattice-ast/src/subcodes.rs") || path.ends_with("tests/subcodes.rs") {
            continue;
        }
        let text = std::fs::read_to_string(path).expect("read source");
        for site in SITES {
            used.extend(literals_after(&text, site));
        }
    }

    let registered: BTreeSet<String> = lattice_ast::subcodes::ALL
        .iter()
        .map(|s| s.to_string())
        .collect();
    let unregistered: Vec<&String> = used.difference(&registered).collect();
    let unused: Vec<&String> = registered.difference(&used).collect();
    assert!(
        unregistered.is_empty(),
        "subcodes constructed but not in `lattice_ast::subcodes::ALL`: {unregistered:?}"
    );
    assert!(
        unused.is_empty(),
        "subcodes in `lattice_ast::subcodes::ALL` that nothing constructs: {unused:?}"
    );
    assert!(
        registered.len() > 100,
        "the sweep found only {} subcodes; the scanner is broken",
        registered.len()
    );
}
