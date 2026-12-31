//! Documentation is checked like code: every relative link resolves, and every
//! `.md` in the tree is reachable from `README.md`.
//!
//! The reason is the same as for `cli_inventory.rs`: a document that nothing
//! points to, or that points at a file which no longer exists, has already
//! started to rot — and a stale document is worse than a missing one, because it
//! reads like an answer. Two files (`REVIEW.md`, `REVIEW-FINDINGS.md`) were
//! removed because every finding in them had become a closed `D-xx` record; this
//! test is what keeps that cleanup from being undone one paragraph at a time.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

/// Lines inside ``` fences and spans inside `` `…` `` are not links: the
/// specification writes call syntax as `read[T](off)`, which is not a link to
/// `off`.
fn link_targets(text: &str) -> Vec<(usize, String)> {
    let mut out = Vec::new();
    let mut fenced = false;
    for (i, line) in text.lines().enumerate() {
        if line.trim_start().starts_with("```") {
            fenced = !fenced;
            continue;
        }
        if fenced {
            continue;
        }
        let mut code = false;
        let mut kept = String::with_capacity(line.len());
        for ch in line.chars() {
            if ch == '`' {
                code = !code;
                continue;
            }
            if !code {
                kept.push(ch);
            }
        }
        let mut rest = kept.as_str();
        while let Some(open) = rest.find("](") {
            let tail = &rest[open + 2..];
            let Some(close) = tail.find(')') else { break };
            out.push((i + 1, tail[..close].to_string()));
            rest = &tail[close..];
        }
    }
    out
}

/// A target is nothing to check when it is absolute, an anchor, or not a file.
fn local_target(target: &str) -> Option<&str> {
    if target.starts_with("http://")
        || target.starts_with("https://")
        || target.starts_with("mailto:")
        || target.starts_with('#')
    {
        return None;
    }
    let path = target.split('#').next().unwrap_or("");
    if path.is_empty() {
        None
    } else {
        Some(path)
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .expect("the test runs inside a checkout")
}

fn markdown_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .unwrap_or_else(|e| panic!("{}: {e}", dir.display()))
        .map(|e| e.expect("readable entry").path())
        .collect();
    entries.sort();
    for path in entries {
        let name = path.file_name().and_then(|n| n.to_str()).unwrap_or("");
        if path.is_dir() {
            // `target/` is build output; a dotted directory is not documentation.
            if name != "target" && !name.starts_with('.') {
                markdown_files(&path, out);
            }
        } else if path.extension().and_then(|e| e.to_str()) == Some("md") {
            out.push(path);
        }
    }
}

/// Every link to a local file names a file that exists.
#[test]
fn every_relative_link_resolves() {
    let root = repo_root();
    let mut docs = Vec::new();
    markdown_files(&root, &mut docs);

    let mut broken = Vec::new();
    for doc in &docs {
        let text = std::fs::read_to_string(doc).expect("a markdown file is text");
        let dir = doc.parent().expect("a file has a directory");
        for (line, target) in link_targets(&text) {
            let Some(path) = local_target(&target) else {
                continue;
            };
            if !dir.join(path).exists() {
                let document = doc.strip_prefix(&root).unwrap_or(doc).display();
                broken.push(format!("{}:{line}: {target}", document));
            }
        }
    }
    assert!(broken.is_empty(), "dangling links:\n{}", broken.join("\n"));
}

/// Every document is reachable from the README, so nothing is written into a
/// corner and then forgotten.
#[test]
fn every_document_is_reachable_from_the_readme() {
    let root = repo_root();
    let mut docs = Vec::new();
    markdown_files(&root, &mut docs);

    let mut edges: BTreeMap<PathBuf, BTreeSet<PathBuf>> = BTreeMap::new();
    for doc in &docs {
        let text = std::fs::read_to_string(doc).expect("a markdown file is text");
        let dir = doc.parent().expect("a file has a directory");
        let mut next = BTreeSet::new();
        for (_, target) in link_targets(&text) {
            let Some(path) = local_target(&target) else {
                continue;
            };
            let Ok(canonical) = dir.join(path).canonicalize() else {
                continue;
            };
            if canonical.extension().and_then(|e| e.to_str()) == Some("md") {
                next.insert(canonical);
            }
        }
        let path = doc.canonicalize().expect("a document exists");
        edges.insert(path, next);
    }

    let readme = root
        .join("README.md")
        .canonicalize()
        .expect("README exists");
    let mut seen = BTreeSet::from([readme.clone()]);
    let mut queue = vec![readme];
    while let Some(doc) = queue.pop() {
        for next in edges.get(&doc).into_iter().flatten() {
            if seen.insert(next.clone()) {
                queue.push(next.clone());
            }
        }
    }

    let mut orphans = Vec::new();
    for doc in &docs {
        let path = doc.canonicalize().expect("a document exists");
        if !seen.contains(&path) {
            let name = path.strip_prefix(&root).unwrap_or(&path);
            orphans.push(name.display().to_string());
        }
    }
    assert!(
        orphans.is_empty(),
        "documents nothing links to (link them from README.md or delete them):\n{}",
        orphans.join("\n")
    );
}

/// `docs/tools/DIAGNOSTICS.md` is generated from `lattice_tool::explain::TABLE`: the
/// table in the document must be exactly `explain::markdown()`, row for row.
/// A code whose meaning changes in the table but not in the document (or a row
/// on one side only) fails here, so prose cannot drift from the checker.
#[test]
fn the_code_table_matches_the_explanation_module() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/tools/DIAGNOSTICS.md");
    let doc = std::fs::read_to_string(&path).expect("read docs/tools/DIAGNOSTICS.md");
    let generated = lattice_tool::explain::markdown();
    assert!(
        doc.contains(&generated),
        "docs/tools/DIAGNOSTICS.md does not contain the table generated from \
         `lattice-tool/src/explain.rs`; regenerate it from `explain::markdown()`"
    );
}
