//! §12.4 examples as files (D-131 Ф1).
//!
//! An example used to be a full `.lat` program embedded as a raw string inside
//! `#[example(r#"…"#)]` in `stdlib/`. That made the editor blind to it, forced
//! raw-string escaping into the formatter (D-130), and gave no way to execute
//! it as a program. The file form mirrors the item's §13 path under `examples/`:
//!
//! ```text
//! examples/core/numeric/is_even.lat
//! examples/std/ser/json/to_json.lat
//! ```
//!
//! with a double binding checked by the audit: the path mirrors the item, and
//! the first two lines say `//! example: <path>` and `//! expect: exit 0`.
//!
//! `extract` is byte-safe: it scans raw-string attributes on the source bytes
//! and deletes only the attribute's byte span, with no textual normalisation of
//! the example body (D-129).

use std::path::{Path, PathBuf};

/// Header lines prepended to every extracted example file.
pub const HEADER: &str = "//! example: {path}\n//! expect: exit 0\n";

/// The file path for an item's §13 path (`std::ser::json::to_json`).
pub fn file_for(examples: &Path, path: &str) -> PathBuf {
    let mut p = examples.to_path_buf();
    for segment in path.split("::") {
        p.push(segment);
    }
    p.set_extension("lat");
    p
}

/// Load the program body of an example file, stripping the `//!` header lines.
/// Returns `None` when the file does not exist.
pub fn load(examples: &Path, path: &str) -> Option<String> {
    let bytes = std::fs::read(file_for(examples, path)).ok()?;
    let text = String::from_utf8_lossy(&bytes);
    let mut lines = text.split_inclusive('\n');
    let first = lines.next()?;
    let second = lines.next()?;
    if !first.starts_with("//! example: ") || !second.starts_with("//! expect: ") {
        return None;
    }
    Some(lines.collect::<String>())
}

/// Verify the double binding of an example file: the `//! example:` directive
/// names exactly `path`, and an `//! expect:` directive is present.
pub fn check_header(examples: &Path, path: &str) -> Result<(), String> {
    let file = file_for(examples, path);
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let mut lines = text.lines();
    match (lines.next(), lines.next()) {
        (Some(a), Some(b))
            if a == format!("//! example: {path}") && b.starts_with("//! expect: ") =>
        {
            Ok(())
        }
        _ => Err(format!(
            "{}: expected `//! example: {path}` and `//! expect: …` header lines",
            file.display()
        )),
    }
}

/// One `#[example(r#"…"#)]` attribute located in a stdlib source file.
struct Located {
    start: usize,
    end: usize,
    body: String,
}

/// Scan source bytes for `#[example(<raw string>)]` attributes. Byte-based so
/// escapes and CRLF inside the raw string survive untouched (D-129).
fn scan_attributes(src: &str) -> Vec<Located> {
    let mut out = Vec::new();
    let bytes = src.as_bytes();
    let mut i = 0usize;
    while let Some(rel) = src[i..].find("#[example(") {
        let start = i + rel;
        let mut at = start + "#[example(".len();
        // Skip whitespace before the raw string literal.
        while at < bytes.len() && bytes[at].is_ascii_whitespace() {
            at += 1;
        }
        if at >= bytes.len() || bytes[at] != b'r' {
            i = start + 1;
            continue;
        }
        at += 1;
        let mut hashes = 0usize;
        while at < bytes.len() && bytes[at] == b'#' {
            hashes += 1;
            at += 1;
        }
        if at >= bytes.len() || bytes[at] != b'"' {
            i = start + 1;
            continue;
        }
        at += 1;
        let terminator = format!("\"{}", "#".repeat(hashes));
        let Some(close_rel) = src[at..].find(&terminator) else {
            i = start + 1;
            continue;
        };
        let body = src[at..at + close_rel].to_string();
        at += close_rel + terminator.len();
        while at < bytes.len() && bytes[at].is_ascii_whitespace() {
            at += 1;
        }
        if at >= bytes.len() || bytes[at] != b')' {
            i = start + 1;
            continue;
        }
        at += 1;
        if at >= bytes.len() || bytes[at] != b']' {
            i = start + 1;
            continue;
        }
        at += 1;
        out.push(Located {
            start,
            end: at,
            body,
        });
        i = at;
    }
    out
}

fn collect_lat(root: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(root) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_lat(&path, out);
        } else if path.extension().is_some_and(|e| e == "lat") {
            out.push(path);
        }
    }
}

/// Move every inline `#[example]` from `stdlib` to `examples/<mirror>.lat`.
///
/// The extracted strings must match the parser-backed `stdlib_index` entries
/// one for one, in order; a mismatch refuses the migration rather than
/// silently dropping or duplicating an example. Returns the number moved.
pub fn extract(stdlib: &Path, examples: &Path) -> Result<usize, String> {
    let index = crate::stdlib_index::build(stdlib)?;
    let expected: Vec<&crate::stdlib_index::Entry> = index
        .entries
        .iter()
        .filter(|e| e.example.is_some())
        .collect();
    let mut files = Vec::new();
    collect_lat(stdlib, &mut files);
    files.sort();
    let mut found: Vec<(PathBuf, Located, String)> = Vec::new();
    for file in &files {
        let src = std::fs::read_to_string(file)
            .map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        for loc in scan_attributes(&src) {
            // The file path relative to `stdlib` minus `.lat` is the module.
            let rel = file.strip_prefix(stdlib).map_err(|e| e.to_string())?;
            let module = rel.with_extension("").to_string_lossy().replace('\\', "/");
            found.push((file.clone(), loc, module));
        }
    }
    if found.is_empty() {
        // Already migrated: nothing inline to move, so the extractor is a no-op.
        return Ok(0);
    }
    if found.len() != expected.len() {
        return Err(format!(
            "inline example count {} disagrees with stdlib_index ({})",
            found.len(),
            expected.len()
        ));
    }
    // Match each located attribute to its parser-backed entry by exact body
    // and module prefix, not by position: nested `mod` blocks are indexed in
    // their own order, which differs from the attribute order in the file.
    let mut remaining = expected.clone();
    let mut matched: Vec<(PathBuf, &Located, String)> = Vec::new();
    for (file, loc, module) in &found {
        let pos = remaining
            .iter()
            .position(|e| {
                e.example.as_deref() == Some(loc.body.as_str())
                    && (e.module == *module || e.module.starts_with(&format!("{module}/")))
            })
            .ok_or_else(|| {
                format!(
                    "{}: byte-scanned example body has no matching stdlib_index entry",
                    file.display()
                )
            })?;
        let entry = remaining.remove(pos);
        matched.push((file.clone(), loc, entry.path()));
    }
    // All checks passed: write the files first, then rewrite the stdlib sources.
    let mut by_file: std::collections::BTreeMap<PathBuf, Vec<&Located>> =
        std::collections::BTreeMap::new();
    for (file, loc, path) in &matched {
        let target = file_for(examples, path);
        if let Some(parent) = target.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
        }
        let content = format!("{}{}", HEADER.replace("{path}", path), loc.body);
        std::fs::write(&target, content)
            .map_err(|e| format!("cannot write {}: {e}", target.display()))?;
        check_header(examples, path)?;
        by_file.entry(file.clone()).or_default().push(*loc);
    }
    for (file, locs) in by_file {
        let src = std::fs::read_to_string(&file)
            .map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        let mut out = String::with_capacity(src.len());
        let mut cursor = 0usize;
        for loc in locs {
            out.push_str(&src[cursor..loc.start]);
            // Remove the attribute line and its trailing newline.
            cursor = loc.end;
            if src[cursor..].starts_with('\n') {
                cursor += 1;
            }
        }
        out.push_str(&src[cursor..]);
        std::fs::write(&file, out).map_err(|e| format!("cannot write {}: {e}", file.display()))?;
    }
    Ok(expected.len())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_raw_string_attribute_is_scanned_byte_safely() {
        let src = "/// doc\n#[example(r#\"use core::x;\npub fn main() -> i64 { 0 }\n\"#)]\npub fn f() {}\n";
        let found = scan_attributes(src);
        assert_eq!(found.len(), 1);
        assert_eq!(found[0].body, "use core::x;\npub fn main() -> i64 { 0 }\n");
        let stripped = format!("{}{}", &src[..found[0].start], &src[found[0].end + 1..]);
        assert_eq!(stripped, "/// doc\npub fn f() {}\n");
    }

    #[test]
    fn the_header_directive_is_checked() {
        let dir = crate::scratch::base().join(format!("lat-examples-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let path = "core::numeric::is_even";
        let file = file_for(&dir, path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(
            &file,
            format!(
                "{}pub fn main() -> i64 {{ 0 }}\n",
                HEADER.replace("{path}", path)
            ),
        )
        .unwrap();
        assert_eq!(check_header(&dir, path), Ok(()));
        assert_eq!(
            load(&dir, path).as_deref(),
            Some("pub fn main() -> i64 { 0 }\n")
        );
        assert!(check_header(&dir, "core::numeric::is_odd").is_err());
    }
}
