//! §12.4 examples as files (D-131).
//!
//! An example is a complete `.lat` program whose `main` returns the documented
//! answer. It lives beside the library, not inside it: the file for an item at
//! §13 path `std::ser::json::to_json` is
//!
//! ```text
//! examples/std/ser/json/to_json.lat
//! ```
//!
//! and begins with two header lines that the audit verifies:
//!
//! ```text
//! //! example: std::ser::json::to_json
//! //! expect: exit 0
//! ```
//!
//! `example:` must name the item the file mirrors; `expect: exit N` says that
//! `main` returns `N` — the value `lat run` prints as the result line. The
//! language no longer has an `#[example]` attribute (D-131 Ф3): an inline
//! example is a parse error, and the file is the only form.

use std::path::{Path, PathBuf};

/// The file path for an item's §13 path (`std::ser::json::to_json`).
pub fn file_for(examples: &Path, path: &str) -> PathBuf {
    let mut p = examples.to_path_buf();
    for segment in path.split("::") {
        p.push(segment);
    }
    p.set_extension("lat");
    p
}

/// The `expect: exit N` answer in a file's second header line.
///
/// Errors name what the header should say, so a malformed header is reported
/// as a header problem rather than as a failed run.
pub fn expectation(text: &str) -> Result<i128, String> {
    let line = text.lines().nth(1).unwrap_or_default();
    line.strip_prefix("//! expect: exit ")
        .and_then(|n| n.trim().parse::<i128>().ok())
        .ok_or_else(|| format!("second line must be `//! expect: exit N`, got `{line}`"))
}

/// Verify the double binding of an example file: the first header line names
/// exactly `path`, and the second states the expected answer, which is returned.
pub fn check_header(examples: &Path, path: &str) -> Result<i128, String> {
    let file = file_for(examples, path);
    let text = std::fs::read_to_string(&file).map_err(|e| format!("{}: {e}", file.display()))?;
    let first = text.lines().next().unwrap_or_default();
    if first != format!("//! example: {path}") {
        return Err(format!(
            "{}: first line must be `//! example: {path}`, got `{first}`",
            file.display()
        ));
    }
    expectation(&text).map_err(|e| format!("{}: {e}", file.display()))
}

/// The program body of an example file: its text without the two header lines.
/// `None` when the file does not exist.
pub fn load(examples: &Path, path: &str) -> Option<String> {
    let text = std::fs::read_to_string(file_for(examples, path)).ok()?;
    let mut lines = text.split_inclusive('\n');
    lines.next()?;
    lines.next()?;
    Some(lines.collect::<String>())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_expectation_is_read_from_the_second_header_line() {
        assert_eq!(
            expectation("//! example: a::b\n//! expect: exit 0\nfn main() {}\n"),
            Ok(0)
        );
        assert_eq!(
            expectation("//! example: a::b\n//! expect: exit -3\n"),
            Ok(-3)
        );
        assert!(expectation("//! example: a::b\nfn main() {}\n").is_err());
        assert!(expectation("//! example: a::b\n//! expect: exit x\n").is_err());
    }

    #[test]
    fn the_header_and_the_body_round_trip() {
        let dir = crate::scratch::base().join(format!("lat-examples-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let path = "core::numeric::is_even";
        let file = file_for(&dir, path);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(
            &file,
            format!("//! example: {path}\n//! expect: exit 0\npub fn main() -> i64 {{ 0 }}\n"),
        )
        .unwrap();
        assert_eq!(check_header(&dir, path), Ok(0));
        assert_eq!(
            load(&dir, path).as_deref(),
            Some("pub fn main() -> i64 { 0 }\n")
        );
        // A file that names a different item is not a valid example of this one.
        assert!(check_header(&dir, "core::numeric::is_odd").is_err());
    }
}
