//! D-131 end state: the library's examples are files under `examples/`, and the
//! language has no inline `#[example]` attribute left to write them in.
//!
//! The extractor that moved them is gone — it had done its one job, and keeping
//! it would keep a second way to write an example alive. What remains is the
//! guard: no inline attribute in the library sources, every example file names
//! the item it mirrors, and the index reads them all.

use std::path::{Path, PathBuf};

fn workspace() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn lat_files(dir: &Path, out: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).unwrap().flatten() {
        let path = entry.path();
        if path.is_dir() {
            lat_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "lat") {
            out.push(path);
        }
    }
}

#[test]
fn the_library_has_no_inline_examples_and_every_example_file_is_bound() {
    let root = workspace();
    let stdlib = root.join("stdlib");
    let examples = root.join("examples");

    let mut sources = Vec::new();
    lat_files(&stdlib, &mut sources);
    for file in &sources {
        let text = std::fs::read_to_string(file).unwrap();
        assert!(
            !text.contains("#[example("),
            "{} still carries an inline `#[example]`; the program belongs in examples/",
            file.display()
        );
    }

    let index = lattice_tool::stdlib_index::build(&stdlib).expect("stdlib index");
    let mut checked = 0usize;
    for entry in index.entries.iter().filter(|e| e.example.is_some()) {
        lattice_tool::examples::check_header(&examples, &entry.path())
            .unwrap_or_else(|e| panic!("{e}"));
        checked += 1;
    }
    assert!(
        checked >= 90,
        "expected the library's example files, got {checked}"
    );
}
