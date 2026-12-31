//! D-131 Ф1 migration guard: stdlib examples are files under `examples/`, not
//! raw strings inside `#[example(...)]` attributes.
//!
//! Set `LAT_EXTRACT_EXAMPLES=1` once to run the byte-safe extractor over the
//! stdlib; the normal test asserts the migrated state is complete and that
//! re-running the extractor is a no-op.

use std::path::Path;

fn workspace() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
}

#[test]
fn stdlib_examples_are_files_with_checked_headers() {
    let stdlib = workspace().join("stdlib");
    let examples = workspace().join("examples");
    if std::env::var_os("LAT_EXTRACT_EXAMPLES").is_some() {
        let moved =
            lattice_tool::examples::extract(&stdlib, &examples).expect("extract stdlib examples");
        assert!(moved > 0, "no inline examples left to extract");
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
    assert_eq!(
        lattice_tool::examples::extract(&stdlib, &examples).expect("idempotent extract"),
        0,
        "an inline #[example] remained in stdlib"
    );
}
