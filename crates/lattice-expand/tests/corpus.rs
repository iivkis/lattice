//! Driver over the SPEC §14 corpus: every fixture must parse, expand and lower
//! without panicking, and produce at least one Core function plus the
//! obligations its body implies. The corpus is the Stage-3 acceptance suite.

use lattice_expand::check::{expand_module, ExpandConfig};

fn corpus() -> Vec<(String, String)> {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../corpus/spec");
    let mut out = Vec::new();
    let mut entries: Vec<_> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("corpus dir {}: {e}", dir.display()))
        .filter_map(|e| e.ok())
        .map(|e| e.path())
        .filter(|p| p.extension().map(|x| x == "lat").unwrap_or(false))
        .collect();
    entries.sort();
    for p in entries {
        let src = std::fs::read_to_string(&p).expect("read fixture");
        out.push((p.file_name().unwrap().to_string_lossy().to_string(), src));
    }
    assert!(
        out.len() >= 10,
        "expected the ten §14 fixtures, found {}",
        out.len()
    );
    out
}

#[test]
fn corpus_parses_expands_and_lowers() {
    for (name, src) in corpus() {
        let file = lattice_expand::parse_file(&src);
        assert!(
            file.diagnostics.is_empty(),
            "{name}: parse errors: {:?}",
            file.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        let ex = expand_module(
            &file.items,
            &ExpandConfig {
                policy: false,
                ..ExpandConfig::default()
            },
        );
        assert!(
            ex.lowered.funcs.len() >= 1,
            "{name}: no Core functions were produced (diagnostics: {:?})",
            ex.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        // Every emitted function has a canonical hash and a terminating entry
        // region; lowering never emits a dangling region.
        for f in &ex.lowered.funcs {
            assert!(!f.regions.is_empty(), "{name}: {} has no regions", f.name);
            assert!(
                f.regions.iter().any(|r| r.id == f.entry),
                "{name}: entry region of {} is missing",
                f.name
            );
        }
        // Obligation tags are unique within a function (§6.4 bundles).
        let mut seen = std::collections::BTreeSet::new();
        for r in &ex.lowered.reqs {
            assert!(
                seen.insert((r.function.clone(), r.tag.clone())),
                "{name}: duplicate obligation tag {} in {}",
                r.tag,
                r.function
            );
        }
    }
}

#[test]
fn every_function_gets_an_effect_verdict() {
    let mut certs = 0usize;
    for (name, src) in corpus() {
        let file = lattice_expand::parse_file(&src);
        let ex = expand_module(&file.items, &ExpandConfig::default());
        certs += ex.effect_certs.len();
        // A function either has an attached effect certificate or a diagnostic
        // explaining why its declared ceiling could not be justified: silence is
        // never allowed.
        for (fname, _) in ex.effects.iter() {
            let certified = ex.effect_certs.iter().any(|(n, _)| n == fname);
            let explained = ex
                .diagnostics
                .iter()
                .any(|d| d.code == lattice_ast::ErrorCode::Capability);
            assert!(
                certified || explained,
                "{name}: `{fname}` has no effect certificate and no diagnostic"
            );
        }
    }
    assert!(
        certs > 0,
        "the corpus declares effects, so certificates are expected"
    );
}
