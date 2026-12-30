//! The published opcode surface must be executable surface.
//!
//! D-10 (2026-12-29) removed twelve phantom variants from `Op` — declarations
//! that `OPCODE_FAMILIES` published and no compiler stage could produce. Nothing
//! in the type system or in the test suite noticed them: an enum variant nobody
//! constructs costs no warning and no panic. This test is the missing notice. It
//! reads the two files that define the surface and asserts the invariant that
//! the removal restored:
//!
//! 1. every variant of `Op` is *erased* — it appears in `lattice-lir/src/erase.rs`
//!    — unless it is listed below as a spec-named gap with a reason;
//! 2. every `family` row of `OPCODE_FAMILIES` names something `Op::family` produces
//!    (`matmul` was the one row that did not, and it reached `lat mcp` clients);
//! 3. the family table has no duplicates.
//!
//! The intended failure mode is a name added to the TCB "for later". Add the
//! implementation, or add a line to `DECLARED_BUT_UNERASED` *and* to D-10.

const CORE: &str = include_str!("../../lattice-ast/src/core.rs");
const ERASE: &str = include_str!("../../lattice-lir/src/erase.rs");

/// Variants the spec names as lowering-internal forms that no lowering produces
/// yet. Each entry is a named gap in D-10, not a licence: the list may only
/// shrink. `arr_len_set` is `docs/spec/LATTICE_v3.0.6_SPEC.md:727` (`DynArr` repack);
/// `inject` is `:731`, the sum-injection dual of `project`, which *is* erased.
const DECLARED_BUT_UNERASED: &[&str] = &["ArrLenSet", "Inject"];

/// Variant names declared in `pub enum Op { … }`, in declaration order.
fn op_variants(core: &str) -> Vec<&str> {
    let open = "pub enum Op {";
    let start = core.find(open).expect("enum Op is declared") + open.len();
    let end = start + core[start..].find("\n}\n").expect("enum Op is closed");
    let mut out = Vec::new();
    for line in core[start..end].lines() {
        let rest = match line.strip_prefix("    ") {
            Some(rest) => rest,
            None => continue,
        };
        if rest.starts_with("//") || rest.starts_with(' ') {
            continue;
        }
        let name = &rest[..rest
            .find(|c: char| !(c.is_ascii_alphanumeric() || c == '_'))
            .unwrap_or(rest.len())];
        let tail = &rest[name.len()..];
        let capitalised = name.chars().next().is_some_and(|c| c.is_ascii_uppercase());
        if capitalised && (tail.starts_with(',') || tail.starts_with(" {")) {
            out.push(name);
        }
    }
    out
}

/// The `(variant, family)` pairs of the `Op::family` table, located by its
/// `"reduce"` arm — the one opcode §5 still carries after D-10.
fn op_families(core: &str) -> Vec<(&str, &str)> {
    let marker = core
        .find("=> \"reduce\"")
        .expect("Op::family names `reduce`");
    let start = core[..marker]
        .rfind("pub fn family(&self)")
        .expect("Op::family");
    let body = &core[start..];
    let end = body.find("\n    }\n").expect("Op::name is closed");
    let mut out = Vec::new();
    for line in body[..end].lines() {
        let line = line.trim();
        let (variant, rest) = match line.find(" => ") {
            Some(i) => (&line[..i], &line[i + 4..]),
            None => continue,
        };
        let variant = variant.split([' ', '{']).next().unwrap_or("");
        if !variant
            .chars()
            .next()
            .is_some_and(|c| c.is_ascii_uppercase())
        {
            continue;
        }
        if let (Some(a), Some(b)) = (rest.find('"'), rest.rfind('"')) {
            if b > a {
                out.push((variant, &rest[a + 1..b]));
            }
        }
    }
    out
}

/// Every `family: "…"` string in `OPCODE_FAMILIES`.
fn family_rows(core: &str) -> Vec<&str> {
    let needle = "family: \"";
    let mut out = Vec::new();
    let mut at = 0;
    while let Some(i) = core[at..].find(needle) {
        let begin = at + i + needle.len();
        let len = core[begin..].find('"').expect("family string is closed");
        out.push(&core[begin..begin + len]);
        at = begin + len;
    }
    out
}

#[test]
fn extraction_still_sees_core() {
    // Guards the guard: if `core.rs` is reshaped, the parsers above must fail
    // loudly rather than vacuously pass on empty input.
    assert!(op_variants(CORE).len() > 50, "parsed too few `Op` variants");
    assert!(
        op_families(CORE).len() > 50,
        "parsed too few `Op::family` arms"
    );
    assert!(family_rows(CORE).len() > 30, "parsed too few family rows");
}

#[test]
fn every_op_variant_is_erased_or_declared() {
    let unerased: Vec<&str> = op_variants(CORE)
        .into_iter()
        .filter(|v| !DECLARED_BUT_UNERASED.contains(v))
        .filter(|v| {
            [" ", "\n", " {"]
                .iter()
                .all(|sep| !ERASE.contains(&format!("{v}{sep}")))
        })
        .collect();

    assert!(
        unerased.is_empty(),
        "Op variants that no erasure arm mentions (phantom TCB surface, D-10): {unerased:?}. \
         Implement the erasure, or record the gap in `DECLARED_BUT_UNERASED` and in D-10.",
    );
}

#[test]
fn every_op_variant_has_a_name() {
    let named: Vec<&str> = op_families(CORE).into_iter().map(|(v, _)| v).collect();
    let unnamed: Vec<&str> = op_variants(CORE)
        .into_iter()
        .filter(|v| !named.contains(v))
        .collect();
    assert!(
        unnamed.is_empty(),
        "Op variants with no `family()` arm: {unnamed:?}"
    );
}

#[test]
fn every_family_row_names_a_real_op() {
    let names: Vec<&str> = op_families(CORE).into_iter().map(|(_, f)| f).collect();
    let phantom: Vec<&str> = family_rows(CORE)
        .into_iter()
        .filter(|r| !names.contains(r))
        .collect();
    assert!(
        phantom.is_empty(),
        "OPCODE_FAMILIES rows for families no `Op::family` produces (published phantom \
         surface, D-10): {phantom:?}"
    );
}

#[test]
fn family_rows_are_unique() {
    let mut seen = std::collections::BTreeSet::new();
    let dups: Vec<&str> = family_rows(CORE)
        .into_iter()
        .filter(|r| !seen.insert(*r))
        .collect();
    assert!(dups.is_empty(), "duplicate family rows: {dups:?}");
}

#[test]
fn the_declared_gap_list_has_no_stale_entries() {
    let variants = op_variants(CORE);
    let stale: Vec<&str> = DECLARED_BUT_UNERASED
        .iter()
        .copied()
        .filter(|v| !variants.contains(v))
        .collect();
    assert!(
        stale.is_empty(),
        "stale allowlist entries (the variant is gone): {stale:?}"
    );
}
