//! The index at the top of `DEVIATIONS.md` is a claim about the entries below
//! it, so it is checked instead of maintained by hand. Closed top-level
//! records live in `docs/archive/DEVIATIONS-CLOSED.md`; the index lists only
//! the open entries that remain in the main file.
//!
//! The rule the file states is “one deviation — one record”, and the record's
//! status is the word in its heading: `**закрыто**`, `**частично**`,
//! `**не сделано**`, `**осознанно**`. Closing a record without touching the
//! index used to be silent — the header negotiated with itself and the table
//! stayed wrong for weeks. Now it is a failing test.

const DOC: &str = include_str!("../../../DEVIATIONS.md");

/// Closed top-level records, split out of the main registry so that it stays
/// a list of open work instead of an ever-growing chronicle.
const ARCHIVE: &str = include_str!("../../../docs/archive/DEVIATIONS-CLOSED.md");

const STATUSES: [&str; 4] = ["закрыто", "частично", "не сделано", "осознанно"];

/// The open entries are listed in three tables, one per status, headed by the
/// capitalised word: `### Не сделано (12)`.
const OPEN: [(&str, &str); 3] = [
    ("не сделано", "Не сделано"),
    ("частично", "Частично"),
    ("осознанно", "Осознанно"),
];

/// `## D-76 — … — **закрыто**` → `Some("D-76")`; anything else → `None`.
fn heading_number(line: &str) -> Option<&str> {
    let rest = line
        .strip_prefix("## ")
        .or_else(|| line.strip_prefix("### "))?;
    let number = rest.split(' ').next()?;
    let digits = number.strip_prefix("D-")?;
    if !digits.starts_with(|c: char| c.is_ascii_digit()) {
        return None;
    }
    Some(number)
}

/// `## D-76 — title — **закрыто** (details)` → `("D-76", "закрыто")`.
fn heading_status(line: &str) -> Option<(String, &'static str)> {
    let number = heading_number(line)?;
    let status = STATUSES
        .into_iter()
        .find(|s| line.contains(&format!("— **{s}**")))?;
    Some((number.to_string(), status))
}

/// The `n` in `### <status> (n)`: the heading makes a claim about its own table,
/// and that claim drifts exactly like the rows did (`(29)` over thirty rows went
/// unnoticed until the files were recounted by hand).
fn index_declared(text: &str, heading: &str) -> usize {
    let marker = format!("### {heading} (");
    let start = text
        .find(&marker)
        .unwrap_or_else(|| panic!("DEVIATIONS.md has no `### {heading}` index table"));
    let rest = &text[start + marker.len()..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits
        .parse()
        .unwrap_or_else(|_| panic!("`### {heading} (…)` has no count in its heading"))
}

/// The rows of the `### <status> (n)` table, in order.
fn index_rows(text: &str, heading: &str) -> Vec<String> {
    let start = text
        .find(&format!("### {heading} ("))
        .unwrap_or_else(|| panic!("DEVIATIONS.md has no `### {heading}` index table"));
    let body = &text[start..];
    let end = body.find("\n### ").unwrap_or(body.len());
    body[..end]
        .lines()
        .filter(|line| line.starts_with("| D-"))
        .map(|line| {
            line.trim_start_matches("| ")
                .split(' ')
                .next()
                .expect("a row starts with its number")
                .to_string()
        })
        .collect()
}

fn entries() -> Vec<(String, &'static str)> {
    DOC.lines()
        .chain(ARCHIVE.lines())
        .filter_map(heading_status)
        .collect()
}

#[test]
fn every_entry_has_one_of_the_four_statuses() {
    let entries = entries();
    assert!(
        entries.len() > 70,
        "expected the whole log, parsed {} entries",
        entries.len()
    );

    let mut seen = std::collections::BTreeSet::new();
    for (number, _) in &entries {
        assert!(seen.insert(number.clone()), "duplicate entry {number}");
    }

    // A heading with a bold tail that is not one of the four words is invisible
    // to the index, which is exactly how a record goes missing.
    for line in DOC.lines().chain(ARCHIVE.lines()) {
        let Some(number) = heading_number(line) else {
            continue;
        };
        assert!(
            STATUSES
                .iter()
                .any(|s| line.contains(&format!("— **{s}**"))),
            "{number}: the heading must end in one of {STATUSES:?}:\n{line}"
        );
    }
}

#[test]
fn the_index_lists_exactly_the_open_entries() {
    for (status, heading) in OPEN {
        let expected: Vec<String> = entries()
            .into_iter()
            .filter(|(_, s)| *s == status)
            .map(|(number, _)| number)
            .collect();
        let listed = index_rows(DOC, heading);
        let mut missing: Vec<&String> = expected.iter().filter(|n| !listed.contains(n)).collect();
        let mut extra: Vec<&String> = listed.iter().filter(|n| !expected.contains(n)).collect();
        missing.sort();
        extra.sort();
        assert!(
            missing.is_empty() && extra.is_empty(),
            "the `{status}` index and the headings disagree: missing {missing:?}, extra {extra:?}"
        );
        assert!(
            !listed.is_empty(),
            "the `{status}` table is empty — update or remove it"
        );
        let declared = index_declared(DOC, heading);
        assert_eq!(
            declared,
            listed.len(),
            "`### {heading} ({declared})` counts its rows wrong: it lists {}",
            listed.len()
        );
    }
}

/// Closed records are history and stay out of the index; this is the other half
/// of the same rule, so a stale row cannot hide in a closed heading.
#[test]
fn closed_entries_are_not_listed_as_open() {
    let closed: Vec<String> = entries()
        .into_iter()
        .filter(|(_, status)| *status == "закрыто")
        .map(|(number, _)| number)
        .collect();
    for (status, heading) in OPEN {
        for row in index_rows(DOC, heading) {
            assert!(
                !closed.contains(&row),
                "{row} is closed but still listed under `{status}`"
            );
        }
    }
}

/// The archive holds every closed top-level record: a closed `## D-…` heading
/// still standing in the main file means the split was not finished, and an
/// open heading in the archive means a record was archived by mistake.
/// (`### D-01.1`-style sub-records inside an open record are part of its body
/// and stay where they are.)
#[test]
fn closed_top_level_records_live_only_in_the_archive() {
    for line in DOC.lines() {
        if line.starts_with("## ") {
            if let Some((number, status)) = heading_status(line) {
                assert!(
                    status != "закрыто",
                    "{number} is closed but still in DEVIATIONS.md; \
                     move it to docs/archive/DEVIATIONS-CLOSED.md"
                );
            }
        }
    }
    for line in ARCHIVE.lines() {
        if line.starts_with("## ") {
            if let Some((number, status)) = heading_status(line) {
                assert_eq!(status, "закрыто", "{number} in the archive is not closed");
            }
        }
    }
}

/// The same three counts are quoted in `README.md` and `STATUS.md` ("46 открытых
/// записей: 10 «не сделано», 30 «частично», 6 «осознанно»"). Those sentences
/// drifted to `11/28` while the index said `10/30`, so they are checked too: the
/// phrase is the claim, and the index is its source.
#[test]
fn the_open_counts_quoted_in_the_docs_match_the_index() {
    let count = |heading: &str| index_rows(DOC, heading).len();
    let phrase = format!(
        "{} «не сделано», {} «частично», {} «осознанно»",
        count("Не сделано"),
        count("Частично"),
        count("Осознанно")
    );
    for (name, text) in [
        ("README.md", include_str!("../../../README.md")),
        ("STATUS.md", include_str!("../../../STATUS.md")),
    ] {
        assert!(
            text.contains(&phrase),
            "{name} must quote the open entries as the index counts them: `{phrase}`"
        );
    }
}
