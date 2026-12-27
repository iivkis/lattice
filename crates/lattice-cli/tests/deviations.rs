//! The index at the top of `DEVIATIONS.md` is a claim about the entries below
//! it, so it is checked instead of maintained by hand.
//!
//! The rule the file states is “one deviation — one record”, and the record's
//! status is the word in its heading: `**закрыто**`, `**частично**`,
//! `**не сделано**`, `**осознанно**`. Closing a record without touching the
//! index used to be silent — the header negotiated with itself and the table
//! stayed wrong for weeks. Now it is a failing test.

const DOC: &str = include_str!("../../../DEVIATIONS.md");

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
    DOC.lines().filter_map(heading_status).collect()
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
    for line in DOC.lines() {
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
