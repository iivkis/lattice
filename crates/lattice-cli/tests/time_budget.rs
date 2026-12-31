//! **No operation may be allowed to run for more than 300 s.** That is a norm,
//! not a setting (2026-12-28), and a norm that lives only in prose is exactly how
//! the old 900 s limits survived: `scripts/gates.sh` gave every compiling step
//! fifteen minutes, the CI job carried `timeout-minutes: 15`, and a cold compile
//! was indistinguishable from a hang for a quarter of an hour.
//!
//! So the limits are read out of the files that carry them and compared to the
//! ceiling. Comments are skipped on purpose: the prose explaining *why* the limit
//! moved quotes the old numbers, and those quotes are the argument, not a limit.
//!
//! What the numbers are, measured on two cores (`docs/perf/BENCH.md` §2.30 and
//! `STATUS.md`): a full gate run 96 s, the CI job 87 s, and the slowest single
//! operation in the repository — `cargo test --workspace --all-targets` from an
//! empty `target/` — 151 s (87 s of `rustc`, 64 s of running). The ceiling is
//! twice the slowest thing there is.

/// Five minutes. Every limit below is compared against it.
const CEILING: u64 = 300;

/// `timeout 900`, `timeout-minutes: 15`, `GATE_SLOW_TIMEOUT:-900` — the three
/// spellings a limit takes in this repository.
fn limits(line: &str) -> Vec<u64> {
    fn digits_after(line: &str, pat: &str) -> Vec<u64> {
        let mut out = Vec::new();
        let mut rest = line;
        while let Some(i) = rest.find(pat) {
            let after = &rest[i + pat.len()..];
            let num: String = after.chars().take_while(|c| c.is_ascii_digit()).collect();
            if let Ok(v) = num.parse::<u64>() {
                out.push(v);
            }
            rest = after;
        }
        out
    }
    let mut out = Vec::new();
    // `timeout-minutes: N` is minutes; everything else is seconds.
    for v in digits_after(line, "timeout-minutes:") {
        out.push(v * 60);
    }
    for v in digits_after(line, "timeout ") {
        out.push(v);
    }
    for pat in ["GATE_TIMEOUT:-", "GATE_SLOW_TIMEOUT:-", "GATE_CEILING:-"] {
        out.extend(digits_after(line, pat));
    }
    out
}

/// Every limit in `text` is at or under the ceiling.
fn check(what: &str, text: &str) {
    for (n, line) in text.lines().enumerate() {
        let trimmed = line.trim_start();
        if trimmed.starts_with('#') {
            continue; // the prose that explains the limit quotes the old one
        }
        for limit in limits(line) {
            assert!(
                limit <= CEILING,
                "{what}:{}: `{}` allows {limit}s, and no operation may exceed {CEILING}s",
                n + 1,
                trimmed
            );
        }
    }
}

#[test]
fn the_gate_set_never_allows_more_than_the_ceiling() {
    check(
        "scripts/gates.sh",
        include_str!("../../../scripts/gates.sh"),
    );
}

#[test]
fn ci_never_allows_more_than_the_ceiling() {
    check(
        ".github/workflows/ci.yml",
        include_str!("../../../.github/workflows/ci.yml"),
    );
}

/// The gate script must also *refuse* a limit a caller passes: a ceiling that is
/// only a default is a suggestion. The refusal is the line with `CEILING`, and the
/// comparison it makes is the one asserted here.
#[test]
fn the_gate_set_refuses_a_limit_above_the_ceiling() {
    let text = include_str!("../../../scripts/gates.sh");
    assert!(
        text.contains("if [ \"$limit\" -gt \"$CEILING\" ]"),
        "scripts/gates.sh no longer refuses a per-step limit above the ceiling"
    );
    assert!(
        text.contains("CEILING=${GATE_CEILING:-300}"),
        "scripts/gates.sh no longer pins the ceiling at 300 s"
    );
}

/// `AGENTS.md` is where an agent reads how to work here, so the rule is checked
/// to be stated there rather than assumed.
#[test]
fn the_rule_is_written_down_where_an_agent_reads_it() {
    let text = include_str!("../../../AGENTS.md");
    assert!(
        text.contains("300 с на любую операцию"),
        "AGENTS.md does not state the 300 s ceiling"
    );
}
