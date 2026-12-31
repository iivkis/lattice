//! `lat audit-repo` — the Iron Gate audit (§6.1 budgets, §16 suite 30).
//!
//! The audit checks *properties of this repository*, not of a program: the LoC
//! budgets of §6.1/§12.6, the absence of `unsafe` in safe code, the absence of
//! external dependencies, the absence of relaxation flags (§15.2 forbids them),
//! and the presence of the §14 corpus. Every check is a measurement, never an
//! assertion that something "looks fine": a check that cannot be run is a
//! failure with the reason, not a pass.

use crate::json::{json_array, json_object, Json};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

/// A reviewability budget: crate, maximum LoC (§6.1, §12.6), and where it is set.
pub const BUDGETS: &[(&str, usize, &str)] = &[
    ("lattice-core", 4000, "§6.1 TCB-Core"),
    ("lattice-runtime", 1200, "§6.1/§12.6"),
    ("lattice-exec", 3000, "§12.6"),
];

/// Flags §15.2 forbids: relaxation must never be expressible on the command line.
pub const FORBIDDEN_FLAGS: &[&str] = &[
    "--lenient",
    "--skip-proof",
    "--no-arch-check",
    "--skip-header-check",
    "--allow-extern",
    "--jit",
    "--unsafe",
];

/// Diagnostics that exist in the §15 taxonomy but that no stage raises yet.
///
/// This list is *declared*, not measured: the audit fails in both directions, so
/// a code cannot quietly join it and a raised code cannot quietly leave it. Each
/// entry is a promise that the rule is specified and not yet enforced, which is
/// exactly what `STATUS.md` must say out loud instead of claiming coverage.
pub const NAMES_ONLY: &[&str] = &[
    "E2004", // EXHAUSTIVE — no exhaustiveness rule in `match` checking yet
    "E3004", // SECRET_LEAK — labels exist, the flow check does not
    "E3009", // CLEANUP — abortable futures do not exist yet
    "E4006", // SEPARATION — region split/merge not implemented
    "E7013", // TRAP_SITE — trap-site strict policy not implemented
];

/// The normative domain constants (§2.4, §1.3.7), in the order printed by
/// `lat hash --domain constants` and checked against `docs/tools/constants.md`.
pub fn constants_table() -> Vec<(&'static str, String)> {
    vec![
        ("FORMAT_VERSION", lattice_ast::FORMAT_VERSION.to_string()),
        ("LOCK_FORMAT", lattice_ast::LOCK_FORMAT.to_string()),
        (
            "DOMAIN_CANON",
            String::from_utf8_lossy(lattice_ast::DOMAIN_CANON).to_string(),
        ),
        (
            "DOMAIN_WIRE",
            String::from_utf8_lossy(lattice_ast::DOMAIN_WIRE).to_string(),
        ),
        (
            "DOMAIN_SIG",
            String::from_utf8_lossy(lattice_ast::DOMAIN_SIG).to_string(),
        ),
        (
            "DOMAIN_PKG_TREE",
            String::from_utf8_lossy(lattice_ast::DOMAIN_PKG_TREE).to_string(),
        ),
        (
            "DOMAIN_LOCK_REQ",
            String::from_utf8_lossy(lattice_ast::DOMAIN_LOCK_REQ).to_string(),
        ),
    ]
}

pub fn constants_doc() -> String {
    let mut out = String::new();
    for (k, v) in constants_table() {
        out.push_str(&format!("{k} = {v}\n"));
    }
    out
}

/// One audit result.
#[derive(Clone, Debug)]
pub struct Check {
    /// Stable machine name.
    pub id: &'static str,
    /// What the check establishes, in spec terms.
    pub claim: String,
    pub ok: bool,
    /// The measurement, whether it passed or not.
    pub detail: String,
}

/// The whole audit.
#[derive(Clone, Debug, Default)]
pub struct AuditReport {
    pub checks: Vec<Check>,
    /// LoC per crate, under the §12.6 metric.
    pub loc: BTreeMap<String, usize>,
    /// Every `unsafe` site found outside a declared exception, as `file:line`.
    pub unsafe_sites: Vec<String>,
    /// `unsafe` sites inside a crate that is allowed to have them
    /// (`UNSAFE_BY_DESIGN`); counted, never silently dropped.
    pub unsafe_by_design_sites: usize,
    /// Crates that do not `#![forbid(unsafe_code)]`.
    pub crates_without_forbid: Vec<String>,
    /// Dependencies that are not workspace crates.
    pub external_deps: Vec<String>,
    /// Credible relaxation-flag mentions outside comments.
    pub relaxation_hits: Vec<String>,
    /// Diagnostic codes that no stage raises.
    pub names_only: Vec<String>,
    /// Words of a *consumer* (a framework or a product) found in a pure crate,
    /// as `file:line word`.
    pub impure_sites: Vec<String>,
}

impl AuditReport {
    pub fn passed(&self) -> bool {
        self.checks.iter().all(|c| c.ok)
    }

    pub fn failed(&self) -> Vec<&Check> {
        self.checks.iter().filter(|c| !c.ok).collect()
    }

    pub fn to_json(&self) -> Json {
        let checks = self
            .checks
            .iter()
            .map(|c| {
                json_object(vec![
                    ("id", Json::Str(c.id.to_string())),
                    ("claim", Json::Str(c.claim.clone())),
                    ("ok", Json::Bool(c.ok)),
                    ("detail", Json::Str(c.detail.clone())),
                ])
            })
            .collect::<Vec<_>>();
        let loc = self
            .loc
            .iter()
            .map(|(k, v)| (k.clone(), Json::Int(*v as i64)))
            .collect::<Vec<_>>();
        json_object(vec![
            ("passed", Json::Bool(self.passed())),
            ("checks", json_array(checks)),
            ("loc", json_object_refs(loc)),
            (
                "unsafe_sites",
                json_array(
                    self.unsafe_sites
                        .iter()
                        .map(|s| Json::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "names_only",
                json_array(
                    self.names_only
                        .iter()
                        .map(|s| Json::Str(s.clone()))
                        .collect(),
                ),
            ),
            (
                "external_deps",
                json_array(
                    self.external_deps
                        .iter()
                        .map(|s| Json::Str(s.clone()))
                        .collect(),
                ),
            ),
        ])
    }

    /// The human report: one line per check, then the budget table.
    pub fn report(&self) -> String {
        let mut out = String::new();
        for c in &self.checks {
            out.push_str(&format!(
                "{} {:<22} {} — {}\n",
                if c.ok { "ok  " } else { "FAIL" },
                c.id,
                c.claim,
                c.detail
            ));
        }
        out.push_str("\nLoC (§12.6 metric, tests excluded):\n");
        for (k, v) in &self.loc {
            let budget = BUDGETS.iter().find(|(c, _, _)| c == k);
            match budget {
                Some((_, max, note)) => {
                    out.push_str(&format!("  {k:<20} {v:>6} / {max} ({note})\n"))
                }
                None => out.push_str(&format!("  {k:<20} {v:>6}\n")),
            }
        }
        out.push_str(&format!(
            "\n{} checks, {} failed\n",
            self.checks.len(),
            self.failed().len()
        ));
        out
    }
}

/// The crates §0.1(5) calls pure — "no protocol, database, C-library,
/// file-path, or domain-format references". Expansion, tooling and the CLI are
/// allowed to know `std`/`stdx` names; these four are the language itself.
const PURE_CRATES: [&str; 4] = [
    "lattice-ast",
    "lattice-parser",
    "lattice-core",
    "lattice-lir",
];

/// Words that name a **consumer**, not a concept the language defines. The list
/// is deliberately short: `view` (of a slice), `page` (of memory), `route` (of a
/// graph) and `component` (of a type) are the language's own vocabulary and stay
/// out, because a gate that banned them would be the same defect as naming a
/// framework. `sql` is here for the same reason this check exists: a database is
/// a library, not a language feature.
const CONSUMER_WORDS: [&str; 10] = [
    "sql", "html", "css", "dom", "jsx", "browser", "webview", "react", "vue", "svelte",
];

/// The words in one line of code: split on everything that is not alphanumeric
/// and on `_`, so `html_page` is two words while `random` stays one (`dom` must
/// not match inside it).
fn words_of(line: &str) -> Vec<String> {
    let mut out = Vec::new();
    for chunk in line.split(|c: char| !c.is_alphanumeric()) {
        for part in chunk.split('_') {
            if !part.is_empty() {
                out.push(part.to_ascii_lowercase());
            }
        }
    }
    out
}

fn json_object_refs(pairs: Vec<(String, Json)>) -> Json {
    Json::Obj(pairs)
}

/// Lines of a file under the §12.6 metric: no blanks, no comment-only lines, and
/// nothing from the `#[cfg(test)] mod tests` block on.
///
/// Tests are excluded because they are evidence, not TCB: counting them would
/// let a crate buy budget by writing more assertions.
pub fn loc_of(path: &Path) -> usize {
    let Ok(text) = std::fs::read_to_string(path) else {
        return 0;
    };
    let lines: Vec<&str> = text.lines().collect();
    let mut n = 0usize;
    let mut i = 0usize;
    while i < lines.len() {
        let line = lines[i].trim();
        if line == "#[cfg(test)]" {
            let next = lines[i + 1..]
                .iter()
                .map(|l| l.trim())
                .find(|l| !l.is_empty() && !l.starts_with("//"))
                .unwrap_or("");
            if next.starts_with("mod tests") {
                break;
            }
        }
        if !line.is_empty() && !line.starts_with("//") {
            n += 1;
        }
        i += 1;
    }
    n
}

/// LoC of every `.rs` file under `<root>/crates/<crate>/src`.
pub fn crate_loc(root: &Path, krate: &str) -> usize {
    let mut total = 0usize;
    let mut stack = vec![root.join("crates").join(krate).join("src")];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else {
            continue;
        };
        for e in entries.flatten() {
            let p = e.path();
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().map(|x| x == "rs").unwrap_or(false) {
                total += loc_of(&p);
            }
        }
    }
    total
}

fn crates(root: &Path) -> Vec<String> {
    let mut out = Vec::new();
    let Ok(entries) = std::fs::read_dir(root.join("crates")) else {
        return out;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() && p.join("src").is_dir() {
            if let Some(name) = p.file_name() {
                out.push(name.to_string_lossy().to_string());
            }
        }
    }
    out.sort();
    out
}

fn rs_files(dir: &Path, out: &mut Vec<PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for e in entries.flatten() {
        let p = e.path();
        if p.is_dir() {
            rs_files(&p, out);
        } else if p.extension().map(|x| x == "rs").unwrap_or(false) {
            out.push(p);
        }
    }
}

/// Lines of a file that are code: comment-only lines and everything from the
/// `#[cfg(test)] mod tests` block on are skipped.
///
/// Tests are excluded for the same reason the LoC metric excludes them: a test
/// that asserts the auditor rejects `unsafe` must be allowed to spell it.
fn code_lines(text: &str) -> Vec<(usize, &str)> {
    let lines: Vec<&str> = text.lines().collect();
    let mut out = Vec::new();
    let mut i = 0usize;
    while i < lines.len() {
        let trimmed = lines[i].trim();
        if trimmed == "#[cfg(test)]" {
            let next = lines[i + 1..]
                .iter()
                .map(|l| l.trim())
                .find(|l| !l.is_empty() && !l.starts_with("//"))
                .unwrap_or("");
            if next.starts_with("mod tests") {
                break;
            }
        }
        if !trimmed.starts_with("//") {
            out.push((i + 1, lines[i]));
        }
        i += 1;
    }
    out
}

/// The auditor necessarily contains the patterns it searches for, so its own
/// pattern tables are exempt. The exemption is named in the check detail rather
/// than hidden, and it covers exactly one file.
/// Does `code` contain `needle` where it starts a word rather than the tail of
/// an identifier (`is_unsafe {` is not an `unsafe` block)?
fn mentions_keyword(code: &str, needle: &str) -> bool {
    let mut from = 0;
    while let Some(at) = code[from..].find(needle) {
        let start = from + at;
        let preceded_by_ident = code[..start]
            .chars()
            .next_back()
            .is_some_and(|c| c.is_alphanumeric() || c == '_');
        if !preceded_by_ident {
            return true;
        }
        from = start + needle.len();
    }
    false
}

/// Crates allowed to contain `unsafe` code, with the reason they are allowed to.
///
/// The rest of the workspace root-forbids it: the interpreter, the verifier, the
/// LIR and the two back ends are safe Rust on purpose, and the auditor's job is
/// to keep that true. The second executor cannot be: it maps executable memory
/// (`mmap`/`mprotect`), fills it with bytes it encoded itself, and casts the
/// page to a function pointer. Safe Rust has no way to do that without a
/// foreign crate, and `no-external-deps` forbids those — so the exception is
/// declared here, printed in the audit's output, and bounded to one crate
/// (`docs/DEVIATIONS.md` D-97). A crate is not trusted because it is listed:
/// it also has to deny `unsafe_op_in_unsafe_fn`, so every one of its `unsafe`
/// blocks carries the operation it is allowed to perform unchecked.
const UNSAFE_BY_DESIGN: [(&str, &str); 2] = [
    (
        "lattice-jit",
        "D-97: it maps and calls generated machine code",
    ),
    (
        "lattice-runtime",
        "D-105: VM bind dispatch (dlopen + libffi) in the `ffi` module only",
    ),
];

/// Whether `krate` is allowed to contain `unsafe`, and why.
fn unsafe_by_design(krate: &str) -> Option<&'static str> {
    UNSAFE_BY_DESIGN
        .iter()
        .find(|(name, _)| *name == krate)
        .map(|(_, why)| *why)
}

fn is_auditor(path: &Path) -> bool {
    let text = path.to_string_lossy().replace('\\', "/");
    text.ends_with("lattice-tool/src/audit.rs")
}

/// Files that *name* codes without raising them: the auditor's own tables and
/// the published catalog (`lattice-tool/src/explain.rs`, which has one row per
/// code by construction). Counting them as raise sites would make the
/// reachability check trivially green, which is the same as deleting it.
fn names_codes_only(path: &Path) -> bool {
    let text = path.to_string_lossy().replace('\\', "/");
    is_auditor(path) || text.ends_with("lattice-tool/src/explain.rs")
}

/// The §15 taxonomy as `(variant, code)` pairs, parsed from the taxonomy itself
/// so the audit cannot drift from `ErrorCode::code`.
fn taxonomy(root: &Path) -> Vec<(String, String)> {
    let path = root.join("crates/lattice-ast/src/diag.rs");
    let Ok(text) = std::fs::read_to_string(path) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for line in text.lines() {
        let Some((left, right)) = line.split_once("=>") else {
            continue;
        };
        let Ok(code) = right.split('"').nth(1).map(|s| s.to_string()).ok_or(()) else {
            continue;
        };
        if !code.starts_with('E') || code.len() != 5 {
            continue;
        }
        let variant = left.trim().trim_end_matches(',').trim();
        if !variant.is_empty() && variant.chars().all(|c| c.is_alphanumeric() || c == '_') {
            out.push((variant.to_string(), code));
        }
    }
    out
}

/// Which codes are raised: a code counts as raised when a non-test, non-comment
/// line outside the taxonomy and outside the CLI's total code mapping either
/// constructs `ErrorCode::<Variant>` or carries it as a solver `Reject` string.
fn raised_codes(root: &Path, crates: &[String], names: &[(String, String)]) -> Vec<String> {
    // The needle for every code is built once, not on every line of every file:
    // the old loop formatted ~58 strings per code line and did a linear scan of
    // `raised` for each hit (D-138), which dominated `lat audit-repo`.
    let enum_needles: Vec<String> = names
        .iter()
        .map(|(variant, _)| format!("ErrorCode::{variant}"))
        .collect();
    let string_needles: Vec<String> = names
        .iter()
        .map(|(_, code)| format!("\"{code}\""))
        .collect();
    let mut raised: std::collections::BTreeSet<&str> = std::collections::BTreeSet::new();
    for krate in crates {
        // The CLI is scanned by enum form only: its retired-flag tables and
        // solver-label handling name code strings without raising them,
        // while its real diagnostics are built from `ErrorCode::Variant`
        // like everywhere else (D-03: E1006/E8005/E8006 live there).
        let enum_only = krate == "lattice-cli";
        let mut files = Vec::new();
        rs_files(&root.join("crates").join(krate).join("src"), &mut files);
        for f in files {
            // The taxonomy and the auditor's own declared list are not raise sites.
            if f.ends_with("lattice-ast/src/diag.rs") || names_codes_only(&f) {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            for (_, line) in code_lines(&text) {
                let code_line = line.trim_start();
                // Most lines cannot name a code in either form; skip the scan.
                if !code_line.contains("ErrorCode::") && (enum_only || !code_line.contains("\"E")) {
                    continue;
                }
                for (i, (_, code)) in names.iter().enumerate() {
                    if code_line.contains(&enum_needles[i])
                        || (!enum_only && code_line.contains(&string_needles[i]))
                    {
                        raised.insert(code.as_str());
                    }
                }
            }
        }
    }
    raised.into_iter().map(str::to_string).collect()
}

/// Run every check against the repository rooted at `root`.
pub fn audit_repo(root: &Path) -> AuditReport {
    let mut report = AuditReport::default();
    let crates = crates(root);

    // 1. LoC budgets.
    for krate in &crates {
        report.loc.insert(krate.clone(), crate_loc(root, krate));
    }
    for (name, max, note) in BUDGETS {
        let measured = report.loc.get(*name).copied().unwrap_or(0);
        report.checks.push(Check {
            id: "loc-budget",
            claim: format!("`{name}` within its {note} budget of {max} LoC"),
            ok: measured > 0 && measured <= *max,
            detail: format!("{measured} LoC"),
        });
    }

    // 2. `#![forbid(unsafe_code)]` in every crate root, or a declared exception
    // that has to deny `unsafe_op_in_unsafe_fn` instead. A mention in a doc
    // comment does not count: the attribute has to be the line.
    let mut declared = Vec::new();
    for krate in &crates {
        // A crate root is `lib.rs`, or `main.rs` for a binary-only crate.
        let src = root.join("crates").join(krate).join("src");
        let mut text = String::new();
        for entry in ["lib.rs", "main.rs"] {
            text.push_str(&std::fs::read_to_string(src.join(entry)).unwrap_or_default());
        }
        let attribute = |wanted: &str| text.lines().any(|l| l.trim() == wanted);
        match unsafe_by_design(krate) {
            Some(why) => {
                declared.push(format!("{krate} ({why})"));
                if !attribute("#![deny(unsafe_op_in_unsafe_fn)]") {
                    report.crates_without_forbid.push(krate.clone());
                }
            }
            None => {
                if !attribute("#![forbid(unsafe_code)]") {
                    report.crates_without_forbid.push(krate.clone());
                }
            }
        }
    }
    report.checks.push(Check {
        id: "unsafe-forbidden",
        claim: "every crate forbids `unsafe` at its root, or is a declared exception".into(),
        ok: report.crates_without_forbid.is_empty(),
        detail: if report.crates_without_forbid.is_empty() {
            let mut detail = format!("{} crates", crates.len());
            if !declared.is_empty() {
                detail.push_str(&format!(", declared: {}", declared.join(", ")));
            }
            detail
        } else {
            format!("missing in: {}", report.crates_without_forbid.join(", "))
        },
    });

    // 3. Actual `unsafe` sites. The attribute itself and identifiers such as
    // `is_unsafe` are not sites: only the item/block forms are.
    let needles = [
        "unsafe {",
        "unsafe{",
        "unsafe fn",
        "unsafe impl",
        "unsafe trait",
        "unsafe extern",
    ];
    for krate in &crates {
        let mut files = Vec::new();
        rs_files(&root.join("crates").join(krate).join("src"), &mut files);
        let allowed = unsafe_by_design(krate).is_some();
        for f in files {
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            if is_auditor(&f) {
                continue;
            }
            for (line_no, line) in code_lines(&text) {
                let code = line.trim_start();
                // The needle has to be the *keyword*: `is_unsafe {` and
                // `NotUnsafe{}` contain the text without containing the item.
                if needles.iter().any(|n| mentions_keyword(code, n)) {
                    if allowed {
                        report.unsafe_by_design_sites += 1;
                    } else {
                        report
                            .unsafe_sites
                            .push(format!("{}:{line_no}", f.display()));
                    }
                }
            }
        }
    }
    report.checks.push(Check {
        id: "no-unsafe",
        claim: "no safe code contains an `unsafe` block or item".into(),
        ok: report.unsafe_sites.is_empty(),
        detail: format!(
            "{} sites outside the declared exception, {} inside it{}",
            report.unsafe_sites.len(),
            report.unsafe_by_design_sites,
            if UNSAFE_BY_DESIGN.is_empty() {
                String::new()
            } else {
                format!(
                    " ({})",
                    UNSAFE_BY_DESIGN
                        .iter()
                        .map(|(name, _)| *name)
                        .collect::<Vec<_>>()
                        .join(", ")
                )
            }
        ),
    });

    // 4. No external dependencies: the TCB must build offline and be auditable.
    for krate in &crates {
        let manifest = root.join("crates").join(krate).join("Cargo.toml");
        let Ok(text) = std::fs::read_to_string(&manifest) else {
            continue;
        };
        let mut in_deps = false;
        for line in text.lines() {
            let t = line.trim();
            if t.starts_with('[') {
                in_deps = t == "[dependencies]"
                    || t == "[dev-dependencies]"
                    || t == "[build-dependencies]";
                continue;
            }
            if !in_deps || t.is_empty() || t.starts_with('#') {
                continue;
            }
            let name = t.split(['=', '.']).next().unwrap_or("").trim();
            if !name.is_empty() && !name.starts_with("lattice-") {
                report.external_deps.push(format!("{krate}: {name}"));
            }
        }
    }
    report.checks.push(Check {
        id: "no-external-deps",
        claim: "no crate depends on anything outside the workspace".into(),
        ok: report.external_deps.is_empty(),
        detail: format!("{} foreign dependencies", report.external_deps.len()),
    });

    // 5. No relaxation flags (§15.2). A mention in a comment is how the spec
    // forbids them, so only credible ones (outside comments) count.
    for krate in &crates {
        let mut files = Vec::new();
        rs_files(&root.join("crates").join(krate).join("src"), &mut files);
        for f in files {
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            if is_auditor(&f) {
                continue;
            }
            for (line_no, line) in code_lines(&text) {
                let code = line.trim_start();
                for flag in FORBIDDEN_FLAGS {
                    if code.contains(flag) {
                        report
                            .relaxation_hits
                            .push(format!("{}:{line_no}: {flag}", f.display()));
                    }
                }
            }
        }
    }
    report.checks.push(Check {
        id: "no-relaxation",
        claim: "no relaxation flag is accepted (§15.2)".into(),
        ok: report.relaxation_hits.is_empty(),
        detail: format!(
            "{} mentions in code (the auditor's own table is exempt)",
            report.relaxation_hits.len()
        ),
    });

    // 6. Diagnostic reachability: the taxonomy against the code that raises it.
    let names = taxonomy(root);
    let raised = raised_codes(root, &crates, &names);
    let measured: Vec<String> = names
        .iter()
        .map(|(_, code)| code.clone())
        .filter(|code| !raised.contains(code))
        .collect();
    // Only codes that the taxonomy under audit actually contains are declared
    // for it: a fixture tree has its own, smaller taxonomy.
    let declared: Vec<String> = NAMES_ONLY
        .iter()
        .filter(|c| names.iter().any(|(_, code)| code == *c))
        .map(|c| c.to_string())
        .collect();
    report.names_only = measured.clone();
    let mut missing: Vec<String> = declared
        .iter()
        .filter(|c| !measured.contains(c))
        .cloned()
        .collect();
    let mut extra: Vec<String> = measured
        .iter()
        .filter(|c| !declared.contains(c))
        .cloned()
        .collect();
    missing.sort();
    extra.sort();
    report.checks.push(Check {
        id: "diagnostic-reachability",
        claim: "every §15 code is either raised or declared names-only".into(),
        ok: missing.is_empty() && extra.is_empty() && !names.is_empty(),
        detail: format!(
            "{} of {} codes raised; declared-not-raised {}; undeclared {}; declared-but-raised {}",
            raised.len(),
            names.len(),
            declared.len(),
            extra.join(","),
            missing.join(",")
        ),
    });

    // 7. The minimal regression corpus is present, which is what the
    // acceptance suites run on.
    let corpus = root.join("corpus").join("min");
    let fixtures = std::fs::read_dir(&corpus)
        .map(|entries| {
            entries
                .flatten()
                .filter(|e| e.path().extension().map(|x| x == "lat").unwrap_or(false))
                .count()
        })
        .unwrap_or(0);
    // 8. Binary domain constants agree with docs/tools/constants.md (§2.4, §13).
    let expected = constants_table();
    let doc = std::fs::read_to_string(root.join("docs/tools/constants.md")).unwrap_or_default();
    let mismatches: Vec<String> = expected
        .iter()
        .filter(|(name, value)| {
            let needle = format!("{name} = {value}");
            !doc.lines().any(|l| l.trim() == needle)
        })
        .map(|(name, value)| format!("{name}={value}"))
        .collect();
    report.checks.push(Check {
        id: "domain-constants",
        claim: "binary domain constants agree with docs/tools/constants.md (§2.4, §1.3.7)".into(),
        ok: mismatches.is_empty(),
        detail: if mismatches.is_empty() {
            format!("{} constants agree", expected.len())
        } else {
            format!("missing/mismatched: {}", mismatches.join(", "))
        },
    });

    // 9. §0.1(5) purity, by content: the language's own crates may not name a
    // framework or a product. `sql` is in the list on purpose — if a database
    // name is needed in the core, the feature belongs in a library.
    for krate in PURE_CRATES {
        let mut files = Vec::new();
        rs_files(&root.join("crates").join(krate).join("src"), &mut files);
        for f in files {
            if is_auditor(&f) {
                continue;
            }
            let Ok(text) = std::fs::read_to_string(&f) else {
                continue;
            };
            for (line_no, line) in code_lines(&text) {
                for word in words_of(line) {
                    if CONSUMER_WORDS.contains(&word.as_str()) {
                        report
                            .impure_sites
                            .push(format!("{}:{line_no} {word}", f.display()));
                    }
                }
            }
        }
    }
    report.checks.push(Check {
        id: "language-purity",
        claim: "no pure crate names a framework or a product (§0.1(5))".into(),
        ok: report.impure_sites.is_empty(),
        detail: if report.impure_sites.is_empty() {
            format!(
                "{} crates clean of {} consumer words",
                PURE_CRATES.len(),
                CONSUMER_WORDS.len()
            )
        } else {
            format!(
                "{} sites: {}",
                report.impure_sites.len(),
                report.impure_sites.join(", ")
            )
        },
    });

    report.checks.push(Check {
        id: "corpus",
        claim: "the minimal regression corpus is present".into(),
        ok: fixtures >= 10,
        detail: format!("{fixtures} fixtures in corpus/min"),
    });

    report
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fs;

    struct Tree {
        root: PathBuf,
    }

    impl Tree {
        fn new(name: &str) -> Tree {
            let root =
                std::env::temp_dir().join(format!("lat-audit-{}-{name}", std::process::id()));
            let _ = fs::remove_dir_all(&root);
            fs::create_dir_all(root.join("crates")).unwrap();
            fs::create_dir_all(root.join("corpus/min")).unwrap();
            Tree { root }
        }

        fn write(&self, rel: &str, text: &str) {
            let p = self.root.join(rel);
            fs::create_dir_all(p.parent().unwrap()).unwrap();
            fs::write(p, text).unwrap();
        }

        fn crate_with(&self, name: &str, lib: &str, manifest: &str) {
            self.write(&format!("crates/{name}/src/lib.rs"), lib);
            self.write(&format!("crates/{name}/Cargo.toml"), manifest);
        }
    }

    fn clean_tree(name: &str) -> Tree {
        let t = Tree::new(name);
        t.crate_with(
            "lattice-core",
            "#![forbid(unsafe_code)]\npub fn f() -> u32 { 1 }\n",
            "[package]\nname = \"lattice-core\"\n\n[dependencies]\n",
        );
        // The declared exception (D-105) mirrors the real root: deny at the
        // crate, deny unchecked ops in `unsafe` fns, one `#[allow]` module.
        t.crate_with(
            "lattice-runtime",
            "#![deny(unsafe_code)]\n#![deny(unsafe_op_in_unsafe_fn)]\npub fn r() {}\n",
            "[package]\nname = \"lattice-runtime\"\n",
        );
        t.crate_with(
            "lattice-exec",
            "#![forbid(unsafe_code)]\npub fn run() {}\n",
            "[package]\nname = \"lattice-exec\"\n",
        );
        // A minimal but real taxonomy, with one code that a stage raises: the
        // reachability check is measured against whatever taxonomy is present.
        t.write(
            "crates/lattice-ast/src/lib.rs",
            "#![forbid(unsafe_code)]\npub enum ErrorCode {\n    Lex,\n}\n\npub mod diag;\n",
        );
        t.write(
            "crates/lattice-ast/src/diag.rs",
            "impl ErrorCode {\n    pub fn code(self) -> &'static str {\n        Lex => \"E1001\",\n    }\n}\n",
        );
        t.write(
            "crates/lattice-ast/Cargo.toml",
            "[package]\nname = \"lattice-ast\"\n",
        );
        t.write(
            "crates/lattice-parser/src/lib.rs",
            "#![forbid(unsafe_code)]\npub fn bad() -> lattice_ast::ErrorCode {\n    lattice_ast::ErrorCode::Lex\n}\n",
        );
        t.write(
            "crates/lattice-parser/Cargo.toml",
            "[package]\nname = \"lattice-parser\"\n\n[dependencies]\nlattice-ast.workspace = true\n",
        );
        t.write("docs/tools/constants.md", &constants_doc());
        for i in 0..10 {
            t.write(&format!("corpus/min/{i:02}.lat"), "fn f() {}\n");
        }
        t
    }

    #[test]
    fn a_clean_tree_passes() {
        let t = clean_tree("clean");
        let r = audit_repo(&t.root);
        assert!(r.passed(), "{}", r.report());
        assert_eq!(r.loc["lattice-core"], 2);
    }

    #[test]
    fn a_missing_forbid_attribute_is_a_failure() {
        let t = clean_tree("forbid");
        t.crate_with(
            "lattice-solver",
            "pub fn solve() {}\n",
            "[package]\nname = \"lattice-solver\"\n",
        );
        let r = audit_repo(&t.root);
        assert!(!r.passed());
        let failing = r.failed();
        assert!(
            failing.iter().any(|c| c.id == "unsafe-forbidden"),
            "{}",
            r.report()
        );
        assert_eq!(r.crates_without_forbid, vec!["lattice-solver"]);
    }

    #[test]
    fn a_binary_only_crate_counts_its_main_rs_as_the_root() {
        let t = clean_tree("bin");
        t.write(
            "crates/lattice-bin/src/main.rs",
            "#![forbid(unsafe_code)]\nfn main() {}\n",
        );
        let r = audit_repo(&t.root);
        assert!(
            r.crates_without_forbid.is_empty(),
            "{:?}",
            r.crates_without_forbid
        );
    }

    #[test]
    fn the_auditor_exempts_only_its_own_pattern_tables() {
        // The pattern tables live in `audit.rs`; the same text in any other file
        // is a finding, which is what makes the exemption narrow.
        let t = clean_tree("auditor");
        t.write(
            "crates/lattice-tool/src/audit.rs",
            "const NEEDLES: [&str; 1] = [\"unsafe {\"];\nconst FLAGS: [&str; 1] = [\"--jit\"];\n",
        );
        let r = audit_repo(&t.root);
        assert!(r.unsafe_sites.is_empty(), "{:?}", r.unsafe_sites);
        assert!(r.relaxation_hits.is_empty(), "{:?}", r.relaxation_hits);
    }

    #[test]
    fn an_unsafe_block_is_a_failure_and_a_comment_is_not() {
        let t = clean_tree("unsafe");
        t.write(
            "crates/lattice-core/src/ffi.rs",
            "// unsafe { not a site }\npub fn f() { unsafe { g() } }\n",
        );
        let r = audit_repo(&t.root);
        assert!(!r.passed());
        assert_eq!(r.unsafe_sites.len(), 1, "{:?}", r.unsafe_sites);
        assert!(r.unsafe_sites[0].ends_with("ffi.rs:2"));
    }

    #[test]
    fn an_external_dependency_is_a_failure() {
        let t = clean_tree("deps");
        t.crate_with(
            "lattice-core",
            "#![forbid(unsafe_code)]\n",
            "[package]\nname = \"lattice-core\"\n\n[dependencies]\nserde = \"1\"\n",
        );
        let r = audit_repo(&t.root);
        assert!(!r.passed());
        assert_eq!(r.external_deps, vec!["lattice-core: serde"]);
    }

    #[test]
    fn a_relaxation_flag_in_code_is_a_failure() {
        let t = clean_tree("flags");
        t.write(
            "crates/lattice-core/src/cli.rs",
            "// --lenient is forbidden (§15.2)\npub fn f(x: &str) -> bool { x == \"--skip-proof\" }\n",
        );
        let r = audit_repo(&t.root);
        assert!(!r.passed());
        assert_eq!(r.relaxation_hits.len(), 1, "{:?}", r.relaxation_hits);
    }

    #[test]
    fn words_are_split_so_that_only_whole_words_match() {
        // `random` contains `dom`; `html_page` is two words. The gate must see
        // the framework word and not the coincidence.
        assert_eq!(words_of("let random = 1;"), vec!["let", "random", "1"]);
        assert_eq!(words_of("fn html_page()"), vec!["fn", "html", "page"]);
        assert!(words_of("renderDom").iter().all(|w| w != "dom"));
    }

    #[test]
    fn a_framework_word_in_a_pure_crate_is_a_failure() {
        let t = clean_tree("purity");
        t.write(
            "crates/lattice-core/src/web.rs",
            "pub fn html_document() -> u32 {\n    1\n}\n",
        );
        let r = audit_repo(&t.root);
        assert!(!r.passed());
        assert!(
            r.impure_sites.iter().any(|s| s.ends_with("web.rs:1 html")),
            "{:?}",
            r.impure_sites
        );
        assert!(r.failed().iter().any(|c| c.id == "language-purity"));
    }

    #[test]
    fn a_framework_word_in_a_comment_a_test_or_a_tool_crate_is_not_a_site() {
        let t = clean_tree("purity-ok");
        // A comment that names what is banned documents the ban.
        t.write(
            "crates/lattice-core/src/notes.rs",
            "// `html`/`css` belong to a library, not here\npub fn f() {}\n",
        );
        // Test fixtures are evidence, not TCB (same rule as the LoC metric).
        t.write(
            "crates/lattice-core/src/fixture.rs",
            "pub fn g() {}\n\n#[cfg(test)]\nmod tests {\n    #[test]\n    fn sql() {}\n}\n",
        );
        // Runtime and tooling may know the names: only the four language crates are pure.
        t.write(
            "crates/lattice-runtime/src/web.rs",
            "pub fn html() -> &'static str {\n    \"css\"\n}\n",
        );
        let r = audit_repo(&t.root);
        assert!(r.impure_sites.is_empty(), "{:?}", r.impure_sites);
        assert!(r.passed(), "{}", r.report());
    }

    #[test]
    fn going_over_budget_is_a_failure() {
        let t = clean_tree("budget");
        let body: String = (0..1300)
            .map(|i| format!("pub const V{i}: u32 = {i};\n"))
            .collect();
        t.crate_with(
            "lattice-runtime",
            &format!("#![deny(unsafe_op_in_unsafe_fn)]\n{body}"),
            "[package]\nname = \"lattice-runtime\"\n",
        );
        let r = audit_repo(&t.root);
        assert!(!r.passed());
        let failing = r.failed();
        assert!(
            failing
                .iter()
                .any(|c| c.id == "loc-budget" && c.claim.contains("lattice-runtime")),
            "{}",
            r.report()
        );
    }

    #[test]
    fn test_blocks_do_not_count_towards_a_budget() {
        let t = clean_tree("tests");
        t.write(
            "crates/lattice-runtime/src/lib.rs",
            "#![forbid(unsafe_code)]\npub fn r() {}\n\n#[cfg(test)]\nmod tests {\n    fn a() {}\n    fn b() {}\n}\n",
        );
        assert_eq!(crate_loc(&t.root, "lattice-runtime"), 2);
    }

    #[test]
    fn the_taxonomy_is_read_from_the_source_of_truth() {
        let t = clean_tree("taxonomy");
        t.write(
            "crates/lattice-ast/src/diag.rs",
            "impl ErrorCode {\n    pub fn code(self) -> &'static str {\n        Lex => \"E1001\",\n        Type => \"E2001\",\n    }\n}\n",
        );
        let names = taxonomy(&t.root);
        assert_eq!(
            names,
            vec![
                ("Lex".to_string(), "E1001".to_string()),
                ("Type".to_string(), "E2001".to_string())
            ]
        );
    }

    #[test]
    fn an_undeclared_unraised_code_is_a_failure() {
        // The real taxonomy is not present in the fixture, so the check reports
        // `names` empty; with a taxonomy present but nothing raising a code, the
        // code must be declared in `NAMES_ONLY`.
        let t = clean_tree("reach");
        t.write(
            "crates/lattice-ast/src/diag.rs",
            "impl ErrorCode {\n    pub fn code(self) -> &'static str {\n        Lex => \"E1001\",\n        Type => \"E2001\",\n    }\n}\n",
        );
        let r = audit_repo(&t.root);
        assert!(!r.passed());
        assert!(
            r.names_only.contains(&"E2001".to_string()),
            "{:?}",
            r.names_only
        );
        let failing = r.failed();
        assert!(failing.iter().any(|c| c.id == "diagnostic-reachability"));
    }

    #[test]
    fn a_missing_corpus_is_a_failure() {
        let t = clean_tree("corpus");
        let _ = fs::remove_dir_all(t.root.join("corpus"));
        let r = audit_repo(&t.root);
        assert!(!r.passed());
        assert!(r.failed().iter().any(|c| c.id == "corpus"));
    }

    #[test]
    fn the_json_carries_every_check_and_the_loc_table() {
        let t = clean_tree("json");
        let j = audit_repo(&t.root).to_json().compact();
        assert!(j.contains(r#""passed":true"#), "{j}");
        assert!(j.contains(r#""id":"unsafe-forbidden""#), "{j}");
        assert!(j.contains(r#""lattice-core":"#), "{j}");
    }
}
