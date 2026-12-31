//! §12.4 conformance of the standard library, as `lat audit-repo` measures it.
//!
//! Conformance (suite 26, §16) asks three things of every public `core`/`std`
//! item: a signature reachable by `GET_SIGNATURE`, an example program under
//! `examples/` (D-131), and `cost`/`eff` numbers that are *validated* rather
//! than merely declared. The
//! first is the index's job (`lattice_tool::stdlib_index`), and this module adds
//! the other two.
//!
//! The validation is deliberately split by what can be *derived soundly* today:
//!
//! * `mem = 0` and `eff()` are proved by construction: no allocation and no
//!   effectful call anywhere reachable. That is an exact statement, not a
//!   heuristic — a body that allocates and claims zero bytes is a false contract.
//!   An allocation is either an `Op::Alloc`/`TryAlloc`/`AllocFill` or a call to a
//!   runtime entry that hands out memory (`ALLOCATING_BUILTINS`: a `Box`, a
//!   `Vec`, a `String`). A callee whose memory is unknown — a builtin outside
//!   that list, a function in another file — makes the claim *not derivable*,
//!   and that is reported rather than counted as a pass.
//! * `time`/`work` are checked by *call substitution* (§4.7: a call costs
//!   `1 + callee`): a function that calls something worth a hundred steps cannot
//!   claim one. The per-instruction part of the model is not derived yet, and the
//!   module says so instead of guessing: the declarations in §12 count
//!   source-level operations, while §4.7 says "LIR work", and the two disagree
//!   (`mid` declares 3 and erases to eight instructions). Choosing one is a
//!   decision, not an implementation detail, so it stays open (DEVIATIONS D-01.7).
//!
//! A claim that cannot be derived is reported as `unknown` with the reason, never
//! as a pass.

use std::collections::BTreeMap;
use std::path::Path;

use lattice_ast::core::{CallTarget, CoreFn, Op};
use lattice_tool::audit::Check;
use lattice_tool::stdlib_index::{Entry, Index};

use crate::pipeline::{self, Options};

/// Every §12.4 check `lat audit-repo` makes about `stdlib/core` and `stdlib/std`.
///
/// Examples are files under `examples/` beside `stdlib/` (D-131), so the
/// checks take that directory from the library root.
pub fn checks(stdlib: &Path) -> Vec<Check> {
    let index = match lattice_tool::stdlib_index::build(stdlib) {
        Ok(index) => index,
        Err(e) => {
            return vec![Check {
                id: "stdlib-index",
                claim: "the `core`/`std` sources parse and index (§13)".into(),
                ok: false,
                detail: e,
            }]
        }
    };
    let examples_dir = stdlib.parent().unwrap_or(stdlib).join("examples");
    let functions: Vec<&Entry> = index
        .entries
        .iter()
        .filter(|e| e.kind == "fn" && e.container.is_none())
        .collect();
    vec![
        example_coverage(&functions),
        examples_check(&examples_dir, &index),
        clause_declarations(&functions),
        contract_vacuity(stdlib),
        proof_debt(stdlib),
        cost_and_eff(stdlib, &functions),
    ]
}

/// Every public function has an example file — the §12.4 half that makes
/// `GET_EXAMPLE` answer for the surface a program actually calls.
fn example_coverage(functions: &[&Entry]) -> Check {
    let missing: Vec<String> = functions
        .iter()
        .filter(|e| e.example.is_none())
        .map(|e| e.path())
        .collect();
    Check {
        id: "stdlib-examples",
        claim: "every public `core`/`std` function has an example file under `examples/` (§12.4)"
            .into(),
        ok: missing.is_empty(),
        detail: if !missing.is_empty() {
            format!(
                "{} of {} functions have no example file: {}",
                missing.len(),
                functions.len(),
                list(&missing)
            )
        } else {
            format!("{} functions, each with an example file", functions.len())
        },
    }
}

/// Run one example the way a user would: check it, then execute `main` in the
/// VM and return the integer it produces. Shared with `lat example`, so the
/// audit and the command cannot disagree about what "runs" means.
pub(crate) fn evaluate_example(path: &str, program: &str) -> Result<i128, String> {
    let analyzed = pipeline::analyze(path, program, &Options::default());
    if let Some(d) = analyzed.diagnostics.first() {
        return Err(d.message.clone());
    }
    let (lir, _) = crate::erase_checked_for_execution(&analyzed).map_err(|d| d.message)?;
    let mut machine = lattice_vm::machine::Machine::new(&lir);
    let outcome = machine.run("main", Vec::new()).map_err(|d| d.message)?;
    match outcome.rets.as_slice() {
        [lattice_vm::value::Value::Int(n)] => Ok(*n),
        other => Err(format!(
            "`main` returned {} value(s), not the single integer an example answers with",
            other.len()
        )),
    }
}

/// Each example is a complete program that checks, runs, and returns the answer
/// its header declares. An example that does not check is worse than none: it
/// teaches the wrong thing and `GET_EXAMPLE` would hand it out. One that checks
/// but returns another value is a false claim about the library (D-131 L2).
fn examples_check(examples_dir: &Path, index: &Index) -> Check {
    // Each example is an independent analysis and run (~100 of them, D-138).
    // Run them in bounded parallel chunks; results are collected in chunk order
    // so the diagnostic list stays deterministic.
    let examples: Vec<&Entry> = index
        .entries
        .iter()
        .filter(|e| e.example.is_some())
        .collect();
    let count = examples.len();
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2)
        .clamp(1, 8);
    let chunk_size = count.div_ceil(workers).max(1);
    let mut chunks: Vec<Vec<String>> = Vec::new();
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for group in examples.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                let mut bad = Vec::new();
                for entry in group {
                    let item = entry.path();
                    let file = lattice_tool::examples::file_for(examples_dir, &item);
                    let expected = match lattice_tool::examples::check_header(examples_dir, &item) {
                        Ok(expected) => expected,
                        Err(e) => {
                            bad.push(e);
                            continue;
                        }
                    };
                    let program = entry.example.clone().unwrap_or_default();
                    match evaluate_example(&file.display().to_string(), &program) {
                        Ok(answer) if answer == expected => {}
                        Ok(answer) => bad.push(format!(
                            "{item}: `main` returns {answer}, the header says `expect: exit {expected}`"
                        )),
                        Err(message) => bad.push(format!("{item}: {message}")),
                    }
                }
                bad
            }));
        }
        for handle in handles {
            chunks.push(handle.join().expect("example check thread"));
        }
    });
    let bad: Vec<String> = chunks.into_iter().flatten().collect();
    Check {
        id: "stdlib-example-checks",
        claim: "every example file checks, runs, and returns the answer its header declares (§13, D-131)"
            .into(),
        ok: bad.is_empty() && count > 0,
        detail: if !bad.is_empty() {
            format!("{} of {} examples fail: {}", bad.len(), count, list(&bad))
        } else if count == 0 {
            "no example files in the library at all".into()
        } else {
            format!("{count} examples, each checked, run, and answering as declared")
        },
    }
}

/// Runtime entries that hand out memory. A `mem = 0` claim must not reach one:
/// the vec/box/string constructors are the allocations the erasure emits as
/// calls rather than as `Op::Alloc` (a `Box` *is* a one-element vector object,
/// DEVIATIONS D-01.3). A builtin that is not listed stays "not derivable" — the
/// safe answer — rather than being assumed free.
const ALLOCATING_BUILTINS: &[&str] = &[
    "__lat_alloc",
    "__lat_vec_new",
    "__lat_vec_push",
    "__lat_vec_insert",
    "__lat_vec_set",
    "__lat_str_new",
    "__lat_str_push",
    "__lat_str_concat",
];

// The six functions that used to be exempt here (the `Arr[u32, n]`
// search/sort five and `core::hash::sha256`) carry examples since D-30
// closed: the implicit const generic is substituted at the call site, so a
// program calling them checks. There is no exemption list any more — a
// missing example is a missing example.

/// `eff(...)` is declared, and every cost dimension resolves — explicitly,
/// or by synthesis (COST-AUTO §4): a missing dimension or a written
/// `time <= auto` is a derivation the checker owes, not a hole. Whether the
/// derivation exists is `lat check`'s question (E4008 at a `pub` lib
/// boundary); this audit, which reads one file at a time, can only count
/// how much of the library the synthesiser carries, and print the number.
fn clause_declarations(functions: &[&Entry]) -> Check {
    let mut bad = Vec::new();
    let mut synthesised = 0usize;
    for entry in functions {
        let mut problems = Vec::new();
        if entry.eff.is_none() {
            problems.push("no `eff(...)`");
        }
        for dim in ["time", "work", "mem"] {
            match entry.cost.iter().find(|(d, _)| d == dim) {
                Some((_, text)) if text.trim() == "auto" => synthesised += 1,
                Some(_) => {}
                None => synthesised += 1,
            }
        }
        if !problems.is_empty() {
            bad.push(format!("{}: {}", entry.path(), problems.join(", ")));
        }
    }
    let total = functions.len();
    Check {
        id: "stdlib-clauses",
        claim: "every public function declares `eff` and resolves `cost(time, work, mem)` — explicitly or by synthesis (§4.7, COST-AUTO §4)".into(),
        ok: bad.is_empty(),
        detail: if bad.is_empty() {
            format!(
                "{total} functions, all with an effect set and a resolved cost triple ({synthesised} dimensions synthesised)"
            )
        } else {
            format!(
                "{} functions are missing a clause: {}",
                bad.len(),
                list(&bad)
            )
        },
    }
}

/// How much of the written contract surface says `true`.
///
/// `lat fmt --contracts` drops clauses written as `true` — their absence means
/// the same — so what this counts is what authors actually wrote, and the number
/// of clauses says nothing on its own: a library of 199 `requires true`
/// enforces nothing. This check
/// publishes the share, because that share is the thing to watch while
/// contracts are being written: it is a *metric with a verdict of "measured"*,
/// not a policy (no threshold is declared, so none is invented here).
///
/// It fails only when it cannot measure: a file that does not parse, or a
/// library with no contract clause at all — a zero would read like a pass.
fn contract_vacuity(stdlib: &Path) -> Check {
    let mut files = Vec::new();
    collect_lat(stdlib, &mut files);
    files.sort();
    let mut requires = (0usize, 0usize);
    let mut ensures = (0usize, 0usize);
    let mut unreadable = Vec::new();
    for path in &files {
        let Ok(src) = std::fs::read_to_string(path) else {
            unreadable.push(format!("{}: unreadable", path.display()));
            continue;
        };
        let out = lattice_parser::parse_program(0, &src);
        if let Some(d) = out.diagnostics.first() {
            unreadable.push(format!("{}: {}", path.display(), d.message));
            continue;
        }
        count_clauses(&out.program.items, &mut requires, &mut ensures);
    }
    let total = requires.0 + ensures.0;
    let vacuous = requires.1 + ensures.1;
    let share = match vacuous.checked_mul(100).and_then(|v| v.checked_div(total)) {
        Some(percent) => format!("{percent} %"),
        None => "no clauses".to_string(),
    };
    Check {
        id: "contract-vacuity",
        claim: "the share of written `requires`/`ensures` clauses that is literally `true` is published (§4.2, §12.4)"
            .into(),
        ok: unreadable.is_empty() && total > 0,
        detail: if !unreadable.is_empty() {
            format!("{} files do not parse, so the share is not measurable: {}", unreadable.len(), list(&unreadable))
        } else if total == 0 {
            format!("{} files carry no `requires`/`ensures` at all", files.len())
        } else {
            format!(
                "{} clauses in {} files: `requires` {}/{} `true`, `ensures` {}/{} `true` — {share} vacuous",
                total,
                files.len(),
                requires.1,
                requires.0,
                ensures.1,
                ensures.0
            )
        },
    }
}

/// The verification-debt registry of TESTING.md §5 (D-128 T0), as far as the
/// audit can measure it today.
///
/// Five statuses classify a library's obligations: *proved*, *synthesised*,
/// *vacuous*, *taken on faith* and *property-tested*. This check publishes the
/// ones it can count from the parsed library, and says which it cannot:
///
/// * taken on faith — `extern` items, `unsafe` functions and `#[bind]`/
///   `#[foreign]` functions: nothing checks their bodies, so their contracts are
///   trusted, and a debt that the library must cover with tests.
/// * vacuous — `requires`/`ensures` written as `true` (the same count as
///   `contract-vacuity`, which is not a debt by itself but must not be read as
///   proof).
/// * property-tested — `#[test]` functions.
/// * synthesised — published by `stdlib-clauses`, which resolves the cost
///   dimensions this registry does not repeat.
/// * proved — **not published**: the judge's per-clause status is not exposed to
///   the audit yet, so this check does not claim a proved count.
///
/// The check passes when every file parses, so the counts are measurements. It
/// has no threshold: a debt is recorded, not policed (TESTING.md §5, metric
/// before gate).
fn proof_debt(stdlib: &Path) -> Check {
    let mut files = Vec::new();
    collect_lat(stdlib, &mut files);
    files.sort();
    let mut debt = Debt::default();
    let mut unreadable = Vec::new();
    for path in &files {
        let Ok(src) = std::fs::read_to_string(path) else {
            unreadable.push(format!("{}: unreadable", path.display()));
            continue;
        };
        let out = lattice_parser::parse_program(0, &src);
        if let Some(d) = out.diagnostics.first() {
            unreadable.push(format!("{}: {}", path.display(), d.message));
            continue;
        }
        debt.scan(&out.program.items);
    }
    let vacuous = debt.requires.1 + debt.ensures.1;
    let clauses = debt.requires.0 + debt.ensures.0;
    Check {
        id: "proof-debt",
        claim: "the verification-debt registry (TESTING.md §5, D-128 T0) publishes what is taken on faith, vacuous and property-tested; `proved` is not yet measured"
            .into(),
        ok: unreadable.is_empty(),
        detail: if !unreadable.is_empty() {
            format!(
                "{} files do not parse, so the registry is not measurable: {}",
                unreadable.len(),
                list(&unreadable)
            )
        } else {
            format!(
                "taken on faith: {} extern items, {} unsafe functions, {} `#[bind]`/`#[foreign]` functions; vacuous: {vacuous} of {clauses} clauses; property-tested: {} `#[test]` functions; proved: not published yet (the judge's per-clause status is not exposed to the audit)",
                debt.extern_items, debt.unsafe_fns, debt.bound_fns, debt.tests
            )
        },
    }
}

/// The counts `proof_debt` reports, gathered over every item of a library file.
#[derive(Default)]
struct Debt {
    extern_items: usize,
    unsafe_fns: usize,
    bound_fns: usize,
    tests: usize,
    /// `(total, true)` for `requires` and `ensures`, as `count_clauses` counts them.
    requires: (usize, usize),
    ensures: (usize, usize),
}

impl Debt {
    fn scan(&mut self, items: &[lattice_ast::surface::Item]) {
        use lattice_ast::surface::{ImplItem, ItemKind, TraitItem};
        for item in items {
            match &item.kind {
                ItemKind::Fn(f) => {
                    self.free_function(item, f);
                }
                ItemKind::Extern(block) => self.extern_items += block.items.len(),
                ItemKind::Mod(m) => {
                    if let Some(items) = &m.items {
                        self.scan(items);
                    }
                }
                ItemKind::Trait(t) => {
                    for it in &t.items {
                        if let TraitItem::Fn(f) = it {
                            self.clauses(&f.clauses);
                        }
                    }
                }
                ItemKind::Impl(i) => {
                    for it in &i.items {
                        if let ImplItem::Fn(f) = it {
                            self.clauses(&f.clauses);
                            self.unsafe_fns += usize::from(f.is_unsafe);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    /// A free function carries its `unsafe` and its attributes on the item.
    fn free_function(
        &mut self,
        item: &lattice_ast::surface::Item,
        f: &lattice_ast::surface::FnDecl,
    ) {
        self.clauses(&f.clauses);
        self.unsafe_fns += usize::from(f.is_unsafe);
        if item
            .attrs
            .iter()
            .any(|a| matches!(a.name(), "bind" | "foreign"))
        {
            self.bound_fns += 1;
        }
        if item.attrs.iter().any(|a| a.name() == "test") {
            self.tests += 1;
        }
    }

    fn clauses(&mut self, clauses: &lattice_ast::surface::Clauses) {
        count_fn_clauses(clauses, &mut self.requires, &mut self.ensures);
    }
}

/// Every `.lat` under `dir`, recursively.
fn collect_lat(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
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

/// Count one function's `requires`/`ensures`: total, and those written `true`.
fn count_fn_clauses(
    clauses: &lattice_ast::surface::Clauses,
    r: &mut (usize, usize),
    e: &mut (usize, usize),
) {
    use lattice_ast::surface::{ExprKind, Lit};
    let is_true =
        |x: &lattice_ast::surface::Expr| matches!(&x.kind, ExprKind::Lit(Lit::Bool(true)));
    for clause in &clauses.requires {
        r.0 += 1;
        if is_true(clause) {
            r.1 += 1;
        }
    }
    for clause in &clauses.ensures {
        e.0 += 1;
        if is_true(clause) {
            e.1 += 1;
        }
    }
}

/// `(total, `true`)` for `requires` and `ensures`, over every function the items
/// declare — private ones too: a vacuous contract is vacuous wherever it is.
fn count_clauses(
    items: &[lattice_ast::surface::Item],
    requires: &mut (usize, usize),
    ensures: &mut (usize, usize),
) {
    use lattice_ast::surface::{ImplItem, ItemKind, TraitItem};

    for item in items {
        match &item.kind {
            ItemKind::Fn(f) => count_fn_clauses(&f.clauses, requires, ensures),
            ItemKind::Mod(m) => {
                if let Some(items) = &m.items {
                    count_clauses(items, requires, ensures);
                }
            }
            ItemKind::Trait(t) => {
                for it in &t.items {
                    if let TraitItem::Fn(f) = it {
                        count_fn_clauses(&f.clauses, requires, ensures);
                    }
                }
            }
            ItemKind::Impl(i) => {
                for it in &i.items {
                    if let ImplItem::Fn(f) = it {
                        count_fn_clauses(&f.clauses, requires, ensures);
                    }
                }
            }
            _ => {}
        }
    }
}

/// What one function's declaration says, in the units the derivation needs.
#[derive(Clone, Debug, Default)]
struct Declared {
    time: Option<i64>,
    work: Option<i64>,
    mem: Option<i64>,
    eff: Vec<String>,
}

impl Declared {
    fn of(f: &CoreFn) -> Declared {
        let dim = |name: &str| {
            f.cost
                .iter()
                .find(|(d, _)| d == name)
                .and_then(|(_, text)| text.trim().parse::<i64>().ok())
        };
        Declared {
            time: dim("time"),
            work: dim("work"),
            mem: dim("mem"),
            eff: f.eff.clone(),
        }
    }
}

/// `cost`/`eff` validated where a bound can be derived: `mem = 0` and `eff()` by
/// construction, `time`/`work` by call substitution. The detail names how many
/// claims were derived and how many could not be, with the reason.
fn cost_and_eff(stdlib: &Path, functions: &[&Entry]) -> Check {
    let mut validated = 0usize;
    let mut unknown: Vec<String> = Vec::new();
    let mut violated: Vec<String> = Vec::new();
    let mut seen = 0usize;
    let mut template: Vec<String> = Vec::new();
    // A nested module (`std/ser/json`) lives inside its parent's file, so the
    // path is shortened until a file exists: `std/ser/json.lat`, then
    // `std/ser.lat`. Lower each distinct file once, in parallel (the derivation
    // loop below stays serial and deterministic, D-138).
    let mut files: Vec<String> = Vec::new();
    for entry in functions {
        if let Some(file) = lat_file(stdlib, &entry.module) {
            let key = file.to_string_lossy().to_string();
            if !files.contains(&key) {
                files.push(key);
            }
        }
    }
    let workers = std::thread::available_parallelism()
        .map(|n| n.get())
        .unwrap_or(2)
        .clamp(1, 8);
    let chunk_size = files.len().div_ceil(workers).max(1);
    let mut core_by_file: BTreeMap<String, Vec<CoreFn>> = BTreeMap::new();
    std::thread::scope(|scope| {
        let mut handles = Vec::new();
        for group in files.chunks(chunk_size) {
            handles.push(scope.spawn(move || {
                let mut out = Vec::new();
                for key in group {
                    let Ok(src) = std::fs::read_to_string(key) else {
                        continue;
                    };
                    let analyzed = pipeline::analyze(key, &src, &Options::default());
                    let fns = if analyzed.diagnostics.is_empty() {
                        analyzed.core.functions
                    } else {
                        Vec::new()
                    };
                    out.push((key.clone(), fns));
                }
                out
            }));
        }
        for handle in handles {
            for (key, fns) in handle.join().expect("stdlib lower thread") {
                core_by_file.insert(key, fns);
            }
        }
    });
    for entry in functions {
        let Some(file) = lat_file(stdlib, &entry.module) else {
            continue;
        };
        let key = file.to_string_lossy().to_string();
        let Some(cores) = core_by_file.get(&key) else {
            continue;
        };
        // Inside a file a nested module prefixes its functions (`json::to_json`),
        // so the item's own name matches the last segment.
        let suffix = format!("::{}", entry.name);
        let Some(f) = cores
            .iter()
            .find(|f| f.name == entry.name || f.name.ends_with(&suffix))
        else {
            // A generic item is a template: it has a declared signature and no
            // Core body to derive from until it is instantiated (§11.1), which is
            // why the check counts it separately instead of passing it.
            template.push(entry.path());
            continue;
        };
        seen += 1;
        let declared = Declared::of(f);
        let by_hash: BTreeMap<String, &CoreFn> =
            cores.iter().map(|c| (c.hash.hex.clone(), c)).collect();
        let by_name: BTreeMap<String, &CoreFn> = cores
            .iter()
            .map(|c| (last_segment(&c.name).to_string(), c))
            .collect();
        match derive(f, &by_hash, &by_name, &declared) {
            Outcome::Ok => validated += 1,
            Outcome::Unknown(reason) => unknown.push(format!("{}: {reason}", entry.path())),
            Outcome::Violated(why) => violated.push(format!("{}: {why}", entry.path())),
        }
    }
    Check {
        id: "stdlib-cost-eff",
        claim: "`cost`/`eff` are validated where a bound is derivable (§12.4), not only declared"
            .into(),
        ok: violated.is_empty() && validated > 0,
        detail: if !violated.is_empty() {
            format!(
                "{} claims do not hold ({} validated, {} not derivable): {}",
                violated.len(),
                validated,
                unknown.len(),
                list(&violated)
            )
        } else if seen == 0 {
            "no lowered function to derive from".into()
        } else {
            let templates = if template.is_empty() {
                String::new()
            } else {
                format!("; {} generic templates have no Core body", template.len())
            };
            let reasons = if unknown.is_empty() {
                String::new()
            } else {
                format!("; not derivable: {}", list(&unknown))
            };
            format!("{validated} validated{templates}{reasons}")
        },
    }
}

enum Outcome {
    Ok,
    Unknown(String),
    Violated(String),
}

/// Derive what the body costs and what it touches, then compare with what the
/// header claims.
fn derive(
    f: &CoreFn,
    by_hash: &BTreeMap<String, &CoreFn>,
    by_name: &BTreeMap<String, &CoreFn>,
    declared: &Declared,
) -> Outcome {
    let mut allocs = false;
    let mut ffi = false;
    let mut call_time = 0i64;
    let mut callee_eff: Vec<String> = Vec::new();
    let mut unknown_calls: Vec<String> = Vec::new();
    let mut callee_mem_positive: Vec<String> = Vec::new();
    let mut callee_mem_unknown: Vec<String> = Vec::new();
    for region in &f.regions {
        for ins in &region.instrs {
            match &ins.op {
                Op::Alloc { .. } | Op::TryAlloc { .. } | Op::AllocFill { .. } => allocs = true,
                Op::FfiCall { .. } => ffi = true,
                Op::Call { target, .. } => {
                    let name = match target {
                        CallTarget::Hash(h) => by_hash.get(h).map(|c| c.name.clone()),
                        CallTarget::Builtin(n) => Some(n.clone()),
                        CallTarget::Bind(s) => {
                            ffi = true;
                            Some(s.clone())
                        }
                    };
                    if let Some(n) = &name {
                        let symbol = n.split(':').next().unwrap_or(n);
                        if ALLOCATING_BUILTINS.contains(&symbol) {
                            allocs = true;
                        }
                    }
                    let callee = name.as_deref().and_then(|n| {
                        by_name
                            .get(last_segment(n))
                            .copied()
                            .or_else(|| by_name.get(n).copied())
                    });
                    match callee {
                        Some(c) => {
                            let d = Declared::of(c);
                            match d.time {
                                Some(t) => call_time += 1 + t,
                                None => {
                                    unknown_calls.push(format!("`{}` has no constant cost", c.name))
                                }
                            }
                            callee_eff.extend(d.eff);
                            match d.mem {
                                Some(0) => {}
                                Some(_) => callee_mem_positive.push(c.name.clone()),
                                None => callee_mem_unknown.push(c.name.clone()),
                            }
                        }
                        None => unknown_calls.push(match &name {
                            // A runtime builtin's name carries a template hash;
                            // the reader needs the symbol, not the suffix.
                            Some(n) => format!("`{}`", n.split(':').next().unwrap_or(n)),
                            None => "an unresolved call target".to_string(),
                        }),
                    }
                }
                _ => {}
            }
        }
    }

    // `mem = 0` is the claim every pure helper makes; it is exact.
    if declared.mem == Some(0) {
        if allocs {
            return Outcome::Violated("declares `mem = 0` but the body allocates".into());
        }
        if !callee_mem_positive.is_empty() {
            return Outcome::Violated(format!(
                "declares `mem = 0` but calls `{}`, which claims memory",
                list(&callee_mem_positive)
            ));
        }
    }

    // `eff()` means no capability is touched.
    if declared.eff.is_empty() {
        if ffi {
            return Outcome::Violated("declares `eff()` but reaches an FFI call".into());
        }
        if !callee_eff.is_empty() {
            return Outcome::Violated(format!(
                "declares `eff()` but calls a function with effects: `{}`",
                list(&callee_eff)
            ));
        }
    }

    // `time`/`work` by call substitution: a call costs one step plus the callee.
    for (dim, bound) in [("time", declared.time), ("work", declared.work)] {
        if let Some(b) = bound {
            if call_time > b {
                return Outcome::Violated(format!(
                    "declares `{dim} <= {b}` but its calls alone cost {call_time}"
                ));
            }
        }
    }

    let mut reasons = Vec::new();
    if declared.mem == Some(0) && !callee_mem_unknown.is_empty() {
        reasons.push(format!(
            "the memory of `{}` is not declared",
            list(&callee_mem_unknown)
        ));
    }
    if !unknown_calls.is_empty() {
        // A runtime builtin (`__lat_derive_*`) has no `cost` clause anywhere, and
        // a callee outside this file is not available to the derivation: both are
        // "no bound to substitute", reported by count rather than by mangled
        // symbol.
        reasons.push(format!(
            "{} call(s) go to a target with no declared cost",
            unknown_calls.len()
        ));
    }
    if declared.mem != Some(0) {
        reasons.push("a non-zero `mem` bound needs allocation sizes".to_string());
    }
    if reasons.is_empty() {
        Outcome::Ok
    } else {
        Outcome::Unknown(reasons.join("; "))
    }
}

/// The `.lat` file a module's items are written in: the module's own file, or the
/// nearest parent that has one (a nested `mod` is inside its parent's file).
fn lat_file(stdlib: &Path, module: &str) -> Option<std::path::PathBuf> {
    let mut parts: Vec<&str> = module.split('/').collect();
    loop {
        let candidate = stdlib.join(format!("{}.lat", parts.join("/")));
        if candidate.is_file() {
            return Some(candidate);
        }
        parts.pop()?;
        if parts.is_empty() {
            return None;
        }
    }
}

fn last_segment(name: &str) -> &str {
    name.rsplit("::").next().unwrap_or(name)
}

/// A comma-separated list, cut short: a check's detail is read by a human in a
/// terminal, and the full list of a hundred items would hide the first three.
fn list(items: &[String]) -> String {
    const SHOWN: usize = 4;
    if items.is_empty() {
        return "none".into();
    }
    let head = items
        .iter()
        .take(SHOWN)
        .cloned()
        .collect::<Vec<_>>()
        .join("; ");
    if items.len() > SHOWN {
        format!("{head}; … {} more", items.len() - SHOWN)
    } else {
        head
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn scratch(name: &str) -> std::path::PathBuf {
        let dir =
            std::env::temp_dir().join(format!("lat-stdlib-audit-{}-{name}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        // The library lives in `<dir>/stdlib`, its examples beside it in
        // `<dir>/examples`, so parallel tests never share an example file.
        std::fs::create_dir_all(dir.join("stdlib/core")).unwrap();
        dir.join("stdlib")
    }

    /// The library item the fixtures define, without an example attribute: an
    /// example is a file beside the library, never part of it (D-131).
    const GOOD: &str = r##"
/// Whether `n` is even.
pub fn is_even(n: u64) -> bool
  requires n <= 1000
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  n % 2 == 0
}
"##;

    /// The example file that answers for `is_even`, with its two header lines.
    const EXAMPLE: &str = "//! example: core::numeric::is_even\n//! expect: exit 0\nuse core::numeric::is_even;\n\
pub fn main() -> i64 eff() cost(time <= 8, work <= 8, mem <= 8) {\n  if is_even(4u64) { 0 } else { 1 }\n}\n";

    /// Write the example file for `core::numeric::is_even` beside `root`.
    fn write_example(root: &Path, text: &str) {
        let file = root
            .parent()
            .unwrap()
            .join("examples/core/numeric/is_even.lat");
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(file, text).unwrap();
    }

    #[test]
    fn a_complete_function_passes_every_check() {
        let root = scratch("good");
        std::fs::write(root.join("core/numeric.lat"), GOOD).unwrap();
        write_example(&root, EXAMPLE);
        for check in checks(&root) {
            assert!(check.ok, "{}: {}", check.id, check.detail);
        }
    }

    #[test]
    fn a_missing_example_file_is_named() {
        let root = scratch("no-example");
        std::fs::write(root.join("core/numeric.lat"), GOOD).unwrap();
        let checks = checks(&root);
        let examples = find(&checks, "stdlib-examples");
        assert!(
            !examples.ok && examples.detail.contains("is_even"),
            "{}",
            examples.detail
        );
    }

    fn find<'a>(checks: &'a [Check], id: &str) -> &'a Check {
        checks.iter().find(|c| c.id == id).unwrap_or_else(|| {
            panic!(
                "no `{id}` check; got {:?}",
                checks
                    .iter()
                    .map(|c| (c.id, c.detail.as_str()))
                    .collect::<Vec<_>>()
            )
        })
    }

    #[test]
    fn an_example_that_does_not_check_is_a_failure() {
        let root = scratch("bad-example");
        std::fs::write(root.join("core/numeric.lat"), GOOD).unwrap();
        write_example(
            &root,
            &EXAMPLE.replace("is_even(4u64)", "is_even(4u64, 1u64)"),
        );
        let checks = checks(&root);
        let examples = find(&checks, "stdlib-example-checks");
        assert!(!examples.ok, "{}", examples.detail);
    }

    #[test]
    fn an_example_that_runs_to_another_answer_is_a_false_claim() {
        // The program checks and runs, but `main` returns 1 where the header says
        // 0: the library's documented answer is false, and the audit must say so.
        let root = scratch("wrong-answer");
        std::fs::write(root.join("core/numeric.lat"), GOOD).unwrap();
        write_example(
            &root,
            &EXAMPLE.replace("{ 0 } else { 1 }", "{ 1 } else { 0 }"),
        );
        let checks = checks(&root);
        let examples = find(&checks, "stdlib-example-checks");
        assert!(
            !examples.ok
                && examples.detail.contains("returns 1")
                && examples.detail.contains("expect: exit 0"),
            "{}",
            examples.detail
        );
    }

    #[test]
    fn an_inline_example_is_refused_by_the_language() {
        // D-131 Ф3: the attribute is not part of the language any more. The
        // library fails to index, and the message says where the program goes.
        let root = scratch("inline");
        let inline = GOOD.replace(
            "/// Whether `n` is even.\n",
            "#[example(r#\"pub fn main() -> i64 { 0 }\"#)]\n",
        );
        std::fs::write(root.join("core/numeric.lat"), inline).unwrap();
        let checks = checks(&root);
        let index = find(&checks, "stdlib-index");
        assert!(
            !index.ok && index.detail.contains("examples/"),
            "{}",
            index.detail
        );
    }

    #[test]
    fn an_allocation_under_a_zero_mem_claim_is_a_violation() {
        let root = scratch("mem");
        // `mem = 0` while the body allocates: the contract is false, so the
        // derivation must catch it instead of passing the claim through.
        let src = r#"
pub fn boxed(n: u64) -> u64
  eff() cost(time <= 7, work <= 7, mem = 0)
{
  let b: own Box[u64] = Box::new(n);
  let v = b.take();
  v + 1u64
}
"#;
        std::fs::write(root.join("core/boxed.lat"), src).unwrap();
        let checks = checks(&root);
        let cost = find(&checks, "stdlib-cost-eff");
        assert!(
            !cost.ok && cost.detail.contains("mem = 0") && cost.detail.contains("allocates"),
            "{}",
            cost.detail
        );
    }

    #[test]
    fn a_cheap_claim_over_an_expensive_call_is_a_violation() {
        let root = scratch("call");
        let src = r#"
pub fn slow(n: u64) -> u64
  eff() cost(time <= 100, work <= 100, mem = 0)
{
  n * 100u64
}

pub fn fast(n: u64) -> u64
  eff() cost(time <= 50, work <= 50, mem = 0)
{
  slow(n) + 1u64
}
"#;
        std::fs::write(root.join("core/calls.lat"), src).unwrap();
        let checks = checks(&root);
        let cost = find(&checks, "stdlib-cost-eff");
        assert!(
            !cost.ok && cost.detail.contains("its calls alone cost"),
            "{}",
            cost.detail
        );
    }
}
