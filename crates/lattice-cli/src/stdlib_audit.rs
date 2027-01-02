//! §12.4 conformance of the standard library, as `lat audit-repo` measures it.
//!
//! Conformance (suite 26, §16) asks three things of every public `core`/`std`
//! item: a signature reachable by `GET_SIGNATURE`, an `#[example]` program, and
//! `cost`/`eff` numbers that are *validated* rather than merely declared. The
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
    let functions: Vec<&Entry> = index
        .entries
        .iter()
        .filter(|e| e.kind == "fn" && e.container.is_none())
        .collect();
    vec![
        example_coverage(&functions),
        examples_check(stdlib, &index),
        clause_declarations(&functions),
        contract_vacuity(stdlib),
        cost_and_eff(stdlib, &functions),
    ]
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

/// Functions whose `#[example]` cannot exist yet, each with the open deviation
/// that blocks it. An exemption is *named* and counted in the check's detail, so
/// it stays visible: this is not a whitelist of "do not care".
const EXAMPLE_BLOCKED: &[(&str, &str)] = &[
    ("std::search::linear_search", "D-30"),
    ("std::search::binary_search", "D-30"),
    ("std::sort::swap_at", "D-30"),
    ("std::sort::argmin", "D-30"),
    ("std::sort::selection_sort", "D-30"),
    // A digest is an `Arr[u8, 32]`, and the length of a returned array does not
    // survive the call (D-30) while a multi-value return has no cross-module ABI
    // (D-55): `sha256` is the byte form, `sha256_word` is what a program reads.
    ("core::hash::sha256", "D-30/D-55"),
    // The sys surface is implemented over `#[bind]` (D-119 over the D-105
    // dispatcher): a program that calls it splices the bind block and is
    // refused by default-options analysis until the header preflight has
    // validated the boundary (E5003), so its example cannot check in the
    // audit's headless leg. The executing form is regression-tested in
    // `bind_execution::sys_clock_executes_through_the_stdlib_link`.
    ("std::sys::clock::now_nanos", "D-119/D-105"),
    ("std::sys::clock::now_sec", "D-119/D-105"),
    ("std::sys::clock::wall_clock", "D-119/D-105"),
    ("std::sys::fs::open_ro", "D-119/D-105"),
    ("std::sys::fs::open_create", "D-119/D-105"),
    ("std::sys::fs::read_into", "D-119/D-105"),
    ("std::sys::fs::write_from", "D-119/D-105"),
    ("std::sys::fs::close_fd", "D-119/D-105"),
    ("std::sys::fs::seek_to", "D-119/D-105"),
    ("std::sys::fs::sync_fd", "D-119/D-105"),
    ("std::sys::fs::stat_path", "D-119/D-105"),
    ("std::sys::fs::stat_fd", "D-119/D-105"),
    ("std::sys::fs::unlink_path", "D-119/D-105"),
    ("std::sys::fs::rename_path", "D-119/D-105"),
    ("std::sys::fs::mkdir_path", "D-119/D-105"),
    ("std::sys::fs::dir_count", "D-119/D-105"),
    ("std::sys::fs::dir_entry", "D-119/D-105"),
    ("std::sys::fs::is_dot_name", "D-119/D-105"),
    // `std::fs::close` is a module function (see its doc comment in
    // `stdlib/std/fs.lat`), so unlike the inherent `File` methods it is
    // enumerated here: its example would splice the sys bind blocks.
    ("std::fs::close", "D-119/D-105"),
    ("std::fs::create_dir_all", "D-119/D-105"),
    // `std::net::close` likewise: a module function over the sys bind
    // blocks (inherent socket methods are exempt); the executing form
    // is `bind_execution::net_datagrams_execute_over_sys`.
    ("std::net::close", "D-119/D-105"),
    ("std::sys::net::udp_bind", "D-119/D-105"),
    ("std::sys::net::udp_send", "D-119/D-105"),
    ("std::sys::net::udp_recv", "D-119/D-105"),
    ("std::sys::net::udp_close", "D-119/D-105"),
    // `sockaddr_v4` returns the module-private repr(C) `SockaddrIn`:
    // an example program can neither name the type nor read its
    // fields, so nothing observable can be asserted — the executing
    // form is the sys regression above. Its pure ingredients
    // (`swap16`/`swap32`) carry examples of their own.
    ("std::sys::net::sockaddr_v4", "D-119/D-105"),
    ("std::fs::read", "D-119/D-105"),
    ("std::fs::read_dir", "D-119/D-105"),
    ("std::fs::read_to_string", "D-119/D-105"),
    ("std::fs::write", "D-119/D-105"),
    ("std::fs::exists", "D-119/D-105"),
    ("std::fs::metadata", "D-119/D-105"),
    ("std::fs::remove_file", "D-119/D-105"),
    ("std::fs::rename", "D-119/D-105"),
    ("std::sys::rand::fill_bytes", "D-119/D-105"),
    ("std::rand::fill", "D-119/D-105"),
    ("std::sys::stdio::read_from", "D-119/D-105"),
    ("std::sys::stdio::write_to", "D-119/D-105"),
    // The io constructors are pure, but any example that *uses* a handle
    // splices the sys::stdio bind blocks; a construct-only example would
    // be vacuous. Same exemption shape as the sys surface above.
    ("std::io::stdin", "D-119/D-105"),
    ("std::io::stdout", "D-119/D-105"),
    ("std::io::stderr", "D-119/D-105"),
];

/// Every public function has an `#[example]` — the §12.4 half that makes
/// `GET_EXAMPLE` answer for the surface a program actually calls.
fn example_coverage(functions: &[&Entry]) -> Check {
    let mut missing: Vec<String> = Vec::new();
    let mut blocked: Vec<String> = Vec::new();
    for entry in functions.iter().filter(|e| e.example.is_none()) {
        let path = entry.path();
        match EXAMPLE_BLOCKED.iter().find(|(p, _)| *p == path) {
            // `Arr[u32, n]` cannot be instantiated at a call site (D-30), so a
            // program that calls this function does not check: the example that
            // §12.4 wants cannot be written until the const generic is
            // substituted.
            Some((_, why)) => blocked.push(format!("{path} ({why})")),
            None => missing.push(path),
        }
    }
    Check {
        id: "stdlib-examples",
        claim: "every public `core`/`std` function carries an `#[example]` program (§12.4)".into(),
        ok: missing.is_empty(),
        detail: if !missing.is_empty() {
            format!(
                "{} of {} functions have no `#[example]`: {}",
                missing.len(),
                functions.len(),
                list(&missing)
            )
        } else if blocked.is_empty() {
            format!("{} functions, each with an example", functions.len())
        } else {
            format!(
                "{} of {} functions have an example; {} cannot have one yet: {}",
                functions.len() - blocked.len(),
                functions.len(),
                blocked.len(),
                list(&blocked)
            )
        },
    }
}

/// Each example is a complete program the checker accepts. An example that does
/// not compile is worse than none: it teaches the wrong thing and `GET_EXAMPLE`
/// would hand it out.
fn examples_check(stdlib: &Path, index: &Index) -> Check {
    let mut bad = Vec::new();
    let mut count = 0usize;
    for entry in index.entries.iter().filter(|e| e.example.is_some()) {
        count += 1;
        let program = entry.example.clone().unwrap_or_default();
        let path = format!("{}::{} #[example]", entry.module, entry.name);
        let analyzed = pipeline::analyze(&path, &program, &Options::default());
        if let Some(d) = analyzed.diagnostics.first() {
            bad.push(format!("{}: {}", entry.path(), d.message));
        }
    }
    let _ = stdlib;
    Check {
        id: "stdlib-example-checks",
        claim: "every `#[example]` program parses and checks (§13: `audit-repo` validates them)"
            .into(),
        ok: bad.is_empty() && count > 0,
        detail: if !bad.is_empty() {
            format!(
                "{} of {} examples do not check: {}",
                bad.len(),
                count,
                list(&bad)
            )
        } else if count == 0 {
            "no `#[example]` in the library at all".into()
        } else {
            format!("{count} examples, each accepted by `lat check`")
        },
    }
}

/// `eff(...)` and all three `cost` dimensions are declared. A missing dimension
/// is a hole in the contract, not a default: §4.7 gives no meaning to an
/// omitted one.
fn clause_declarations(functions: &[&Entry]) -> Check {
    let mut bad = Vec::new();
    for entry in functions {
        let mut problems = Vec::new();
        if entry.eff.is_none() {
            problems.push("no `eff(...)`");
        }
        for dim in ["time", "work", "mem"] {
            if !entry.cost.iter().any(|(d, _)| d == dim) {
                problems.push(match dim {
                    "time" => "no `time` bound",
                    "work" => "no `work` bound",
                    _ => "no `mem` bound",
                });
            }
        }
        if !problems.is_empty() {
            bad.push(format!("{}: {}", entry.path(), problems.join(", ")));
        }
    }
    Check {
        id: "stdlib-clauses",
        claim: "every public function declares `eff` and `cost(time, work, mem)` (§4.7)".into(),
        ok: bad.is_empty(),
        detail: if bad.is_empty() {
            format!(
                "{} functions, all with an effect set and a cost triple",
                functions.len()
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
/// `lat fmt --contracts` materialises the clauses a function left out as `true`
/// — never stronger than their absence — so the number of clauses says nothing
/// on its own: a library of 199 `requires true` enforces nothing. This check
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

/// `(total, `true`)` for `requires` and `ensures`, over every function the items
/// declare — private ones too: a vacuous contract is vacuous wherever it is.
fn count_clauses(
    items: &[lattice_ast::surface::Item],
    requires: &mut (usize, usize),
    ensures: &mut (usize, usize),
) {
    use lattice_ast::surface::{ExprKind, ImplItem, ItemKind, Lit, TraitItem};
    fn add(
        clauses: &lattice_ast::surface::Clauses,
        r: &mut (usize, usize),
        e: &mut (usize, usize),
    ) {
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
    for item in items {
        match &item.kind {
            ItemKind::Fn(f) => add(&f.clauses, requires, ensures),
            ItemKind::Mod(m) => {
                if let Some(items) = &m.items {
                    count_clauses(items, requires, ensures);
                }
            }
            ItemKind::Trait(t) => {
                for it in &t.items {
                    if let TraitItem::Fn(f) = it {
                        add(&f.clauses, requires, ensures);
                    }
                }
            }
            ItemKind::Impl(i) => {
                for it in &i.items {
                    if let ImplItem::Fn(f) = it {
                        add(&f.clauses, requires, ensures);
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
    let mut core_by_file: BTreeMap<String, Vec<CoreFn>> = BTreeMap::new();
    for entry in functions {
        // A nested module (`std/ser/json`) lives inside its parent's file, so the
        // path is shortened until a file exists: `std/ser/json.lat`, then
        // `std/ser.lat`.
        let Some(file) = lat_file(stdlib, &entry.module) else {
            continue;
        };
        let key = file.to_string_lossy().to_string();
        if !core_by_file.contains_key(&key) {
            let Ok(src) = std::fs::read_to_string(&file) else {
                continue;
            };
            let analyzed = pipeline::analyze(
                file.to_str().unwrap_or("<stdlib>"),
                &src,
                &Options::default(),
            );
            let fns = if analyzed.diagnostics.is_empty() {
                analyzed.core.functions
            } else {
                Vec::new()
            };
            core_by_file.insert(key.clone(), fns);
        }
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
                Op::Alloc { .. }
                | Op::TryAlloc { .. }
                | Op::AllocFill { .. }
                // Building a closure value allocates its environment block in
                // both executors (D-93).
                | Op::MakeClosure { .. } => allocs = true,
                Op::FfiCall { .. } => ffi = true,
                Op::Call { target, .. } => {
                    let name = match target {
                        CallTarget::Hash(h) => by_hash.get(h).map(|c| c.name.clone()),
                        CallTarget::Builtin(n) => Some(n.clone()),
                        CallTarget::Bind(s) => {
                            ffi = true;
                            Some(s.clone())
                        }
                        // A `FnPtr` call's target is a runtime value, not a
                        // symbol this audit can price: it falls through to the
                        // unknown-call accounting below (D-93).
                        CallTarget::Indirect => None,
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
        std::fs::create_dir_all(dir.join("core")).unwrap();
        dir
    }

    const GOOD: &str = r##"
/// Whether `n` is even.
#[example(r#"use core::numeric::is_even;
pub fn main(cap: &Cap[stdio]) -> i64 eff(stdio) cost(time <= 8, work <= 8, mem <= 8) {
  if is_even(4u64) { 0 } else { 1 }
}
"#)]
pub fn is_even(n: u64) -> bool
  requires n <= 1000
  eff() cost(time <= 2, work <= 2, mem = 0)
{
  n % 2 == 0
}
"##;

    #[test]
    fn a_complete_function_passes_every_check() {
        let root = scratch("good");
        std::fs::write(root.join("core/numeric.lat"), GOOD).unwrap();
        for check in checks(&root) {
            assert!(check.ok, "{}: {}", check.id, check.detail);
        }
    }

    #[test]
    fn a_missing_example_is_named() {
        let root = scratch("no-example");
        // Drop the attribute and its program entirely: a half-removed one would be
        // a parse error, and the check would then fail for the wrong reason.
        let start = GOOD.find("#[example(").expect("the fixture has an example");
        let end = GOOD.find("\"#)]").expect("the fixture's example ends") + "\"#)]".len();
        let mut src = String::new();
        src.push_str(&GOOD[..start]);
        src.push_str(&GOOD[end..]);
        std::fs::write(root.join("core/numeric.lat"), src).unwrap();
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
        let src = GOOD.replace("is_even(4u64)", "is_even(4u64, 1u64)");
        std::fs::write(root.join("core/numeric.lat"), src).unwrap();
        let checks = checks(&root);
        let examples = find(&checks, "stdlib-example-checks");
        assert!(!examples.ok, "{}", examples.detail);
    }

    #[test]
    fn an_allocation_under_a_zero_mem_claim_is_a_violation() {
        let root = scratch("mem");
        // `mem = 0` while the body allocates: the contract is false, so the
        // derivation must catch it instead of passing the claim through.
        let src = r#"
pub fn boxed(n: u64) -> u64
  eff() cost(time <= 4, work <= 4, mem = 0)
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
  eff() cost(time <= 1, work <= 1, mem = 0)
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
