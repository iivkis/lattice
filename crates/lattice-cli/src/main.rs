//! `lat` — the LATTICE reference toolchain (SPEC §15.2).
//!
//! Every subcommand shares one pipeline (`pipeline::analyze`), so a report and a
//! build can never disagree about what the program is. Diagnostics are rendered
//! two ways, both from the same data: one CEGSS line per rejection for humans,
//! and the §13 JSON array for tools.

#![forbid(unsafe_code)]

mod acceptance;
mod args;
mod error;
mod lsp;
mod mcp;
mod pipeline;
mod pkg;
mod settings;
mod stdlib_audit;

use args::Args;
use error::{usage_error, CliError};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::FpContract;
use lattice_expand::gates::CrateShape;
use lattice_lir::erase::{
    erase_program, result_layout, validate_program, EraseOptions, EraseReport,
};
use lattice_lir::lir::{LirFn, LirProgram, LirTy};
use lattice_llvm::driver::{build, Artifacts, BuildTarget};
use lattice_llvm::emit::{EmitOptions, NativeResult};
use lattice_llvm::toolchain::Toolchain;
use lattice_runtime::replay::Replay;
use lattice_runtime::verify::{check_replay, ReplayVerdict};
use lattice_runtime::LATR_VERSION;
use lattice_tool::json::{cegss, json_array, json_diagnostic, json_object, Json};
use lattice_tool::{doc, format, mask, rewrite, stats::Stats, view::ssmf_view};
use lattice_vm::container::Claim;
use pipeline::{analyze_file, tool_diagnostic, Options};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::Command;

/// Exit codes: 0 clean, 1 the program was rejected or a test failed, 2 the
/// command line itself was wrong, 3 this build cannot answer (§15.2). The kind
/// is carried by [`CliError`], never by a message's text.
const OK: i32 = 0;
const REJECTED: i32 = 1;
const USAGE: i32 = 2;
/// Command not available in this build (§15.2 exit 3).
const UNAVAILABLE: i32 = 3;

fn main() {
    let argv: Vec<String> = std::env::args().skip(1).collect();
    std::process::exit(run(&argv));
}

fn run(argv: &[String]) -> i32 {
    // §15.2: `--version` is a meta-flag, not a subcommand and not a flag with
    // a value. `mod release-check --version <v>` is parsed separately below.
    if argv
        .first()
        .is_some_and(|arg| arg == "--version" || arg.starts_with("--version="))
    {
        if argv.len() == 1 && argv[0] == "--version" {
            println!("lat {}", env!("CARGO_PKG_VERSION"));
            return OK;
        }
        eprintln!("lat: --version is a meta-flag and takes no arguments");
        return USAGE;
    }
    let args = match Args::parse(argv) {
        Ok(a) => a,
        Err(e) => {
            eprintln!("{}", usage_error(&e));
            return USAGE;
        }
    };
    // §15.2: `lat --help --json` prints the machine inventory and exits 0.
    if args.flag("help") && args.flag("json") && args.command.is_empty() {
        println!("{}", Args::inventory_json().compact());
        return OK;
    }
    if args.command.is_empty() || args.flag("help") {
        print!("{}", Args::help_text());
        return if args.command.is_empty() && !args.flag("help") {
            USAGE
        } else {
            OK
        };
    }
    if let Err(e) = args.validate() {
        eprintln!("{e}");
        return e.exit_code();
    }
    let result = match args.command.as_str() {
        "check" => cmd_check(&args),
        "build" => cmd_build(&args),
        "run" => cmd_run(&args),
        "test" => cmd_test(&args),
        "view" => cmd_view(&args),
        "stats" => cmd_stats(&args),
        "mask" => cmd_mask(&args),
        "doc" => cmd_doc(&args),
        "format" => cmd_format(&args),
        "audit-repo" => cmd_audit(&args),
        "hash" => cmd_hash(&args),
        "mcp" => cmd_mcp(&args),
        // §15.2 commands whose implementation has not landed yet. They are
        // named explicitly (exit 3 = unavailable) rather than treated as typos.
        "verify-bundle" => cmd_verify_bundle(&args),
        "init" => pkg::cmd::run_init(&args),
        "mod" => pkg::cmd::run_mod(&args),
        "replay" => cmd_replay(&args),
        "conformance" => cmd_conformance(&args),
        "lsp" => cmd_lsp(),
        other => Err(usage_error(&format!("unknown command `{other}`"))),
    };
    match result {
        Ok(code) => code,
        // A rejection is rendered by the one §15 renderer, so `--json` applies
        // to a missing input file exactly as it applies to a type error.
        Err(e) if e.diagnostic().is_some() => {
            let (d, path) = e.diagnostic().expect("guarded by the match arm");
            report_one(path, "", d, args.flag("json"))
        }
        Err(e) => {
            eprintln!("{e}");
            e.exit_code()
        }
    }
}

// ---------------------------------------------------------------------------
// Loading and reporting
// ---------------------------------------------------------------------------

/// The single input a command was given: a `.lat` file or the `lat.toml` of a
/// package (§15.2).
fn input(args: &Args) -> Result<&str, CliError> {
    match args.positional.first() {
        Some(p) => Ok(p.as_str()),
        None => Err(usage_error(&format!(
            "`{}` needs a source file or a lat.toml",
            args.command
        ))),
    }
}

/// Is this argument a manifest rather than a program?
fn is_manifest(arg: &str) -> bool {
    std::path::Path::new(arg)
        .file_name()
        .map(|f| f == "lat.toml")
        .unwrap_or(false)
}

/// Resolve the manifest for the command's input (§1.2), searching upwards from
/// the argument — whether that argument is a program or a `lat.toml`.
fn settings_for(args: &Args) -> Result<settings::Settings, Diagnostic> {
    settings::load(std::path::Path::new(input(args).map_err(|e| {
        tool_diagnostic(ErrorCode::Lex, "USAGE", e.to_string())
    })?))
}

/// The source file to compile: the argument itself, or the manifest's `entry`
/// resolved next to the manifest.
fn source_of(args: &Args, st: &settings::Settings) -> Result<String, CliError> {
    let arg = input(args)?;
    if is_manifest(arg) {
        let dir = st
            .source
            .as_ref()
            .and_then(|p| p.parent())
            .map(|p| p.to_path_buf())
            .unwrap_or_else(|| std::path::PathBuf::from("."));
        return Ok(dir.join(&st.manifest.entry).to_string_lossy().to_string());
    }
    Ok(arg.to_string())
}

/// The crate shape the §8 gates see (§1.2: `kind`, `role`, `profile`).
fn shape_of(st: &settings::Settings) -> CrateShape {
    CrateShape {
        kind: st.manifest.kind,
        role: st.manifest.role,
        profile: st.manifest.profile,
        layer_is_core: false,
        layer_is_std_facade: false,
    }
}

/// Pipeline options resolved from the manifest instead of hard-coded defaults.
fn opts_for(st: &settings::Settings) -> Options {
    Options {
        shape: shape_of(st),
        budget_steps: st.manifest.budget_steps,
        local_context: st.manifest.local_context,
        type_budget: st.manifest.type_budget,
        providers_strict: st.manifest.providers == lattice_ast::manifest::ProvidersMode::Strict,
        ..Options::default()
    }
}

/// `--triple T` → the facts `#[cfg]` evaluates against (§3.2). A malformed
/// triple is a usage error: silently keeping the host facts would make
/// `check --triple` a no-op, which is exactly what the inventory forbids.
fn facts_of(args: &Args) -> Result<Option<lattice_expand::cfg::TargetFacts>, CliError> {
    match args.value("triple") {
        None => Ok(None),
        Some(t) => lattice_expand::cfg::TargetFacts::from_triple(t)
            .map(Some)
            .map_err(|e| usage_error(&e)),
    }
}

fn load(args: &Args) -> Result<pipeline::Analyzed, CliError> {
    let st = match settings_for(args) {
        Ok(st) => st,
        // A broken manifest is a diagnostic about the manifest, not about the
        // program: report it in the same channel instead of panicking (D-06).
        Err(d) => {
            let path = input(args).unwrap_or("lat.toml").to_string();
            let src = std::fs::read_to_string(&path).unwrap_or_default();
            return Ok(pipeline::Analyzed {
                path,
                src,
                diagnostics: vec![d],
                core: lattice_ast::core::CoreProgram {
                    functions: Vec::new(),
                },
                expansion: None,
                bundle_caps: None,
                artifact: None,
                discharged: Vec::new(),
                lemma_facts: Vec::new(),
            });
        }
    };
    // §1.3.11: lock consistency runs before compilation for check/build/run/test,
    // and is whole-run fatal. Other commands (view, format, doc, …) do not build.
    if matches!(args.command.as_str(), "check" | "build" | "run" | "test") {
        let mode = match args.value("mod") {
            None => None,
            Some("cache") => Some(lattice_ast::manifest::BuildMod::Cache),
            Some("vendor") => Some(lattice_ast::manifest::BuildMod::Vendor),
            Some(other) => {
                return Err(usage_error(&format!(
                    "`--mod` takes cache|vendor, got `{other}`"
                )))
            }
        };
        if let Err(d) = settings::check_lock(&st, mode) {
            let path = st
                .source
                .as_ref()
                .map(|p| p.display().to_string())
                .unwrap_or_default();
            return Ok(pipeline::Analyzed {
                path,
                src: String::new(),
                diagnostics: vec![d],
                core: lattice_ast::core::CoreProgram {
                    functions: Vec::new(),
                },
                expansion: None,
                bundle_caps: None,
                artifact: None,
                discharged: Vec::new(),
                lemma_facts: Vec::new(),
            });
        }
    }
    // §1.3.9: string imports must name a root requirement present in the build
    // authority (cache or vendor). Whole-run fatal, like lock consistency.
    if matches!(args.command.as_str(), "check" | "build" | "run" | "test") {
        let mode = match args.value("mod") {
            Some("vendor") => Some(lattice_ast::manifest::BuildMod::Vendor),
            Some("cache") => Some(lattice_ast::manifest::BuildMod::Cache),
            _ => None,
        };
        let target = PathBuf::from(input(args).unwrap_or("."));
        let diags = pkg::imports::check(&st, &target, mode);
        if !diags.is_empty() {
            let path = st
                .source
                .as_ref()
                .map(|p| p.display().to_string())
                .unwrap_or_else(|| target.display().to_string());
            return Ok(pipeline::Analyzed {
                path,
                src: String::new(),
                diagnostics: diags,
                core: lattice_ast::core::CoreProgram {
                    functions: Vec::new(),
                },
                expansion: None,
                bundle_caps: None,
                artifact: None,
                discharged: Vec::new(),
                lemma_facts: Vec::new(),
            });
        }
    }
    let path = source_of(args, &st)?;
    let path = path.as_str();
    let mut opts = opts_for(&st);
    opts.facts = facts_of(args)?;
    // §1.3.9: a build with a manifest and a lock has a build list, so the sources
    // of imported modules are attached to the program (cache, `vendor/`, or the
    // local directory of a path module). Without a manifest there is no build
    // list and every string import is `UNKNOWN_IMPORT`, already reported above.
    opts.externs = pkg::load::Sources::from_settings(
        &st,
        match args.value("mod") {
            Some("vendor") => Some(lattice_ast::manifest::BuildMod::Vendor),
            Some("cache") => Some(lattice_ast::manifest::BuildMod::Cache),
            _ => None,
        },
    );
    // §7.2: `lat check` runs the header preflight when `clang` is present, and
    // `lat build` (hence `run`/`test`, which build) runs it unconditionally.
    // Only the commands that answer for the FFI boundary ask: the four above
    // plus `replay`, which re-executes the program and would otherwise refuse
    // every bind trace as never validated (D-105). `view`/`doc`/`format`/`stats`
    // print what is written and make no claim about C compatibility, so they
    // neither shell out to clang nor fail on its absence (D-08).
    opts.preflight = matches!(
        args.command.as_str(),
        "check" | "build" | "run" | "test" | "replay"
    );
    // §11.4/§15.2: a `.latb` argument is a container, and `run` accepts one. Its
    // payload is the checked source, so the analysis runs on the payload rather
    // than on the envelope; the trust step then needs a manifest and the analysed
    // program, which is more than `verify-bundle` has, so it runs here.
    if path.ends_with(".latb") {
        let container = match read_container(path) {
            Ok(c) => c,
            Err(d) => return Ok(broken(path, d)),
        };
        // The payload decides whether the frontend runs at all: a LIR payload was
        // decoded and linearly verified by the container, so there is nothing to
        // analyse and nothing to re-derive (`docs/perf/BENCH.md` §2.16).
        return match lattice_vm::container::payload_of(&container.payload) {
            Ok(lattice_vm::container::Payload::Source(src)) => {
                let a = pipeline::analyze(path, src, &opts);
                Ok(attach_bundle(a, &container, args, &st))
            }
            Ok(lattice_vm::container::Payload::Lir(program)) => {
                Ok(attach_artifact(path, *program, &container, args))
            }
            Err(d) => Ok(broken(path, d)),
        };
    }
    Ok(analyze_file(path, &opts).unwrap_or_else(|e| {
        // A file that cannot be read is a lexical-level rejection, not a crash.
        let d = tool_diagnostic(ErrorCode::Lex, "IO", format!("cannot read `{path}`: {e}"));
        broken(path, d)
    }))
}

/// An analysis that stops before it starts: the subject is the file, and the
/// reason is already a diagnostic.
fn broken(path: &str, d: Diagnostic) -> pipeline::Analyzed {
    pipeline::Analyzed {
        path: path.into(),
        src: String::new(),
        diagnostics: vec![d],
        core: lattice_ast::core::CoreProgram {
            functions: Vec::new(),
        },
        expansion: None,
        bundle_caps: None,
        artifact: None,
        discharged: Vec::new(),
        lemma_facts: Vec::new(),
    }
}

/// Read and parse a `.latb` container. Bytes that are not one are refused, never
/// repaired (§11.4).
fn read_container(path: &str) -> Result<lattice_vm::container::Container, Diagnostic> {
    let bytes = std::fs::read(path).map_err(|e| {
        tool_diagnostic(
            ErrorCode::Bundle,
            "IO",
            format!("cannot read `{path}`: {e}"),
        )
    })?;
    lattice_vm::container::Container::parse(&bytes)
}

/// The trust step of a `.latb` whose payload is the LIR form.
///
/// The container already decoded and validated the program linearly
/// (`lattice_lir::payload::verify`): canonical bytes, per-function content
/// addresses, SSA and control flow, sized types, aggregate table. What is left is
/// what belongs to the container: `lir_hash` against the program in hand, and the
/// mask against the manifest and `--caps`. `canonical_hash` is carried, not
/// compared — there is no Core here to compare it with, and pretending otherwise
/// would be a claim without a check.
fn attach_artifact(
    path: &str,
    program: lattice_lir::LirProgram,
    container: &lattice_vm::container::Container,
    args: &Args,
) -> pipeline::Analyzed {
    let mut a = pipeline::Analyzed {
        path: path.into(),
        src: String::new(),
        diagnostics: Vec::new(),
        core: lattice_ast::core::CoreProgram {
            functions: Vec::new(),
        },
        expansion: None,
        bundle_caps: None,
        artifact: Some(program),
        discharged: Vec::new(),
        lemma_facts: Vec::new(),
    };
    // Commands that answer about a *source* program (doc, format, stats, and the
    // native backends) have nothing to read here. `check`, `run` and `view` do,
    // so they are the ones that accept this form.
    if !matches!(args.command.as_str(), "check" | "run" | "view") {
        a.diagnostics.push(
            bundle_diagnostic(&format!(
                "`{}` reads source, and this bundle carries the LIR payload; `check`, `run` and `view` accept it",
                args.command
            ))
            .with_subcode("LATB_LIR"),
        );
        return a;
    }
    let Some(program) = &a.artifact else {
        return a;
    };
    let lir_hash = program.hash().hex;
    let claim = &container.claim;
    if claim.lir_hash != lir_hash {
        a.diagnostics.push(
            bundle_diagnostic(&format!(
                "bundle lir_hash {} does not match the program in its payload {lir_hash}",
                claim.lir_hash
            ))
            .with_subcode("LIR_MISMATCH"),
        );
        return a;
    }
    // The mask must fit the manifest the bundle is run under, and any `--caps`
    // grant must fit the mask (§11.4 `E8002`). Same rule for both payload forms.
    // A bundle carrying certificates is held to them (§11.4, D-96): every
    // cert-claiming instruction must be justified by a receipt whose derivation
    // re-checks, chained to the declared Core program. A bundle without
    // certificates keeps the legacy path (linear validation by the container,
    // the `lir_hash` check above, the mask here) so older artifacts still run.
    let certs = container.certs.clone();
    let check = |claim: &Claim, _payload: &[u8]| -> Result<(), Diagnostic> {
        match &certs {
            Some(bytes) => lattice_vm::container::verify_cert_bundle(claim, program, bytes),
            None => Ok(()),
        }
    };
    let trust = lattice_vm::container::Trust::Tcb(&check);
    let st = match settings_for(args) {
        Ok(st) => st,
        Err(d) => {
            a.diagnostics.push(d);
            return a;
        }
    };
    match lattice_vm::container::verify(container, trust, &st.manifest, &args.values("caps")) {
        Ok(v) => {
            a.bundle_caps = Some(v.caps);
            a
        }
        Err(d) => {
            a.diagnostics.push(d);
            a
        }
    }
}

/// The trust step of a `.latb` input, run where the analysed program exists
/// (§11.4). Every claim is checked against the program in hand rather than
/// trusted: `canonical_hash` against the checked Core, `lir_hash` against the
/// erased LIR (the `erase(core) == lir` obligation), and the capability mask
/// against the manifest and `--caps`. A bundle that fails keeps its file and
/// gains a diagnostic: it is rejected, not run.
fn attach_bundle(
    mut a: pipeline::Analyzed,
    container: &lattice_vm::container::Container,
    args: &Args,
    st: &settings::Settings,
) -> pipeline::Analyzed {
    if a.failed() {
        return a;
    }
    let refuse = |a: &mut pipeline::Analyzed, d: Diagnostic| a.diagnostics.push(d);
    // The program in hand *is* the payload: `load` analysed `source_of_payload`,
    // so the claims below are checked against exactly the bytes the container
    // carries rather than against a second read of the file.
    let (lir, _erase) = match erase_checked_for_execution(&a) {
        Ok(v) => v,
        Err(d) => {
            refuse(&mut a, d);
            return a;
        }
    };
    let core_hash = core_program_hash(&a.core, &provider_set(&a));
    let lir_hash = lir.hash().hex;
    let check = |claim: &Claim, _payload: &[u8]| -> Result<(), Diagnostic> {
        if claim.canonical_hash != core_hash {
            return Err(bundle_diagnostic(&format!(
                "bundle canonical_hash {} does not match the checked Core {core_hash}",
                claim.canonical_hash
            ))
            .with_subcode("CORE_MISMATCH"));
        }
        if claim.lir_hash != lir_hash {
            return Err(bundle_diagnostic(&format!(
                "bundle lir_hash {} does not match the erased program {lir_hash}",
                claim.lir_hash
            ))
            .with_subcode("LIR_MISMATCH"));
        }
        Ok(())
    };
    // `manifest_hash` is carried, not compared: §11.4 asks for the mask to fit the
    // manifest the bundle is *run* under, which keeps a container portable between
    // projects with the same dependency authority instead of tying it to one.
    // §15.2 no-legacy cleanup removed `run --trusted-pubkey` as an inert flag, and
    // this path does not bring it back: a signature is checked by `verify-bundle`,
    // while `run` does the §11.4 TCB step, which is stronger — it re-derives the
    // claims from the program instead of trusting whoever signed them. A signed
    // bundle with no key to check it against is refused by the container itself
    // (`NO_BUNDLE`), so the flag would only change *who* vouched, not whether
    // anything was checked.
    let trust = lattice_vm::container::Trust::Tcb(&check);
    match lattice_vm::container::verify(container, trust, &st.manifest, &args.values("caps")) {
        Ok(v) => {
            a.bundle_caps = Some(v.caps);
            a
        }
        Err(d) => {
            refuse(&mut a, d);
            a
        }
    }
}

/// The hash that names a checked program: over the `#H` of every function, in a
/// fixed order, in the canonical domain — the same shape as `LirProgram::hash`,
/// so the two claims in a container name two different layers of one program.
/// The provider set joins the function hashes (rule 4): two roots that name
/// different providers over the same bodies are different binaries. An empty
/// set (the overwhelmingly common case) leaves the hash exactly as it was.
fn core_program_hash(core: &lattice_ast::core::CoreProgram, providers: &[String]) -> String {
    let functions: Vec<String> = core.functions.iter().map(|f| f.hash.hex.clone()).collect();
    lattice_vm::container::core_program_hash(&functions, providers)
}

/// The provider set a program names (`docs/design/TESTABILITY.md` §2 rule 4):
/// `kind=WrittenPath` per `provides` entry on any root, sorted and deduped.
/// The spelling is the written clause expression (Block 8) — conservative in
/// the safe direction: two spellings of one provider hash differently rather
/// than one provider hashing as another.
fn provider_set(a: &pipeline::Analyzed) -> Vec<String> {
    fn collect(item: &lattice_ast::surface::Item, out: &mut Vec<String>) {
        match &item.kind {
            lattice_ast::surface::ItemKind::Fn(decl) => {
                for p in &decl.clauses.provides {
                    out.push(format!(
                        "{}={}",
                        p.kind.name,
                        lattice_expand::lower::expr_text(&p.value)
                    ));
                }
            }
            lattice_ast::surface::ItemKind::Mod(m) => {
                if let Some(items) = &m.items {
                    for it in items {
                        collect(it, out);
                    }
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::new();
    if let Some(ex) = &a.expansion {
        for item in &ex.items {
            collect(item, &mut out);
        }
    }
    out.sort();
    out.dedup();
    out
}

/// A `.latb` diagnostic: the container is the subject, not the source line.
fn bundle_diagnostic(msg: &str) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Bundle,
        lattice_ast::Span::dummy(),
        msg.to_string(),
    )
}

/// The §7.2 question this machine cannot answer, if a bind block asked it.
///
/// A bind block is certified only against its C header, and the preflight is the
/// only thing that reads one. "No clang here" and "clang cannot find the header"
/// are not verdicts about the program, so they are not rejections either: the
/// command answers exit 3 (unchecked), the same way `conformance` answers when
/// the native side is missing. The alternative — reporting the bind as
/// unvalidated — would blame the program for the environment (D-08).
fn unverified_ffi(a: &pipeline::Analyzed) -> Option<String> {
    for answer in &a.expansion.as_ref()?.preflight {
        match answer {
            lattice_expand::bind::Preflight::Unavailable { reason } => {
                return Some(format!(
                    "the §7.2 header preflight cannot run here — {reason} (install a working C frontend or point LAT_CLANG at one)"
                ))
            }
            lattice_expand::bind::Preflight::NoHeader { header } => {
                return Some(format!(
                    "`clang` cannot find `{header}`, the header this bind block declares, so the §7.2 header preflight cannot run"
                ))
            }
            _ => {}
        }
    }
    None
}

/// Refuse to answer for the FFI surface when `clang` never saw it: the command
/// prints why and returns exit 3 (D-08).
fn refuse_unverified_ffi(a: &pipeline::Analyzed, command: &str) -> Option<i32> {
    let why = unverified_ffi(a)?;
    eprintln!("lat {command}: {why}; bound prototypes stay unverified (D-08)");
    Some(UNAVAILABLE)
}

/// Print diagnostics and return the exit code they imply.
fn report(a: &pipeline::Analyzed, json: bool, first: bool) -> i32 {
    if json {
        let items = a
            .diagnostics
            .iter()
            .map(|d| json_diagnostic(d, &a.path, &a.src))
            .collect::<Vec<_>>();
        println!("{}", json_array(items).compact());
    } else {
        let shown = if first {
            &a.diagnostics[..a.diagnostics.len().min(1)]
        } else {
            &a.diagnostics[..]
        };
        for d in shown {
            println!("{}", cegss(d, &a.path, &a.src));
        }
    }
    if a.failed() {
        REJECTED
    } else {
        OK
    }
}

/// An input file that cannot be read or written is a rejection with the §15
/// code `E1001/IO` (exit 1) — the same answer `check` gives for the same
/// missing file. It used to be a bare string, which the dispatcher read as a
/// usage error: `lat check nope.lat` exited 1 and `lat format nope.lat` exited
/// 2 for the same cause (D-85).
fn io_error(path: &str, action: &str, e: &std::io::Error) -> CliError {
    CliError::Rejected {
        diagnostic: tool_diagnostic(
            ErrorCode::Lex,
            "IO",
            format!("cannot {action} `{path}`: {e}"),
        ),
        path: Some(path.to_string()),
    }
}

/// Report a diagnostic that has no source file (manifest, capability grant).
fn report_diagnostic(d: &Diagnostic, json: bool) -> i32 {
    report_one("", "", d, json)
}

fn report_one(path: &str, src: &str, d: &Diagnostic, json: bool) -> i32 {
    if json {
        println!(
            "{}",
            json_array(vec![json_diagnostic(d, path, src)]).compact()
        );
    } else {
        println!("{}", cegss(d, path, src));
    }
    REJECTED
}

// ---------------------------------------------------------------------------
// check
// ---------------------------------------------------------------------------

fn cmd_check(args: &Args) -> Result<i32, CliError> {
    let a = load(args)?;
    // A program's own diagnostics win over the environment's inability: if the
    // program is wrong, saying so is more useful than "cannot answer" (D-08).
    if a.failed() {
        return Ok(report(&a, args.flag("json"), args.flag("first")));
    }
    if let Some(code) = refuse_unverified_ffi(&a, "check") {
        return Ok(code);
    }
    Ok(report(&a, args.flag("json"), args.flag("first")))
}

// ---------------------------------------------------------------------------
// build
// ---------------------------------------------------------------------------

fn target_of(name: &str) -> Result<BuildTarget, String> {
    Ok(match name {
        "llvm" => BuildTarget::Exe,
        "llvm-ir" => BuildTarget::LlvmIr,
        "c-lib" => BuildTarget::StaticLib,
        "c-shared" => BuildTarget::SharedLib,
        // `lbc` never reaches here: `cmd_build` writes the container itself
        // before asking the native driver for a target (§11.4).
        "lbc" => return Err("`--target lbc` is written by `cmd_build`, not the driver".into()),
        other => {
            return Err(format!(
                "unknown target `{other}` (expected llvm, llvm-ir, c-lib or c-shared)"
            ))
        }
    })
}

fn cmd_build(args: &Args) -> Result<i32, CliError> {
    let target_name = args
        .value("target")
        .ok_or_else(|| usage_error("`build` needs `--target <llvm|llvm-ir|lbc|c-lib|c-shared>`"))?
        .to_string();
    // §11.4: `lbc` is the VM's own artifact, not a native one, so it does not go
    // through the LLVM driver at all.
    if target_name == "lbc" {
        return build_bundle(args);
    }
    let target = target_of(&target_name).map_err(|e| usage_error(&e))?;
    let out = args
        .value("o")
        .ok_or_else(|| usage_error("`build` needs `-o <out>`"))?
        .to_string();
    let a = load(args)?;
    if a.failed() {
        return Ok(report(&a, args.flag("json"), args.flag("first")));
    }
    if let Some(code) = refuse_unverified_ffi(&a, "build") {
        return Ok(code);
    }
    // `load` already refused a broken manifest above, so this re-read cannot
    // fail for a reason the report has not shown.
    let st = settings_for(args).map_err(CliError::rejected)?;
    let fp = st.manifest.fp;
    if args.flag("freestanding") {
        if target != BuildTarget::Exe {
            return Err(usage_error(
                "`--freestanding` applies to `--target llvm` only",
            ));
        }
        return build_with(&a, BuildTarget::FreestandingObj, &out, args, fp);
    }
    build_with(&a, target, &out, args, fp)
}

/// `lat build --target lbc -o out.latb` (§11.4, §15.2): write the container the
/// VM runs. The claims are the three hashes the trust step re-derives, so a
/// reader can refuse a bundle whose payload does not mean what it claims; the
/// capability mask is the manifest's, which is what the program was built for.
/// Assemble the §11.4 certificate bundle for a freshly erased program
/// (D-96). Pairing is by content, not by name: each LIR function names the
/// Core function it was erased from (`core_hash`), the instance Core carries
/// the `CertRef` of every discharged instruction in order, and the final LIR
/// program carries the cert-claiming instructions in the same relative order
/// (erasure, literal folding and promotion never drop or reorder an
/// arithmetic instruction). Any mismatch — a count that differs, a hash with
/// no retained discharge — returns `None`: the bundle is written whole or
/// not at all, and a program without one keeps the previous form.
fn cert_bundle_for(
    a: &pipeline::Analyzed,
    lir: &lattice_lir::LirProgram,
    providers: &[String],
) -> Option<Vec<u8>> {
    use lattice_vm::container::is_cert_claiming;
    let (exec_core, _validation) = a.execution_cores();
    let origins: std::collections::HashMap<&str, &lattice_ast::core::CoreFn> = exec_core
        .functions
        .iter()
        .map(|f| (f.hash.hex.as_str(), f))
        .collect();
    let discharged: std::collections::HashMap<&str, &pipeline::DischargedObligation> = a
        .discharged
        .iter()
        .map(|d| (d.cert_hash.as_str(), d))
        .collect();
    let mut receipts = Vec::new();
    for (fi, lf) in lir.functions.iter().enumerate() {
        let mut sites: Vec<(u32, u32)> = Vec::new();
        for region in &lf.regions {
            let mut ordinal = 0u32;
            for instr in &region.instrs {
                if is_cert_claiming(instr) {
                    sites.push((region.id, ordinal));
                    ordinal += 1;
                }
            }
        }
        if sites.is_empty() {
            continue;
        }
        let origin = origins.get(lf.core_hash.hex.as_str())?;
        let origin_certs: Vec<&lattice_ast::core::CertRef> = origin
            .regions
            .iter()
            .flat_map(|r| r.instrs.iter())
            .filter_map(|i| i.cert.as_ref())
            .collect();
        if origin_certs.len() != sites.len() {
            return None;
        }
        for (cert_ref, (region_id, ordinal)) in origin_certs.into_iter().zip(sites) {
            let d = discharged.get(cert_ref.hash.as_str())?;
            receipts.push(lattice_vm::cert_ser::CertReceipt {
                core_function: lf.core_hash.hex.clone(),
                obligation: d.obligation,
                kind: d.kind.clone(),
                goal: d.goal.clone(),
                cert: d.cert.clone(),
                cert_hash: lattice_vm::cert_ser::receipt_hash(&d.goal, &d.cert).ok()?,
                lir_function: fi as u32,
                lir_region: region_id,
                lir_ordinal: ordinal,
            });
        }
    }
    let data = lattice_vm::cert_ser::CertBundleData {
        core_functions: a
            .core
            .functions
            .iter()
            .map(|f| f.hash.hex.clone())
            .collect(),
        providers: providers.to_vec(),
        erased_from: lir
            .functions
            .iter()
            .map(|f| f.core_hash.hex.clone())
            .collect(),
        lemmas: a.lemma_facts.clone(),
        receipts,
    };
    lattice_vm::cert_ser::encode_bundle(&data).ok()
}

fn build_bundle(args: &Args) -> Result<i32, CliError> {
    let out = args
        .value("o")
        .ok_or_else(|| usage_error("`build` needs `-o <out>`"))?
        .to_string();
    let a = load(args)?;
    if a.failed() {
        return Ok(report(&a, args.flag("json"), args.flag("first")));
    }
    if let Some(code) = refuse_unverified_ffi(&a, "build") {
        return Ok(code);
    }
    let st = settings_for(args).map_err(CliError::rejected)?;
    let (lir, _erase) = match erase_checked_for_execution(&a) {
        Ok(value) => value,
        Err(d) => return Ok(report_one(&a.path, &a.src, &d, args.flag("json"))),
    };
    let providers = provider_set(&a);
    // The §11.4 certificate bundle (D-96): one receipt per cert-claiming
    // instruction, so a reader holding no Core program re-checks the
    // discharges instead of trusting the opcode names. Fail-closed: a program
    // whose receipts cannot be paired completely is written without a bundle
    // (the previous form), never with a partial one.
    let certs = cert_bundle_for(&a, &lir, &providers);
    let claim = Claim {
        canonical_hash: core_program_hash(&a.core, &providers),
        lir_hash: lir.hash().hex,
        manifest_hash: lattice_vm::container::manifest_hash(&st.manifest),
        caps: st.manifest.capabilities.clone(),
        has_bundle: certs.is_some(),
    };
    // The payload is the executable program, not the source it was derived from:
    // a reader then decodes and validates linearly instead of running the frontend
    // (`docs/perf/BENCH.md` §2.16). The container, the claims and the mask are the same
    // for both forms (`docs/design/DIRECTION.md` §11).
    let payload = match lattice_vm::container::payload_of_lir(&lir) {
        Ok(p) => p,
        Err(d) => return Ok(report_one(&a.path, &a.src, &d, args.flag("json"))),
    };
    let container = match &certs {
        Some(bytes) => {
            lattice_vm::container::Container::new_certified(claim, payload, bytes.clone())
        }
        None => lattice_vm::container::Container::new(claim, payload),
    };
    let bytes = container.encode();
    if let Err(e) = std::fs::write(&out, &bytes) {
        return Err(io_error(&out, "write", &e));
    }
    if !args.flag("json") {
        println!(
            "wrote {out} ({} bytes, core #{}, lir #{})",
            bytes.len(),
            container.claim.canonical_hash,
            container.claim.lir_hash
        );
    }
    Ok(OK)
}

/// Preserve source-level `Result` layout information for the native `main`
/// shim.  LIR alone contains only an opaque aggregate pointer, so deriving an
/// error payload from that pointer would be ambiguous after erasure.
fn native_result_metadata(a: &pipeline::Analyzed) -> BTreeMap<String, NativeResult> {
    let Some(expansion) = a.expansion.as_ref() else {
        return BTreeMap::new();
    };
    let layout = pipeline::layout_env(expansion);
    a.core
        .functions
        .iter()
        .filter_map(|function| {
            let [return_ty] = function.rets.as_slice() else {
                return None;
            };
            let result = result_layout(return_ty, &layout)?;
            Some((
                function.name.clone(),
                NativeResult {
                    size: result.size,
                    align: result.align,
                    error_offset: result.error_offset,
                    error_ty: result.error_ty,
                },
            ))
        })
        .collect()
}

fn build_with(
    a: &pipeline::Analyzed,
    target: BuildTarget,
    out: &str,
    args: &Args,
    fp: FpContract,
) -> Result<i32, CliError> {
    let (lir, _erase) = match erase_checked_for_execution(a) {
        Ok(value) => value,
        Err(d) => return Ok(report_one(&a.path, &a.src, &d, false)),
    };
    let emit = EmitOptions {
        triple: args.value("triple").map(|t| t.to_string()),
        // §11.3: the FP contract is a property of the package (D-84), so the
        // artifact cannot depend on how the command was typed.
        strict_fp: fp == FpContract::Strict,
        emit_main: target == BuildTarget::Exe,
        native_results: native_result_metadata(a),
    };
    let toolchain = Toolchain::detect();
    match build(&lir, &emit, target, &toolchain, out) {
        Ok(artifacts) => {
            if let Some(header) = args.value("emit-header") {
                if let Err(e) = std::fs::write(header, Artifacts::header(&lir)) {
                    let d = tool_diagnostic(
                        ErrorCode::Backend,
                        "HEADER",
                        format!("cannot write `{header}`: {e}"),
                    );
                    return Ok(report_one(&a.path, &a.src, &d, false));
                }
                if !args.flag("quiet") {
                    println!("wrote {header}");
                }
            }
            if !args.flag("quiet") {
                match &artifacts.output {
                    Some(p) => println!("wrote {p}"),
                    None => print!("{}", artifacts.ir),
                }
            }
            Ok(OK)
        }
        Err(d) => Ok(report_one(&a.path, &a.src, &d, false)),
    }
}

// ---------------------------------------------------------------------------
// run / test
// ---------------------------------------------------------------------------

#[cfg(test)]
fn value_of(text: &str) -> Result<lattice_vm::value::Value, String> {
    use lattice_vm::value::Value;
    match text {
        "true" => return Ok(Value::Bool(true)),
        "false" => return Ok(Value::Bool(false)),
        "()" | "unit" => return Ok(Value::Unit),
        _ => {}
    }
    if let Ok(i) = text.parse::<i128>() {
        return Ok(Value::Int(i));
    }
    if let Ok(f) = text.parse::<f64>() {
        return Ok(Value::float(f));
    }
    Err(format!(
        "cannot read `{text}` as a value (integers, `true`/`false`, floats and `()` only)"
    ))
}

/// Read a command-line value as the *parameter's* type.
///
/// `--arg 3` for an `f64` parameter means `3.0`: the entry signature is known, so
/// the conversion belongs here. Passing an integer where the program expects a
/// float made every float operation on it fail with `unsupported LIR op fMul`,
/// which is a property of the reader, not of the program.
fn int_in_range(i: i128, bits: u8, signed: bool) -> bool {
    match (bits, signed) {
        (128, true) => true,
        (128, false) => i >= 0,
        (bits, true) if matches!(bits, 8 | 16 | 32 | 64) => {
            let min = -(1i128 << (bits - 1));
            let max = (1i128 << (bits - 1)) - 1;
            i >= min && i <= max
        }
        (bits, false) if matches!(bits, 8 | 16 | 32 | 64) => i >= 0 && i < (1i128 << bits),
        _ => false,
    }
}

/// Convert an integral floating-point spelling without allowing the `as`
/// conversion to saturate an out-of-range value into a plausible integer.
fn float_to_integer(f: f64, bits: u8, signed: bool) -> Option<i128> {
    if !f.is_finite() || f.fract() != 0.0 || !matches!(bits, 8 | 16 | 32 | 64 | 128) {
        return None;
    }
    // For signed values the upper bound is exclusive; for unsigned values it
    // is 2^bits. The VM stores integers in i128, so unsigned 128-bit input is
    // accepted only through the representable i128::MAX boundary.
    let exponent = if bits == 128 && !signed {
        127
    } else if signed {
        bits - 1
    } else {
        bits
    } as i32;
    let upper = 2f64.powi(exponent);
    let lower = if signed { -upper } else { 0.0 };
    if f < lower || f >= upper {
        return None;
    }
    let i = f as i128;
    int_in_range(i, bits, signed).then_some(i)
}

fn value_for(ty: &LirTy, text: &str) -> Result<lattice_vm::value::Value, String> {
    use lattice_vm::value::Value;
    match ty {
        LirTy::Float { kind } => {
            let f = text
                .parse::<f64>()
                .map_err(|_| format!("cannot read `{text}` as `{}`", kind.name()))?;
            // Rounded once to the entry's own format; a finite input that
            // overflows it is refused rather than silently becoming an
            // infinity the caller never asked for.
            let rounded = kind.round(f);
            if f.is_finite() && rounded.is_infinite() {
                return Err(format!(
                    "`{text}` is outside the range of `{}`",
                    kind.name()
                ));
            }
            Ok(Value::float(rounded))
        }
        LirTy::Bool => match text {
            "true" | "1" => Ok(Value::Bool(true)),
            "false" | "0" => Ok(Value::Bool(false)),
            _ => Err(format!("cannot read `{text}` as `bool`")),
        },
        LirTy::Unit => Ok(Value::Unit),
        LirTy::Int { bits, signed } => {
            let type_name = ty.c_name();
            let invalid =
                || format!("cannot read `{text}` as `{type_name}`: integer is out of range");
            if let Ok(i) = text.parse::<i128>() {
                if int_in_range(i, *bits, *signed) {
                    return Ok(Value::Int(i));
                }
                return Err(invalid());
            }
            if !signed {
                if let Ok(u) = text.parse::<u128>() {
                    if u <= i128::MAX as u128 && int_in_range(u as i128, *bits, *signed) {
                        return Ok(Value::Int(u as i128));
                    }
                    return Err(invalid());
                }
            }
            // `--arg 3.0` for an integer parameter remains accepted when it is
            // integral, but range checking happens before the cast.
            let f = text.parse::<f64>().map_err(|_| invalid())?;
            let i = float_to_integer(f, *bits, *signed).ok_or_else(invalid)?;
            Ok(Value::Int(i))
        }
        _ => Err(format!(
            "cannot read `{text}` as unsupported entry type `{}`",
            ty.c_name()
        )),
    }
}

fn entry_function<'a>(lir: &'a LirProgram, entry: &str) -> Result<&'a LirFn, CliError> {
    lir.functions
        .iter()
        .find(|f| f.name == entry)
        .ok_or_else(|| usage_error(&format!("unknown entry `{entry}`")))
}

/// Parse process-style entry arguments according to the erased entry signature.
/// `run` and `replay` must not disagree about integer widths, floats, booleans,
/// or arity: both invoke the same VM entry point.
fn entry_arguments(
    function: &LirFn,
    entry: &str,
    raw_args: &[String],
) -> Result<Vec<lattice_vm::value::Value>, CliError> {
    if raw_args.len() != function.params.len() {
        return Err(usage_error(&format!(
            "entry `{entry}` expects {} argument(s), but {} were supplied",
            function.params.len(),
            raw_args.len()
        )));
    }
    function
        .params
        .iter()
        .zip(raw_args)
        .map(|((_, ty), raw)| value_for(ty, raw).map_err(|e| usage_error(&e)))
        .collect()
}

fn suite_selection(value: Option<&str>) -> Result<Option<usize>, CliError> {
    match value {
        None | Some("all") => Ok(None),
        Some(text) => {
            let suite = text.parse::<usize>().map_err(|_| {
                usage_error("`test --suite` expects `all` or an integer from 1 to 33")
            })?;
            if (1..=33).contains(&suite) {
                Ok(Some(suite))
            } else {
                Err(usage_error(
                    "`test --suite` expects `all` or an integer from 1 to 33",
                ))
            }
        }
    }
}

fn cmd_run(args: &Args) -> Result<i32, CliError> {
    let a = load(args)?;
    if a.failed() {
        return Ok(report(&a, args.flag("json"), args.flag("first")));
    }
    if let Some(code) = refuse_unverified_ffi(&a, "run") {
        return Ok(code);
    }
    let entry = match args.value("entry") {
        Some(e) => e.to_string(),
        None => default_entry(&a)?,
    };
    let (lir, _erase) = match erase_checked_for_execution(&a) {
        Ok(value) => value,
        Err(d) => return Ok(report_one(&a.path, &a.src, &d, args.flag("json"))),
    };
    let function = entry_function(&lir, &entry)?;
    let vals = entry_arguments(function, &entry, &args.values("arg"))?;
    // §4.4: the runtime grant ⊆ manifest `[capabilities] allowed` (E8002), and
    // §1.2/§12.6: `deterministic` selects the single-thread schedule. Both come
    // from `settings::resolve_run`, which is unit-tested directly.
    let st = match settings_for(args) {
        Ok(st) => st,
        Err(d) => return Ok(report_diagnostic(&d, false)),
    };
    let rs = match settings::resolve_run(&st, args.value("caps"), args.flag("deterministic")) {
        Ok(rs) => rs,
        Err(d) => return Ok(report_diagnostic(&d, false)),
    };
    // `--trace` is an implementation-local producer for the `.latr` format:
    // §15.2 specifies replay, but does not reserve a run flag for writing one.
    // The VM currently emits capability checks and deterministic `par` schedule
    // events; a program with no such events deliberately produces an empty v3
    // trace rather than invented events.
    let trace_path = args.value("trace");
    let trace =
        trace_path.map(|_| std::sync::Arc::new(lattice_runtime::recorder::Recorder::new(0)));
    // §11.4: a bundle declares the capabilities it was built with, so a run of one
    // cannot be granted more than that even when the manifest allows it.
    let caps = match &a.bundle_caps {
        Some(mask) => rs
            .caps
            .iter()
            .filter(|c| mask.iter().any(|m| m == *c))
            .cloned()
            .collect::<Vec<String>>(),
        None => rs.caps.clone(),
    };
    let mut machine = lattice_vm::machine::Machine::new(&lir).with_caps(caps);
    if let Some(recorder) = &trace {
        machine = machine.with_trace(recorder.clone());
    }
    // `LAT_STATS` is an implementation-local measurement switch, so it cannot
    // add a `run` flag (a flag a command does not read would be a usage error);
    // it reports to stderr, which `--json` keeps clean.
    let stats = lattice_ast::debug::stats();
    if let Some(level) = stats {
        machine = machine.with_stats(level >= 2);
    }
    let started = std::time::Instant::now();
    let outcome = machine.run(&entry, vals);
    if stats.is_some() {
        machine.finish_stats(started.elapsed());
        if let Some(stats) = machine.stats() {
            eprint!("{}", stats.report());
        }
    }
    machine.finish_jit_stats();
    if let Some(stats) = machine.jit_stats() {
        eprint!("{}", stats.report());
    }
    if let (Some(path), Some(recorder)) = (trace_path, &trace) {
        recorder.close();
        if let Err(error) = std::fs::write(path, recorder.encode()) {
            let d = Diagnostic::new(
                ErrorCode::Bundle,
                lattice_ast::Span::dummy(),
                format!("cannot write trace `{path}`: {error}"),
            )
            .with_subcode("TRACE_IO");
            return Ok(report_one(&a.path, &a.src, &d, args.flag("json")));
        }
    }
    // §12.2: the bytes a program wrote with `print!`/`println!`/`eprint!`
    // go to the real streams, in the order the program wrote them and before the
    // entry result line. Under `--json` stdout carries the report, so the
    // program's own stdout goes to stderr rather than corrupting it.
    let (program_out, program_err) = machine.take_output();
    if !program_out.is_empty() || !program_err.is_empty() {
        use std::io::Write;
        let mut out = std::io::stdout();
        let mut err = std::io::stderr();
        if !program_out.is_empty() {
            if args.flag("json") {
                let _ = err.write_all(&program_out);
            } else {
                let _ = out.write_all(&program_out);
                // The result line is the CLI's own report, not the program's
                // output: a program whose last byte is not a newline would
                // otherwise have its last line glued to it.
                if !program_out.ends_with(b"\n") {
                    let _ = out.write_all(b"\n");
                }
            }
        }
        if !program_err.is_empty() {
            let _ = err.write_all(&program_err);
        }
        let _ = out.flush();
        let _ = err.flush();
    }
    match outcome {
        Ok(outcome) => {
            let text = outcome
                .rets
                .iter()
                .map(value_text)
                .collect::<Vec<_>>()
                .join(", ");
            if !text.is_empty() {
                println!("{text}");
            }
            if let Some(tag) = outcome.pending {
                println!("pending @{tag}");
            }
            Ok(OK)
        }
        Err(d) => Ok(report_one(&a.path, &a.src, &d, args.flag("json"))),
    }
}

fn default_entry(a: &pipeline::Analyzed) -> Result<String, CliError> {
    let names = match &a.artifact {
        Some(program) => program.functions.iter().map(|f| f.name.clone()).collect(),
        None => a.function_names(),
    };
    if names.iter().any(|n| n == "main") {
        return Ok("main".into());
    }
    if names.len() == 1 {
        return Ok(names[0].clone());
    }
    Err(usage_error(&format!(
        "`run` needs `--entry`: the file defines {} functions ({})",
        names.len(),
        names.join(", ")
    )))
}

/// Erasure options for an analysed program: the enum names of its type table,
/// so enum values keep a layout when they cross a region boundary (§11.1).
fn erase_options_for_core(
    a: &pipeline::Analyzed,
    core: &lattice_ast::core::CoreProgram,
) -> EraseOptions {
    let layout = a
        .expansion
        .as_ref()
        .map(pipeline::layout_env)
        .unwrap_or_default();
    let mut opts = EraseOptions::new(layout);
    if let Some(x) = &a.expansion {
        collect_exports(&x.items, &mut Vec::new(), core, &mut opts);
    }
    opts
}

/// Collect the source-level export declarations and attach them to the fully
/// qualified Core names produced by lowering. Keeping this here, rather than
/// in erasure itself, means `EraseOptions` remains useful to library clients
/// that construct a Core program directly.
fn collect_exports(
    items: &[lattice_ast::surface::Item],
    module: &mut Vec<String>,
    core: &lattice_ast::core::CoreProgram,
    opts: &mut EraseOptions,
) {
    use lattice_ast::surface::{AttrArg, AttrValue, ItemKind};
    for item in items {
        match &item.kind {
            ItemKind::Mod(m) => {
                if let Some(inner) = &m.items {
                    module.push(m.name.name.clone());
                    collect_exports(inner, module, core, opts);
                    module.pop();
                }
            }
            ItemKind::Fn(decl) => {
                let Some(attr) = item.attrs.iter().find(|a| a.name() == "export") else {
                    continue;
                };
                let symbol = match attr {
                    lattice_ast::surface::Attr::Plain { args, .. } => {
                        args.iter().find_map(|arg| match arg {
                            AttrArg::Lit(AttrValue::Str(s))
                            | AttrArg::NameValue(_, AttrValue::Str(s)) => Some(s.clone()),
                            _ => None,
                        })
                    }
                    _ => None,
                };
                let qualified = if module.is_empty() {
                    decl.name.name.clone()
                } else {
                    format!("{}::{}", module.join("::"), decl.name.name)
                };
                let Some(function) = core.functions.iter().find(|f| f.name == qualified) else {
                    continue;
                };
                opts.exports.insert(function.name.clone());
                if let Some(symbol) = symbol {
                    opts.export_symbols.insert(function.name.clone(), symbol);
                }
            }
            _ => {}
        }
    }
}

fn erasure_layout_error(message: &str) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Erasure,
        lattice_ast::Span::dummy(),
        message.to_string(),
    )
    .with_subcode("LIR_INVALID")
}

/// Erase and reject an inconsistent LIR before it reaches an executor/backend.
fn erase_checked_with_core(
    a: &pipeline::Analyzed,
    core: &lattice_ast::core::CoreProgram,
) -> Result<(LirProgram, EraseReport), Diagnostic> {
    let (lir, report) = erase_program(core, &erase_options_for_core(a, core));
    if let Some(error) = report.layout_errors.first() {
        return Err(erasure_layout_error(error));
    }
    validate_program(&lir)?;
    Ok((lir, report))
}

/// The LIR that `view --lir` shows, and the Core it could not show.
///
/// A viewer must show what an executor would receive — the monomorphised
/// instances — because that is the only LIR the backends ever see (D-81). The
/// templates behind them are *not* erased: one is not executable LIR at all, and
/// erasing it invents a signature (`fn id() -> ()` for `fn id[T](x: T) -> T`) or
/// fails with a value-count error that says nothing about the program. The
/// templates are returned instead, so the caller can print their declared
/// signature.
///
/// What is *not* papered over is a layout: a template whose const generic or
/// enum payload never closed still fails here with `E5006`, exactly as the
/// executors fail, because the alternative is a fabricated concrete layout
/// (D-30). That check runs on both cores, so an unresolved template cannot hide
/// behind the fact that no instance needed it.
fn erase_for_view(a: &pipeline::Analyzed) -> Result<(LirProgram, Vec<String>), Diagnostic> {
    // A bundle that carries the LIR payload *is* the layer this view prints.
    if let Some(program) = &a.artifact {
        return Ok((program.clone(), Vec::new()));
    }
    let (core, validation) = a.execution_cores();
    for template_core in [&validation, &a.core] {
        let (_, report) = erase_program(template_core, &erase_options_for_core(a, template_core));
        if let Some(error) = report.layout_errors.first() {
            return Err(erasure_layout_error(error));
        }
    }
    let (lir, _report) = erase_checked_with_core(a, &core)?;
    // "This template has an instance" is a prefix test — an instance is named
    // `template@<suffix>` — plus the plain name, because a function with no
    // generics at all keeps it and is not a template in the first place.
    let uninstantiated = a
        .core
        .functions
        .iter()
        .filter(|f| {
            !lir.functions
                .iter()
                .any(|i| i.name == f.name || i.name.starts_with(&format!("{}@", f.name)))
        })
        .map(|f| {
            let ps = f
                .params
                .iter()
                .map(|p| format!("{}: {}", p.name, type_text(&p.ty)))
                .collect::<Vec<_>>()
                .join(", ");
            let rs = f.rets.iter().map(type_text).collect::<Vec<_>>().join(", ");
            format!(
                "fn {}({}) -> {}  [template: declared signature, no instance to erase]",
                f.name,
                ps,
                if rs.is_empty() { "()".to_string() } else { rs }
            )
        })
        .collect();
    Ok((lir, uninstantiated))
}

/// Build/run/test/replay execute concrete instances only. Unresolved generic
/// enum payload layouts are erased in a separate validation core first, so an
/// invalid template cannot disappear merely because it was not instantiated.
fn erase_checked_for_execution(
    a: &pipeline::Analyzed,
) -> Result<(LirProgram, EraseReport), Diagnostic> {
    // A bundle that carried the LIR payload already holds the executable program;
    // re-deriving it from source is what this form exists to avoid.
    if let Some(program) = &a.artifact {
        return Ok((program.clone(), EraseReport::default()));
    }
    let (core, enum_layout_validation) = a.execution_cores();
    let (_, report) = erase_program(
        &enum_layout_validation,
        &erase_options_for_core(a, &enum_layout_validation),
    );
    if let Some(error) = report.layout_errors.first() {
        return Err(erasure_layout_error(error));
    }
    erase_checked_with_core(a, &core)
}

fn value_text(v: &lattice_vm::value::Value) -> String {
    use lattice_vm::value::Value;
    match v {
        Value::Unit => "()".into(),
        Value::Int(i) => i.to_string(),
        Value::Bool(b) => b.to_string(),
        Value::Float(b) => format!("{}", f64::from_bits(*b)),
        Value::Ptr(p) => format!("@{p}"),
        Value::Slice { ptr, len, text } => {
            format!("[{}@{}:{}]", len, ptr, if *text { "text" } else { "bytes" })
        }
        Value::Agg(items) => {
            let inner = items.iter().map(value_text).collect::<Vec<_>>().join(", ");
            format!("({inner})")
        }
        Value::Str(s) => format!("\"{s}\""),
        Value::Bytes(bytes) => format!("b{:?}", bytes),
        Value::Sym(s) => format!(":{s}"),
        Value::Poison => "poison".into(),
    }
}

/// The failure shape used by `test --json` (§15.2). Keep the span identical
/// to `check --json`, but do not add unrelated diagnostic fields to this
/// smaller suite-result schema.
fn test_failure_json(d: &Diagnostic, path: &str, src: &str) -> Json {
    let (line, col) = lattice_tool::json::line_col(src, d.span.start);
    let (end_line, end_col) = lattice_tool::json::line_col(src, d.span.end);
    json_object(vec![
        ("code", Json::Str(d.code.code().to_string())),
        (
            "span",
            json_object(vec![
                ("file", Json::Str(path.to_string())),
                ("line", Json::Int(line as i64)),
                ("col", Json::Int(col as i64)),
                ("end_line", Json::Int(end_line as i64)),
                ("end_col", Json::Int(end_col as i64)),
            ]),
        ),
        ("message", Json::Str(d.message.clone())),
    ])
}

/// The §15.2 suite object. `backend` says which executors produced the verdicts —
/// a machine consumer must not have to infer that from the absence of a divergence.
fn test_suite_json(
    suite: &str,
    backend: &str,
    passed: usize,
    failed: usize,
    failures: Vec<Json>,
) -> Json {
    json_object(vec![
        ("suite", Json::Str(suite.to_string())),
        ("backend", Json::Str(backend.to_string())),
        ("passed", Json::Int(passed as i64)),
        ("failed", Json::Int(failed as i64)),
        ("failures", json_array(failures)),
    ])
}

fn cmd_test(args: &Args) -> Result<i32, CliError> {
    let suite = args.value("suite").unwrap_or("all");
    let suite_index = suite_selection(args.value("suite"))?;
    if args.positional.is_empty() {
        // `--backend` chooses the executors for *one program's* tests. The acceptance
        // suites already run their own binaries, so accepting the flag here would be a
        // silent no-op — and a flag a command does not read is a usage error.
        if args.value("backend").is_some() {
            return Err(usage_error(
                "`--backend` needs a source file: it chooses the executors for that program's `#[test]` functions",
            ));
        }
        let numbers = match suite_index {
            Some(number) => vec![number],
            None => (1..=33).collect(),
        };
        return cmd_test_acceptance(suite, &numbers, args.flag("json"));
    }
    cmd_test_source(args, suite, suite_index)
}

fn cmd_test_acceptance(suite: &str, numbers: &[usize], json: bool) -> Result<i32, CliError> {
    let results = acceptance::run(numbers).map_err(|error| usage_error(&error))?;
    let passed = results.iter().filter(|result| result.passed).count();
    let failed = results.len() - passed;
    let mut failures = Vec::new();
    for result in &results {
        if result.passed {
            if !json {
                println!("ok      suite {:02}  {}", result.number, result.area);
            }
            continue;
        }
        let message = format!(
            "semantic suite {} ({}) failed\n{}",
            result.number, result.area, result.output
        );
        let diagnostic = Diagnostic::new(ErrorCode::Type, lattice_ast::Span::dummy(), message)
            .with_subcode("SUITE_FAILED");
        failures.push(test_failure_json(&diagnostic, "acceptance", ""));
        if !json {
            println!("FAILED  suite {:02}  {}", result.number, result.area);
            eprint!("{}", result.output);
        }
    }
    if json {
        println!(
            "{}",
            test_suite_json(suite, "acceptance", passed, failed, failures).compact()
        );
    } else if numbers.len() == 33 {
        println!("\n{passed}/33 semantic suites passed, {failed} failed");
    } else {
        println!("\n{passed} passed, {failed} failed (suite {suite})");
    }
    Ok(if failed == 0 { OK } else { REJECTED })
}

/// Which executors a `lat test` source run uses.
///
/// `All` is the default: the project has three ways to answer the same question —
/// the interpreter, the interpreter with machine code on, and the native backend —
/// and a test nobody compared is a test that was not verified (docs/design/DIRECTION.md
/// §3.1, D-70). Leaving one of the three out has to be an explicit request.
///
/// The single-executor modes are not a weakening of that rule: `vm` is the
/// oracle (machine code explicitly off, so it cannot compare against itself),
/// `jit` asks for the second executor alone, `native` for the real machine.
/// `both` is kept because it is what older scripts pass, and it means what it
/// says: the interpreter against the native backend.
#[derive(Clone, Copy, PartialEq, Eq)]
enum TestBackend {
    Vm,
    Jit,
    Native,
    Both,
    All,
}

impl TestBackend {
    fn parse(value: Option<&str>) -> Result<TestBackend, CliError> {
        match value {
            None | Some("all") => Ok(TestBackend::All),
            Some("vm") => Ok(TestBackend::Vm),
            Some("jit") => Ok(TestBackend::Jit),
            Some("native") => Ok(TestBackend::Native),
            Some("both") => Ok(TestBackend::Both),
            Some(other) => Err(usage_error(&format!(
                "`--backend {other}`: expected `vm`, `jit`, `native`, `both` or `all`"
            ))),
        }
    }

    fn runs_vm(self) -> bool {
        matches!(self, TestBackend::Vm | TestBackend::Both | TestBackend::All)
    }

    fn runs_jit(self) -> bool {
        matches!(self, TestBackend::Jit | TestBackend::All)
    }

    fn runs_native(self) -> bool {
        matches!(
            self,
            TestBackend::Native | TestBackend::Both | TestBackend::All
        )
    }

    fn label(self) -> &'static str {
        match self {
            TestBackend::Vm => "vm",
            TestBackend::Jit => "jit",
            TestBackend::Native => "native",
            TestBackend::Both => "both",
            TestBackend::All => "all",
        }
    }
}

/// What the VM said about one test, in the shape the report needs.
#[derive(Clone)]
enum VmAnswer {
    /// Passed, with the phrase that describes what the test returned.
    Pass(String),
    /// Ran to a non-`true` answer, same phrase convention.
    Fail(String),
    /// The VM refused to run it at all (a trap); the diagnostic is its own.
    Rejected(Diagnostic),
}

/// One test's outcome, ready to be reported.
enum Verdict {
    Pass {
        note: String,
    },
    Fail {
        diagnostic: Diagnostic,
        line: String,
    },
}

fn vm_phrase(answer: &VmAnswer) -> String {
    match answer {
        VmAnswer::Pass(phrase) | VmAnswer::Fail(phrase) => phrase.clone(),
        VmAnswer::Rejected(d) => format!("trap {} {}", d.code.code(), d.message),
    }
}

fn test_result_diagnostic(name: &str) -> Diagnostic {
    Diagnostic::new(
        ErrorCode::Type,
        lattice_ast::Span::dummy(),
        format!("test `{name}` returned a non-`true` value"),
    )
    .with_subcode("TEST_RESULT")
}

/// Run one `#[test]` body in a machine that is already configured, and say what
/// it answered. Used for both VM modes: the answer of a test is the same
/// question in the interpreter and under machine code, and only the executor
/// differs.
fn run_test_in(machine: &mut lattice_vm::machine::Machine<'_>, name: &str) -> VmAnswer {
    match machine.run(name, Vec::new()) {
        Ok(outcome) => match outcome.rets.first() {
            None | Some(lattice_vm::value::Value::Unit) => VmAnswer::Pass("unit".to_string()),
            Some(lattice_vm::value::Value::Bool(true)) => VmAnswer::Pass("bool true".to_string()),
            Some(lattice_vm::value::Value::Bool(false)) => VmAnswer::Fail("bool false".to_string()),
            Some(other) => VmAnswer::Fail(format!("{other:?}")),
        },
        Err(d) => VmAnswer::Rejected(d),
    }
}

/// Machine code alone. The note carries what the second executor actually did:
/// `jit, 60000 steps` when regions were compiled, `jit, no machine code` when
/// every region of the test was refused — the verdict is the same, the evidence
/// is not, and the report says which one it was.
fn jit_verdict(name: &str, jit: &Option<VmAnswer>, steps: u64) -> Verdict {
    let covered = if steps == 0 {
        "no machine code".to_string()
    } else {
        format!("{steps} steps")
    };
    match jit {
        Some(VmAnswer::Pass(_)) => Verdict::Pass {
            note: format!(" (jit, {covered})"),
        },
        Some(VmAnswer::Fail(_)) => Verdict::Fail {
            diagnostic: test_result_diagnostic(name),
            line: format!("FAILED  {name} (jit returned a non-`true` value)"),
        },
        Some(VmAnswer::Rejected(d)) => Verdict::Fail {
            diagnostic: d.clone(),
            line: format!("FAILED  {name} (jit: {} {})", d.code.code(), d.message),
        },
        None => Verdict::Fail {
            diagnostic: test_result_diagnostic(name),
            line: format!("FAILED  {name} (machine code was not asked to run this test)"),
        },
    }
}

/// One executor's answer, normalized so that three of them can be compared
/// pairwise: did it pass, what did it print, and — when it rejected — which
/// diagnostic. The diagnostic is compared by code, subcode and message because a
/// trap is an answer too (`docs/perf/JIT.md` §7): an overflow that machine code wraps
/// and the interpreter traps is a divergence, not a difference of reporting.
struct Observed {
    executor: &'static str,
    passed: bool,
    printed: (Vec<u8>, Vec<u8>),
    diagnostic: Option<String>,
}

fn observed_vm(
    vm: &Option<VmAnswer>,
    printed: &(Vec<u8>, Vec<u8>),
    executor: &'static str,
) -> Option<Observed> {
    let answer = vm.as_ref()?;
    Some(Observed {
        executor,
        passed: matches!(answer, VmAnswer::Pass(_)),
        printed: printed.clone(),
        diagnostic: match answer {
            VmAnswer::Rejected(d) => Some(format!("{} {}", d.code.code(), d.message)),
            _ => None,
        },
    })
}

fn observed_native(native: &Option<NativeRun>) -> Option<Observed> {
    match native {
        Some(NativeRun::Observed {
            passed,
            stdout,
            stderr,
            ..
        }) => Some(Observed {
            executor: "native",
            passed: *passed,
            printed: (stdout.clone(), stderr.clone()),
            diagnostic: None,
        }),
        _ => None,
    }
}

/// The first difference between two executors, in the words that name it.
fn first_difference(a: &Observed, b: &Observed) -> Option<String> {
    if a.passed != b.passed {
        let shape = |o: &Observed| match (&o.diagnostic, o.passed) {
            (Some(d), _) => format!("rejected ({d})"),
            (None, true) => "passed".to_string(),
            (None, false) => "did not pass".to_string(),
        };
        return Some(format!(
            "{} {}, {} {}",
            a.executor,
            shape(a),
            b.executor,
            shape(b)
        ));
    }
    if let (Some(da), Some(db)) = (&a.diagnostic, &b.diagnostic) {
        if da != db {
            return Some(format!(
                "{} rejected ({da}), {} rejected ({db})",
                a.executor, b.executor
            ));
        }
    }
    if a.printed.0 != b.printed.0 {
        return Some(format!(
            "{} printed {}, {} printed {}",
            a.executor,
            printed(&a.printed.0),
            b.executor,
            printed(&b.printed.0)
        ));
    }
    if a.printed.1 != b.printed.1 {
        return Some(format!(
            "{} wrote {} to stderr, {} wrote {}",
            a.executor,
            printed(&a.printed.1),
            b.executor,
            printed(&b.printed.1)
        ));
    }
    None
}

/// All three executors: the interpreter, machine code, and the native backend.
///
/// Every pair that actually ran has to agree; the note names who ran and how much
/// of the test the second executor executed. A missing native backend is a
/// comparison that did not happen (the note says so), not a failed test — the
/// same rule `both` follows (D-70).
fn all_verdict(
    name: &str,
    vm: &Option<VmAnswer>,
    vm_printed: &(Vec<u8>, Vec<u8>),
    jit: &Option<VmAnswer>,
    jit_printed: &(Vec<u8>, Vec<u8>),
    jit_steps: u64,
    native: &Option<NativeRun>,
) -> Verdict {
    let mut ran: Vec<Observed> = Vec::new();
    if let Some(o) = observed_vm(vm, vm_printed, "vm") {
        ran.push(o);
    }
    if let Some(o) = observed_vm(jit, jit_printed, "jit") {
        ran.push(o);
    }
    if let Some(o) = observed_native(native) {
        ran.push(o);
    }
    for i in 0..ran.len() {
        for j in (i + 1)..ran.len() {
            if let Some(detail) = first_difference(&ran[i], &ran[j]) {
                return Verdict::Fail {
                    diagnostic: Diagnostic::new(
                        ErrorCode::Backend,
                        lattice_ast::Span::dummy(),
                        format!("test `{name}` diverges: {detail}"),
                    )
                    .with_subcode("DIVERGENCE"),
                    line: format!("DIVERGED {name} ({detail})"),
                };
            }
        }
    }
    if ran.is_empty() {
        return Verdict::Fail {
            diagnostic: test_result_diagnostic(name),
            line: format!("FAILED  {name} (no executor was asked to run this test)"),
        };
    }
    if !ran[0].passed {
        return match ran[0].diagnostic.clone() {
            Some(d) => Verdict::Fail {
                diagnostic: Diagnostic::new(
                    ErrorCode::Backend,
                    lattice_ast::Span::dummy(),
                    format!("test `{name}`: {d}"),
                )
                .with_subcode("TEST_RESULT"),
                line: format!("FAILED  {name} ({d})"),
            },
            None => Verdict::Fail {
                diagnostic: test_result_diagnostic(name),
                line: format!("FAILED  {name} (returned a non-`true` value)"),
            },
        };
    }
    let who: Vec<&str> = ran.iter().map(|o| o.executor).collect();
    let coverage = if jit.is_some() {
        if jit_steps == 0 {
            "jit: no machine code".to_string()
        } else {
            format!("jit: {jit_steps} steps")
        }
    } else {
        "jit: not asked".to_string()
    };
    Verdict::Pass {
        note: format!(" ({}, {coverage})", who.join("+")),
    }
}

/// The VM alone: the classic fast path.
fn vm_verdict(name: &str, vm: &Option<VmAnswer>) -> Verdict {
    match vm {
        Some(VmAnswer::Pass(_)) => Verdict::Pass {
            note: " (vm)".to_string(),
        },
        Some(VmAnswer::Fail(_)) => Verdict::Fail {
            diagnostic: test_result_diagnostic(name),
            line: format!("FAILED  {name} (returned a non-`true` value)"),
        },
        Some(VmAnswer::Rejected(d)) => Verdict::Fail {
            diagnostic: d.clone(),
            line: format!("FAILED  {name} ({} {})", d.code.code(), d.message),
        },
        // Unreachable: the caller only asks the VM when the backend includes it.
        None => Verdict::Fail {
            diagnostic: test_result_diagnostic(name),
            line: format!("FAILED  {name} (the VM was not asked to run this test)"),
        },
    }
}

/// Native alone: here a test that cannot be built or linked was **not verified**,
/// so it fails with the reason instead of falling back to another executor.
fn native_verdict(name: &str, native: &Option<NativeRun>) -> Verdict {
    match native {
        Some(NativeRun::Observed {
            passed: true,
            detail,
            ..
        }) => Verdict::Pass {
            note: format!(" (native, {detail})"),
        },
        Some(NativeRun::Observed {
            passed: false,
            detail,
            ..
        }) => Verdict::Fail {
            diagnostic: Diagnostic::new(
                ErrorCode::Type,
                lattice_ast::Span::dummy(),
                format!("test `{name}` did not pass natively ({detail})"),
            )
            .with_subcode("TEST_RESULT"),
            line: format!("FAILED  {name} (did not pass natively: {detail})"),
        },
        Some(NativeRun::Unavailable(reason)) => Verdict::Fail {
            diagnostic: Diagnostic::new(
                ErrorCode::Backend,
                lattice_ast::Span::dummy(),
                format!("test `{name}` cannot be run natively: {reason}"),
            )
            .with_subcode("NATIVE"),
            line: format!("FAILED  {name} (cannot run natively: {reason})"),
        },
        None => Verdict::Fail {
            diagnostic: Diagnostic::new(
                ErrorCode::Backend,
                lattice_ast::Span::dummy(),
                format!("test `{name}` was not run natively"),
            )
            .with_subcode("NATIVE"),
            line: format!("FAILED  {name} (native execution is not available)"),
        },
    }
}

/// How a run's printed bytes read in a diagnostic: quoted, escaped, bounded.
fn printed(bytes: &[u8]) -> String {
    let text = String::from_utf8_lossy(bytes);
    let mut escaped = String::new();
    for ch in text.chars().take(120) {
        match ch {
            '\n' => escaped.push_str("\\n"),
            '\t' => escaped.push_str("\\t"),
            '\r' => escaped.push_str("\\r"),
            ch => escaped.push(ch),
        }
    }
    if text.chars().count() > 120 {
        escaped.push('…');
    }
    format!("\"{escaped}\"")
}

/// Both executors: agreement is the verdict, disagreement is the diagnostic.
///
/// Agreement covers the printed bytes, not only the returned value. The
/// `print!` family is an assembly followed by one write (§12.2), so a runtime
/// that rendered a number, a quote or an escape differently would otherwise be
/// invisible: every test would pass in both executors while producing different
/// output.
fn both_verdict(
    name: &str,
    vm: &Option<VmAnswer>,
    native: &Option<NativeRun>,
    vm_printed: &(Vec<u8>, Vec<u8>),
) -> Verdict {
    let vm_passed = match vm {
        Some(VmAnswer::Pass(_)) => Some(true),
        Some(_) => Some(false),
        None => None,
    };
    match native {
        Some(NativeRun::Observed {
            passed,
            detail,
            stdout,
            stderr,
        }) => {
            if vm.is_some() && (*stdout != vm_printed.0 || *stderr != vm_printed.1) {
                let (vm_out, vm_err) = vm_printed;
                let detail = if vm_out != stdout {
                    format!(
                        "VM printed {}, native printed {}",
                        printed(vm_out),
                        printed(stdout)
                    )
                } else {
                    format!(
                        "VM wrote {} to stderr, native wrote {}",
                        printed(vm_err),
                        printed(stderr)
                    )
                };
                return Verdict::Fail {
                    diagnostic: Diagnostic::new(
                        ErrorCode::Backend,
                        lattice_ast::Span::dummy(),
                        format!("test `{name}` diverges: {detail}"),
                    )
                    .with_subcode("DIVERGENCE"),
                    line: format!("DIVERGED {name} ({detail})"),
                };
            }
            if vm_passed == Some(*passed) {
                if *passed {
                    Verdict::Pass {
                        note: " (vm == native)".to_string(),
                    }
                } else {
                    // Both said no: that is an ordinary failing test, reported with
                    // the VM's own reason.
                    vm_verdict(name, vm)
                }
            } else {
                let vm_text = vm.as_ref().map(vm_phrase).unwrap_or_default();
                Verdict::Fail {
                    diagnostic: Diagnostic::new(
                        ErrorCode::Backend,
                        lattice_ast::Span::dummy(),
                        format!("test `{name}` diverges: VM saw {vm_text}, native saw {detail}"),
                    )
                    .with_subcode("DIVERGENCE"),
                    line: format!("DIVERGED {name} (VM saw {vm_text}, native saw {detail})"),
                }
            }
        }
        // No native observation: the VM verdict stands, and the missing comparison is
        // named rather than hidden.
        Some(NativeRun::Unavailable(reason)) => {
            if vm_passed == Some(true) {
                Verdict::Pass {
                    note: format!(" (not cross-checked: {reason})"),
                }
            } else {
                vm_verdict(name, vm)
            }
        }
        None => vm_verdict(name, vm),
    }
}

/// Native side of `lat test --backend native|both` (D-70).
///
/// The program is built **once** as a static archive, and each test gets a C driver
/// that calls its exported symbol. What is compared is the executor's own verdict —
/// "the driver exited 0" against "the VM said the test passed" — so a trap in either
/// executor is an observation, not a crash to interpret. A test whose symbol cannot
/// be reached natively is reported as *not cross-checked*: silence about it would
/// mean claiming a comparison that never happened.
struct NativeSide {
    dir: PathBuf,
    clang: PathBuf,
    archive: PathBuf,
    /// The archive's cache key: a digest of the emitted IR and the compiler, so
    /// everything derived from the archive (the batch driver) can be cached under
    /// it too.
    key: String,
    /// Held for as long as the driver may need it: the source deletes itself when
    /// dropped, and a static archive never carries the runtime.
    runtime: Option<lattice_llvm::HostedRuntime>,
}

/// What the second executor saw for one test.
enum NativeRun {
    /// No native observation: the reason is shown instead of a verdict, and the VM
    /// verdict stands alone.
    Unavailable(String),
    Observed {
        passed: bool,
        /// What the process returned — `exit 0`, `exit 1`, or that a signal ended it.
        detail: String,
        /// Bytes the test wrote to its streams. The `print!` family is an
        /// assembly plus one write (§12.2), so *what was printed* is part of what
        /// the two executors have to agree on, not an invisible side channel.
        stdout: Vec<u8>,
        stderr: Vec<u8>,
    },
}

/// `needle` at or after `from`.
fn batch_find(hay: &[u8], needle: &[u8], from: usize) -> Option<usize> {
    if needle.is_empty() {
        return None;
    }
    hay.get(from..)?
        .windows(needle.len())
        .position(|w| w == needle)
        .map(|at| at + from)
}

/// One stream of a batch run, split by the driver's markers: the bytes each test
/// wrote, and the verdict it announced (`None` — the batch never reached it).
fn batch_stream(
    stream: &[u8],
    tests: &[(String, bool)],
) -> std::collections::BTreeMap<String, (Vec<u8>, Option<bool>)> {
    let mut out = std::collections::BTreeMap::new();
    let mut at = 0usize;
    while let Some(open) = batch_find(stream, b"<<<T:", at) {
        let head = open + 5;
        let Some(end) = batch_find(stream, b">>>\n", head) else {
            break;
        };
        let name = String::from_utf8_lossy(&stream[head..end]).to_string();
        let body = end + 4;
        let Some(verdict) = batch_find(stream, b"<<<V:", body) else {
            break;
        };
        // `<<<V:` is five bytes, so the digit is the one after it.
        let said = stream.get(verdict + 5) == Some(&b'1');
        out.insert(name, (stream[body..verdict].to_vec(), Some(said)));
        match batch_find(stream, b">>>\n", verdict) {
            Some(next) => at = next + 4,
            None => break,
        }
    }
    for (name, _) in tests {
        out.entry(name.clone())
            .or_insert_with(|| (Vec::new(), None));
    }
    out
}

impl NativeSide {
    /// Build the archive. `None` means "there is no second executor", and the note
    /// says why — a machine without a C compiler is not a failing test, it is a
    /// comparison that did not happen.
    ///
    /// The archive is cached by the emitted IR, because that text is a pure
    /// function of the program, the triple and the FP contract: the third executor
    /// is the expensive one (≈285 ms of a 305 ms `lat test`, all of it clang), and
    /// paying it once per distinct program instead of once per run is a cost fix,
    /// not a weaker comparison (`docs/perf/JIT.md` §7.2).
    fn prepare(
        a: &pipeline::Analyzed,
        lir: &LirProgram,
        fp: FpContract,
    ) -> (Option<Self>, Option<String>) {
        // §11.3: VM ≡ LLVM is a claim about `strict`. Under `fast` the two
        // executors may differ inside the declared tolerance, so a bit-exact
        // comparison would report a verdict the spec does not make — say the
        // comparison did not happen instead (D-84).
        if fp == FpContract::Fast {
            return (
                None,
                Some(
                    "skipped: package declares `[quality] fp = \"fast\"`".to_string()
                        + "; §11.3 claims VM ≡ LLVM under `strict`",
                ),
            );
        }
        let toolchain = Toolchain::detect();
        let Some(clang) = toolchain.clang.clone() else {
            return (None, Some("skipped: no C compiler on PATH".to_string()));
        };
        let dir = std::env::temp_dir().join(format!("lat-cross-{}", std::process::id()));
        if let Err(e) = std::fs::create_dir_all(&dir) {
            return (
                None,
                Some(format!("skipped: cannot create `{}`: {e}", dir.display())),
            );
        }
        let archive = dir.join("libcross.a");
        let emit = EmitOptions {
            triple: toolchain.host_triple(),
            strict_fp: true,
            emit_main: false,
            native_results: native_result_metadata(a),
        };
        let ir = match lattice_llvm::emit_module(lir, &emit) {
            Ok(ir) => ir,
            Err(d) => {
                return (
                    None,
                    Some(format!("skipped: {} {}", d.code.code(), d.message)),
                )
            }
        };
        let runtime = match lattice_llvm::hosted_runtime_for(&ir) {
            Ok(runtime) => runtime,
            Err(d) => {
                return (
                    None,
                    Some(format!("skipped: {} {}", d.code.code(), d.message)),
                )
            }
        };
        let key =
            lattice_ast::hash::hash_bytes(format!("{}\0{}", clang.display(), ir).as_bytes()).hex;
        let cached = std::env::temp_dir().join("lat-cross-cache").join(&key);
        let hit = cached.join("libcross.a");
        if hit.is_file() && std::fs::copy(&hit, &archive).is_ok() {
            return (
                Some(NativeSide {
                    dir,
                    clang,
                    archive,
                    key,
                    runtime,
                }),
                None,
            );
        }
        let staged = dir.join("stage").join("libcross.a");
        if std::fs::create_dir_all(dir.join("stage")).is_err() {
            return (None, Some("skipped: cannot stage the archive".to_string()));
        }
        match build(
            lir,
            &emit,
            BuildTarget::StaticLib,
            &toolchain,
            &staged.to_string_lossy(),
        ) {
            Ok(_) => {
                // The cache is shared between processes: publish a copy, and a
                // loser of the race keeps its own — the bytes are the same.
                let _ = std::fs::create_dir_all(&cached);
                let _ = std::fs::copy(&staged, &hit);
                if std::fs::copy(&staged, &archive).is_err() {
                    return (
                        None,
                        Some(format!("skipped: cannot stage `{}`", archive.display())),
                    );
                }
                (
                    Some(NativeSide {
                        dir,
                        clang,
                        archive,
                        key,
                        runtime,
                    }),
                    None,
                )
            }
            Err(d) => (
                None,
                Some(format!("skipped: {} {}", d.code.code(), d.message)),
            ),
        }
    }

    fn run(&self, name: &str, returns_bool: bool) -> NativeRun {
        let symbol = format!("lat_{name}");
        let driver = self.dir.join(format!("drive_{name}.c"));
        let exe = self.dir.join(format!("drive_{name}"));
        let body = if returns_bool {
            format!("extern unsigned char {symbol}(void);\nint main(void) {{ return {symbol}() ? 0 : 1; }}\n")
        } else {
            format!("extern void {symbol}(void);\nint main(void) {{ {symbol}(); return 0; }}\n")
        };
        if let Err(e) = std::fs::write(&driver, body) {
            return NativeRun::Unavailable(format!("cannot write a driver: {e}"));
        }
        let mut link = Command::new(&self.clang);
        link.arg("-O1").arg(&driver).arg(&self.archive);
        if let Some(runtime) = &self.runtime {
            link.arg(runtime.path());
        }
        let link = link.arg("-o").arg(&exe).output();
        match link {
            Ok(out) if out.status.success() => {}
            Ok(out) => {
                let detail = String::from_utf8_lossy(&out.stderr);
                let first = detail.lines().next().unwrap_or("").to_string();
                return NativeRun::Unavailable(format!("no native entry `{symbol}`: {first}"));
            }
            Err(e) => return NativeRun::Unavailable(format!("clang failed: {e}")),
        }

        match Command::new(&exe).output() {
            Ok(out) => NativeRun::Observed {
                passed: out.status.code() == Some(0),
                detail: match out.status.code() {
                    Some(code) => format!("exit {code}"),
                    None => "terminated by a signal".to_string(),
                },
                stdout: out.stdout,
                stderr: out.stderr,
            },
            Err(e) => NativeRun::Unavailable(format!("cannot start `{}`: {e}", exe.display())),
        }
    }

    /// Run every selected test of one file in **one** process.
    ///
    /// `run` links a driver per test, so a file with ten `#[test]` functions paid
    /// ten clang invocations. The tests are ordinary `extern "C"` symbols in the
    /// archive, so one driver can call all of them and mark the boundaries — the
    /// same shape `lat conformance` uses to compare 14 161 cases natively in 0.3 s
    /// (`crates/lattice-vm/src/conformance.rs`).
    ///
    /// The markers are written with `write(2)` on both streams — the same
    /// unbuffered call the §12.2 print path uses, so the interleaving is exact —
    /// and nothing is injected *into* a test's own bytes: what a test printed is
    /// the slice between the end of its opening marker and the start of its
    /// verdict marker, byte for byte. A test that dies takes the rest of the batch
    /// with it: those names come back `Unavailable`, and the caller falls back to
    /// `run` for them, so a signal costs one extra link and never a wrong verdict.
    ///
    /// The markers are not escaped, so a test that prints `<<<V:1>>>` itself could
    /// confuse the parser — the corpus is ours, and the single-test `run` remains
    /// the fallback that says a comparison did not happen rather than guessing.
    fn run_batch(&self, tests: &[(String, bool)]) -> std::collections::BTreeMap<String, NativeRun> {
        use std::collections::BTreeMap;
        let mut out = BTreeMap::new();
        if tests.is_empty() {
            return out;
        }
        let mut src = String::from(
            "#include <unistd.h>\n\nstatic void w(int fd, const char *s, unsigned long n) {\n    while (n > 0) {\n        long k = write(fd, s, n);\n        if (k <= 0) return;\n        s += k;\n        n -= (unsigned long)k;\n    }\n}\n\n",
        );
        for (name, returns_bool) in tests {
            if *returns_bool {
                src.push_str(&format!("extern unsigned char lat_{name}(void);\n"));
            } else {
                src.push_str(&format!("extern void lat_{name}(void);\n"));
            }
        }
        src.push_str("\nint main(void) {\n");
        for (name, returns_bool) in tests {
            // The marker's real bytes (a C string literal needs the newline
            // escaped, the length is of the real thing).
            let open = format!("<<<T:{name}>>>\n");
            let literal = open.replace('\n', "\\n");
            src.push_str(&format!(
                "    w(1, \"{literal}\", {});\n    w(2, \"{literal}\", {});\n",
                open.len(),
                open.len()
            ));
            if *returns_bool {
                src.push_str(&format!("    {{ int v = lat_{name}() ? 1 : 0;\n"));
            } else {
                src.push_str(&format!("    {{ int v = 1; lat_{name}();\n"));
            }
            src.push_str("    w(1, v ? \"<<<V:1>>>\\n\" : \"<<<V:0>>>\\n\", 10);\n");
            src.push_str("    w(2, v ? \"<<<V:1>>>\\n\" : \"<<<V:0>>>\\n\", 10); }\n");
        }
        src.push_str("    return 0;\n}\n");
        let driver = self.dir.join("drive_batch.c");
        let exe = self.dir.join("drive_batch");
        // The driver is a pure function of the archive and of the tests' names and
        // signatures, so the *linked executable* is cacheable too. That is what
        // makes the third executor free on a re-run: a gate that runs the same
        // program twice pays clang once, and an unchanged test file pays it never
        // (`docs/perf/JIT.md` §7.2).
        let key = lattice_ast::hash::hash_bytes(
            format!("{}\0{}\0{}", self.clang.display(), self.key, src).as_bytes(),
        )
        .hex;
        let cached = std::env::temp_dir()
            .join("lat-cross-cache")
            .join(&key)
            .join("drive_batch");
        if cached.is_file() && std::fs::copy(&cached, &exe).is_ok() {
            // Nothing to compile.
        } else {
            if std::fs::write(&driver, &src).is_err() {
                return out;
            }
            let mut link = Command::new(&self.clang);
            link.arg("-O1").arg(&driver).arg(&self.archive);
            if let Some(runtime) = &self.runtime {
                link.arg(runtime.path());
            }
            match link.arg("-o").arg(&exe).output() {
                Ok(o) if o.status.success() => {
                    let _ = std::fs::create_dir_all(cached.parent().unwrap_or(&self.dir));
                    let _ = std::fs::copy(&exe, &cached);
                }
                _ => return out,
            }
        }
        let Ok(run) = Command::new(&exe).output() else {
            return out;
        };
        let mut stdout = batch_stream(&run.stdout, tests);
        let mut stderr = batch_stream(&run.stderr, tests);
        for (name, _) in tests {
            let (out_bytes, said_ok) = stdout.remove(name).unwrap_or_default();
            let (err_bytes, said_ok_err) = stderr.remove(name).unwrap_or_default();
            let observed = match (said_ok, said_ok_err) {
                (Some(true), Some(true)) => NativeRun::Observed {
                    passed: true,
                    detail: "exit 0".to_string(),
                    stdout: out_bytes,
                    stderr: err_bytes,
                },
                (Some(false), Some(false)) => NativeRun::Observed {
                    passed: false,
                    detail: "exit 1".to_string(),
                    stdout: out_bytes,
                    stderr: err_bytes,
                },
                _ => NativeRun::Unavailable(
                    "the batch process did not return from this test".to_string(),
                ),
            };
            out.insert(name.clone(), observed);
        }
        out
    }
}

fn cmd_test_source(args: &Args, suite: &str, suite_index: Option<usize>) -> Result<i32, CliError> {
    let json = args.flag("json");
    // Parsed before anything runs: a misspelled executor list is a usage error, not a
    // run that quietly used the default.
    let backend = TestBackend::parse(args.value("backend"))?;
    let a = load(args)?;
    if a.failed() {
        if json {
            let failures = a
                .diagnostics
                .iter()
                .map(|d| test_failure_json(d, &a.path, &a.src))
                .collect();
            println!(
                "{}",
                test_suite_json(suite, backend.label(), 0, a.diagnostics.len(), failures).compact()
            );
            return Ok(REJECTED);
        }
        return Ok(report(&a, false, args.flag("first")));
    }
    // §7.2: a bind block is only executable once its header was read (D-08).
    if let Some(code) = refuse_unverified_ffi(&a, "test") {
        return Ok(code);
    }
    let st = match settings_for(args) {
        Ok(st) => st,
        Err(d) => {
            if json {
                println!(
                    "{}",
                    test_suite_json(
                        suite,
                        backend.label(),
                        0,
                        1,
                        vec![test_failure_json(&d, "", "")],
                    )
                    .compact()
                );
                return Ok(REJECTED);
            }
            return Ok(report_diagnostic(&d, false));
        }
    };
    let rs = match settings::resolve_run(&st, args.value("caps"), false) {
        Ok(rs) => rs,
        Err(d) => {
            if json {
                println!(
                    "{}",
                    test_suite_json(
                        suite,
                        backend.label(),
                        0,
                        1,
                        vec![test_failure_json(&d, "", "")],
                    )
                    .compact()
                );
                return Ok(REJECTED);
            }
            return Ok(report_diagnostic(&d, false));
        }
    };
    let cases = pipeline::test_cases(&a);
    if cases.is_empty() {
        // A green test run that ran nothing is the worst kind of green: CI sees
        // exit 0 and believes the suite passed. "There is nothing to run" is
        // not "the program is correct", so this is exit 3 (§15.2: this build
        // cannot answer the question that was asked) — DIRECTION §10.3, where
        // `нет` must differ from `не знаю`.
        let why = format!(
            "no #[test] functions in {}: nothing ran, so nothing is verified",
            a.path
        );
        if json {
            println!(
                "{}",
                test_suite_json(
                    suite,
                    backend.label(),
                    0,
                    0,
                    vec![test_failure_json(
                        &tool_diagnostic(ErrorCode::Contract, "NO_TESTS", why.clone()),
                        "",
                        ""
                    )]
                )
                .compact()
            );
        }
        eprintln!("lat test: {why}");
        return Ok(UNAVAILABLE);
    }
    let selected: Vec<(usize, String)> = cases
        .iter()
        .enumerate()
        .filter(|(_, case)| match suite_index {
            None => true,
            Some(k) => case.suites.contains(&k),
        })
        .map(|(i, case)| (i, case.name.clone()))
        .collect();
    let (lir, _erase) = match erase_checked_for_execution(&a) {
        Ok(value) => value,
        Err(d) => {
            if json {
                println!(
                    "{}",
                    test_suite_json(
                        suite,
                        backend.label(),
                        0,
                        1,
                        vec![test_failure_json(&d, &a.path, &a.src)],
                    )
                    .compact()
                );
                return Ok(REJECTED);
            }
            return Ok(report_one(&a.path, &a.src, &d, false));
        }
    };
    // Two executors by default (§3.1, D-70): the program is built once into an
    // archive, and every selected test runs natively as well as in the VM.
    let (native_side, native_note) = if backend.runs_native() {
        NativeSide::prepare(&a, &lir, st.manifest.fp)
    } else {
        (None, None)
    };
    if let Some(note) = &native_note {
        if !json {
            println!("native: {note}");
        }
    }
    // `--backend native` asked for the native executor specifically, so its absence
    // cannot fall back to the VM: the request would be answered with something else.
    if backend == TestBackend::Native && native_side.is_none() {
        let reason = native_note.unwrap_or_else(|| "unknown reason".to_string());
        let d = Diagnostic::new(
            ErrorCode::Backend,
            lattice_ast::Span::dummy(),
            format!("native execution is not available: {reason}"),
        )
        .with_subcode("NATIVE");
        if json {
            println!(
                "{}",
                test_suite_json(
                    suite,
                    backend.label(),
                    0,
                    1,
                    vec![test_failure_json(&d, &a.path, &a.src)]
                )
                .compact()
            );
        } else {
            println!("FAILED  ({} {})", d.code.code(), d.message);
        }
        return Ok(REJECTED);
    }
    let mut passed = 0usize;
    let mut failed = 0usize;
    let mut failures = Vec::new();
    // The report says which executors *actually* produced verdicts, not which were
    // asked for: `--backend both` on a host without a C compiler verified everything
    // in the VM, and saying otherwise would be the same lie as a silent skip.
    let mut native_observed = false;
    // One process for the whole file, not one per test: the third executor is the
    // expensive one (a clang invocation per driver), and the comparison is the
    // same either way. A test the batch could not return from is linked and run on
    // its own, so a signal degrades the cost of the gate, never its meaning.
    let mut batched = match (&native_side, backend.runs_native(), selected.len()) {
        (Some(side), true, n) if n > 1 => side.run_batch(
            &selected
                .iter()
                .map(|(index, _)| (cases[*index].name.clone(), cases[*index].returns_bool))
                .collect::<Vec<_>>(),
        ),
        _ => std::collections::BTreeMap::new(),
    };
    for (index, name) in &selected {
        let returns_bool = cases[*index].returns_bool;
        let mut vm_printed: (Vec<u8>, Vec<u8>) = (Vec::new(), Vec::new());
        // The interpreter is the oracle, so its machine says so: machine code is
        // on by default and a VM that quietly ran it would be comparing the
        // second executor against itself (`docs/perf/JIT.md` §7).
        let vm = if backend.runs_vm() {
            let mut machine = lattice_vm::machine::Machine::new(&lir).with_caps(rs.caps.clone());
            machine.disable_jit();
            let answer = Some(run_test_in(&mut machine, name));
            vm_printed = (
                machine.stdout_bytes().to_vec(),
                machine.stderr_bytes().to_vec(),
            );
            answer
        } else {
            None
        };
        let mut jit_printed: (Vec<u8>, Vec<u8>) = (Vec::new(), Vec::new());
        let mut jit_steps = 0u64;
        let jit = if backend.runs_jit() {
            let mut machine = lattice_vm::machine::Machine::new(&lir).with_caps(rs.caps.clone());
            machine.enable_jit();
            let answer = Some(run_test_in(&mut machine, name));
            jit_printed = (
                machine.stdout_bytes().to_vec(),
                machine.stderr_bytes().to_vec(),
            );
            // What the second executor actually did: steps executed in machine
            // code, so "jit agreed" is never claimed about a test whose regions
            // were all refused (D-70: a comparison that did not happen is not
            // evidence).
            if let Some(stats) = machine.jit_stats() {
                jit_steps = stats.steps;
            }
            answer
        } else {
            None
        };
        let native = if backend.runs_native() {
            match batched.remove(name) {
                Some(NativeRun::Unavailable(_)) | None => native_side
                    .as_ref()
                    .map(|side| side.run(name, returns_bool)),
                Some(run) => Some(run),
            }
        } else {
            None
        };
        if matches!(native, Some(NativeRun::Observed { .. })) {
            native_observed = true;
        }
        let verdict = match backend {
            TestBackend::Vm => vm_verdict(name, &vm),
            TestBackend::Jit => jit_verdict(name, &jit, jit_steps),
            TestBackend::Native => native_verdict(name, &native),
            TestBackend::Both => both_verdict(name, &vm, &native, &vm_printed),
            TestBackend::All => all_verdict(
                name,
                &vm,
                &vm_printed,
                &jit,
                &jit_printed,
                jit_steps,
                &native,
            ),
        };
        match verdict {
            Verdict::Pass { note } => {
                passed += 1;
                if !json {
                    println!("ok      {name}{note}");
                }
            }
            Verdict::Fail { diagnostic, line } => {
                failed += 1;
                failures.push(test_failure_json(&diagnostic, &a.path, &a.src));
                if !json {
                    println!("{line}");
                }
            }
        }
    }
    let effective = match backend {
        TestBackend::Both if !native_observed => "vm",
        TestBackend::All if !native_observed => "vm+jit",
        other => other.label(),
    };
    if json {
        println!(
            "{}",
            test_suite_json(suite, effective, passed, failed, failures).compact()
        );
    } else {
        println!(
            "\n{} passed, {} failed, {} not selected (suite {suite}, backend {effective})",
            passed,
            failed,
            cases.len() - selected.len()
        );
    }
    Ok(if failed == 0 { OK } else { REJECTED })
}

// ---------------------------------------------------------------------------
// Tooling (§13)
// ---------------------------------------------------------------------------

fn cmd_view(args: &Args) -> Result<i32, CliError> {
    let a = load(args)?;
    if a.failed() {
        return Ok(report(&a, args.flag("json"), args.flag("first")));
    }
    if args.flag("core") {
        // Core is a distinct layer, not just the human signature summary. SSMF
        // rendering exposes its regions, operations and terminators while
        // keeping internal SSA ids stable and readable.
        print!("{}", ssmf_view(&a.core));
        return Ok(OK);
    }
    if args.flag("lir") {
        // The middle layer, made observable: Core → LIR is where ghost erasure
        // can drop a value the backend still needs (D-28). `format --ssmf` shows
        // Core, `build` shows LLVM; without this there was no way to see the
        // layer in between except `LAT_DUMP_ERASE` on stderr (`docs/tools/DEBUGGING.md`).
        let (lir, templates) = match erase_for_view(&a) {
            Ok(value) => value,
            Err(d) => return Ok(report_one(&a.path, &a.src, &d, args.flag("json"))),
        };
        for f in &lir.functions {
            let ps = f
                .params
                .iter()
                .map(|(n, t)| format!("%{n}: {}", lir_text(t)))
                .collect::<Vec<_>>()
                .join(", ");
            let rs = f.rets.iter().map(lir_text).collect::<Vec<_>>().join(", ");
            println!(
                "fn {}({}) -> {}  [{} regions]",
                f.name,
                ps,
                if rs.is_empty() { "()".to_string() } else { rs },
                f.regions.len()
            );
            // The bodies, which is the half of this layer that the executor
            // runs: a region's parameters, its instructions in order (each with
            // the value it defines, when it defines one) and its terminator.
            // Printing only the signatures made this switch a duplicate of the
            // human view for everything the reader actually wants to see -
            // which operand an instruction folds, and where a region hands its
            // values on.
            for region in &f.regions {
                let rp = region
                    .params
                    .iter()
                    .map(|(v, t)| format!("v{v}: {}", lir_text(t)))
                    .collect::<Vec<_>>()
                    .join(", ");
                println!("  y{}({rp}):", region.id);
                for (index, instr) in region.instrs.iter().enumerate() {
                    match region.results.get(index).copied().flatten() {
                        Some(dst) => println!("    v{dst} = {instr:?}"),
                        None => println!("    {instr:?}"),
                    }
                }
                println!("    -> {:?}", region.term);
            }
        }
        // A template that nothing reached: there is no erased body to show, so
        // its declared signature is the honest answer (D-81). A template *with*
        // instances is already visible above, one line per instance.
        for line in &templates {
            println!("{line}");
        }
        return Ok(OK);
    }
    if args.flag("skel") {
        print!("{}", ssmf_view(&a.core));
        return Ok(OK);
    }
    // The human view: one line per function with its parameter and result
    // types, which is what a reader wants before looking at SSA names.
    for f in &a.core.functions {
        let params = f
            .params
            .iter()
            .map(|p| format!("{}: {}", p.name, type_text(&p.ty)))
            .collect::<Vec<_>>()
            .join(", ");
        let rets = f.rets.iter().map(type_text).collect::<Vec<_>>().join(", ");
        // The materialised cost triple (§4.7, COST-AUTO §3): declared bounds
        // as written, derived ones as synthesised — after materialisation
        // the two are indistinguishable, which is the point.
        let cost = if f.cost.is_empty() {
            String::new()
        } else {
            format!(
                "  cost({})",
                f.cost
                    .iter()
                    .map(|(d, t)| format!("{d} <= {t}"))
                    .collect::<Vec<_>>()
                    .join(", ")
            )
        };
        println!(
            "fn {}({}) -> {}{}  [{} regions, kind {}]",
            f.name,
            params,
            if rets.is_empty() { "()".into() } else { rets },
            cost,
            f.regions.len(),
            kind_text(&f.kind)
        );
    }
    Ok(OK)
}

/// One LIR type, spelled for a reader (`view --lir`).
fn lir_text(t: &lattice_lir::lir::LirTy) -> String {
    use lattice_lir::lir::LirTy;
    match t {
        LirTy::Unit => "()".into(),
        LirTy::Bool => "bool".into(),
        LirTy::Int { bits, signed } => format!("{}{bits}", if *signed { "i" } else { "u" }),
        LirTy::Float { kind } => kind.name().to_string(),
        LirTy::Ptr { to, mutable } => {
            format!("&{}{}", if *mutable { "mut " } else { "" }, lir_text(to))
        }
        LirTy::Arr { elem, len } => format!("[{}; {len}]", lir_text(elem)),
        LirTy::Struct { name, .. } => name.clone(),
        LirTy::Fn { sig } => format!("fn#{sig}"),
        other => format!("{other:?}"),
    }
}

fn type_text(t: &lattice_ast::surface::Type) -> String {
    t.describe()
}

fn kind_text(k: &lattice_ast::core::FnKind) -> &'static str {
    use lattice_ast::core::FnKind::*;
    match k {
        Sync => "sync",
        Async => "async",
        Stream => "stream",
        Chor => "chor",
        Extern => "extern",
    }
}

fn cmd_stats(args: &Args) -> Result<i32, CliError> {
    let a = load(args)?;
    if a.failed() {
        return Ok(report(&a, args.flag("json"), args.flag("first")));
    }
    let s = match &a.expansion {
        Some(expansion) => Stats::of_analysis(&a.core, expansion),
        None => Stats::of_program(&a.core),
    };
    if args.flag("json") {
        println!("{}", s.to_json().compact());
    } else {
        print!("{}", s.report());
    }
    Ok(OK)
}

fn cmd_mask(args: &Args) -> Result<i32, CliError> {
    let source = input(args)?;
    let (m, derived_impls) = if source == "surface" {
        // The whole vocabulary: every opcode family the surface can lower to.
        let mut m = mask::OpcodeMask::default();
        for f in mask::OpcodeFamily::ALL {
            m.insert(f);
        }
        (m, BTreeMap::new())
    } else {
        let a = load(args)?;
        if a.failed() {
            return Ok(report(&a, args.flag("json"), args.flag("first")));
        }
        let derived_impls = a
            .expansion
            .as_ref()
            .map(|expansion| lattice_expand::derive::derived_impl_counts(&expansion.items))
            .unwrap_or_default();
        (mask::opcode_mask(&a.core), derived_impls)
    };
    if args.flag("stats") || args.flag("json") {
        let families = m
            .names()
            .iter()
            .map(|n| Json::Str((*n).to_string()))
            .collect::<Vec<_>>();
        let derived = derived_impls
            .iter()
            .map(|(name, count)| (name.clone(), Json::Int(*count as i64)))
            .collect::<Vec<_>>();
        let obj = json_object(vec![
            ("opcode_families", json_array(families)),
            ("mask", Json::Int(m.0 as i64)),
            (
                "derived_impls",
                Json::Obj(derived.into_iter().collect::<Vec<(String, Json)>>()),
            ),
            (
                "absent",
                json_array(
                    mask::absent(&m)
                        .iter()
                        .map(|n| Json::Str((*n).to_string()))
                        .collect::<Vec<_>>(),
                ),
            ),
        ]);
        println!("{}", obj.compact());
    } else {
        println!("{}", m.names().join(","));
    }
    Ok(OK)
}

fn cmd_doc(args: &Args) -> Result<i32, CliError> {
    let path = input(args)?.to_string();
    if std::path::Path::new(&path).is_dir() {
        return cmd_doc_dir(args, &path);
    }
    let a = load(args)?;
    if a.failed() {
        return Ok(report(&a, args.flag("json"), args.flag("first")));
    }
    let Some(ex) = &a.expansion else {
        return Ok(REJECTED);
    };
    let mut entries = doc::extract(&ex.items, &a.src);
    doc::apply_core_cost(&mut entries, &a.core.functions);
    let md = doc::to_markdown(&entries);
    match args.value("o") {
        None => print!("{md}"),
        Some(dir) => {
            std::fs::create_dir_all(dir).map_err(|e| format!("lat: cannot create `{dir}`: {e}"))?;
            let stem = std::path::Path::new(&a.path)
                .file_stem()
                .map(|s| s.to_string_lossy().to_string())
                .unwrap_or_else(|| "module".into());
            let out = std::path::Path::new(dir).join(format!("{stem}.md"));
            std::fs::write(&out, &md)
                .map_err(|e| format!("lat: cannot write {}: {e}", out.display()))?;
            println!("wrote {}", out.display());
        }
    }
    Ok(OK)
}

/// `lat doc <dir> -o <out>` (§13): render every `.lat` module under a
/// directory tree (the `std/` form) to `<out>/<relative path>.md`, mirroring
/// the tree. Files are analysed in sorted order and the first broken module
/// stops the run with its diagnostics — a partial tree is never reported as
/// success. `-o` is required here: concatenated stdout for a tree would be
/// unusable, and the §15.2 form spells `-o` as part of the command.
fn cmd_doc_dir(args: &Args, dir: &str) -> Result<i32, CliError> {
    let Some(out) = args.value("o") else {
        return Err(usage_error("`doc` on a directory needs `-o <dir>`"));
    };
    let root = std::path::Path::new(dir);
    let mut files = Vec::new();
    collect_lat_files(root, &mut files);
    files.sort();
    if files.is_empty() {
        return Err(usage_error(&format!(
            "`doc`: no `.lat` files under `{dir}`"
        )));
    }
    std::fs::create_dir_all(out).map_err(|e| format!("lat: cannot create `{out}`: {e}"))?;
    for file in &files {
        let path = file.to_string_lossy().to_string();
        let a = pipeline::analyze_file(&path, &pipeline::Options::default())
            .map_err(|e| io_error(&path, "read", &e))?;
        if a.failed() {
            return Ok(report(&a, args.flag("json"), args.flag("first")));
        }
        let Some(ex) = &a.expansion else {
            return Ok(REJECTED);
        };
        let mut entries = doc::extract(&ex.items, &a.src);
        doc::apply_core_cost(&mut entries, &a.core.functions);
        let md = doc::to_markdown(&entries);
        let rel = file.strip_prefix(root).unwrap_or(file.as_path());
        let out_path = std::path::Path::new(out).join(rel).with_extension("md");
        if let Some(parent) = out_path.parent() {
            std::fs::create_dir_all(parent)
                .map_err(|e| format!("lat: cannot create {}: {e}", parent.display()))?;
        }
        std::fs::write(&out_path, &md)
            .map_err(|e| format!("lat: cannot write {}: {e}", out_path.display()))?;
        println!("wrote {}", out_path.display());
    }
    Ok(OK)
}

fn collect_lat_files(dir: &std::path::Path, out: &mut Vec<std::path::PathBuf>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            collect_lat_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "lat") {
            out.push(path);
        }
    }
}

/// `--types --write` may not write a rewrite it cannot prove
/// (`docs/design/TYPES.md` §3 C item 2). The proof is the one the mode promises: the
/// rewritten program has the same SSMF, byte for byte, and `lat check` is still
/// clean. When either fails, the alias edits are dropped and every finding is
/// reported with the reason — a refusal, not a silent partial rewrite.
fn checked_aliases(
    path: &str,
    src: &str,
    opts: rewrite::Options,
    full: rewrite::Outcome,
    args: &Args,
) -> rewrite::Outcome {
    let base = rewrite::rewrite(
        src,
        rewrite::Options {
            types: false,
            ..opts
        },
    );
    if full.text == base.text {
        return full;
    }
    let Ok(st) = settings_for(args) else {
        // No settings, no analysis: the rewrite stays unproven and is refused.
        let mut refused = base;
        refused.types = full.types;
        for f in &mut refused.types {
            if f.blocked.is_none() {
                f.blocked =
                    Some("the manifest is not readable, so the rewrite is unproven".to_string());
            }
        }
        return refused;
    };
    let before = pipeline::analyze(path, src, &opts_for(&st));
    let after = pipeline::analyze(path, &full.text, &opts_for(&st));
    let why = if !after.diagnostics.is_empty() {
        Some(format!(
            "`lat check` rejects it: {}",
            after
                .diagnostics
                .first()
                .map(|d| d.message.clone())
                .unwrap_or_default()
        ))
    } else if ssmf_view(&before.core) != ssmf_view(&after.core) {
        Some("the SSMF of the program would change".to_string())
    } else {
        None
    };
    let Some(why) = why else {
        return full;
    };
    // The whole file is refused; then each candidate is tried alone, so a
    // finding is explained by its own name rather than by the first one that
    // broke the program.
    let opts = opts_for(&st);
    let mut refused = base;
    refused.types = full.types;
    let mut index = 0usize;
    for f in &mut refused.types {
        if f.blocked.is_some() {
            continue;
        }
        let own = rewrite::alias_only(src, index)
            .map(|t| pipeline::analyze(path, &t, &opts))
            .and_then(|a| {
                if !a.diagnostics.is_empty() {
                    Some(format!(
                        "`lat check` rejects it: {}",
                        a.diagnostics[0].message
                    ))
                } else if ssmf_view(&a.core) != ssmf_view(&before.core) {
                    Some("the SSMF of the program would change".to_string())
                } else {
                    None
                }
            });
        index += 1;
        // A name that is fine alone but not together with the others is
        // reported as such: the file is one program, not a set of findings.
        f.blocked = Some(own.unwrap_or_else(|| why.clone()));
    }
    refused
}

fn cmd_format(args: &Args) -> Result<i32, CliError> {
    let path = input(args)?.to_string();
    if args.flag("ssmf") {
        // §15.2: `--ssmf` is a `format` flag; it prints the SSMF (Core) view.
        let a = load(args)?;
        if a.failed() {
            return Ok(report(&a, args.flag("json"), args.flag("first")));
        }
        print!("{}", ssmf_view(&a.core));
        return Ok(OK);
    }
    let src = std::fs::read_to_string(&path).map_err(|e| io_error(&path, "read", &e))?;
    // `--derived` / `--contracts` are the *semantic* modes (`docs/design/TYPES.md` §3
    // D/E): they write the parts the pipeline already knows into the source. The
    // default path stays the token-stream formatter, which by construction only
    // moves whitespace. `--sizes` is separate from both: it rewrites numeric
    // literals to their suffixed spelling (`1000` → `1K`), in whichever path
    // runs (`docs/design/COST-AUTO.md` §5).
    let sizes = args.flag("sizes");
    let fmt_opts = format::FormatOptions { sizes };
    let opts = rewrite::Options {
        derived: args.flag("derived"),
        contracts: args.flag("contracts"),
        types: args.flag("types"),
    };
    if opts.any() {
        let mut outcome = rewrite::rewrite(&src, opts);
        if opts.types {
            outcome = checked_aliases(&path, &src, opts, outcome, args);
        }
        if sizes && outcome.refused.is_none() {
            let formatted = format::format_source_with(&outcome.text, fmt_opts);
            if formatted.text != outcome.text {
                outcome.changes.push(rewrite::Change {
                    kind: rewrite::ChangeKind::Sizes,
                    line: 1,
                    function: String::new(),
                    why: "numeric literals rewritten with `K`/`M`/`G`/`KiB`/`MiB`/`GiB` \
                          suffixes (`--sizes`)"
                        .to_string(),
                });
                outcome.text = formatted.text;
            }
        }
        let report = rewrite::report(&path, &outcome, !outcome.changes.is_empty());
        if args.flag("check") {
            // A refusal (the file does not parse) is reported even when nothing
            // would change: "we did nothing" has a reason, and silence would
            // read as "the form is canonical".
            if !report.is_empty() {
                print!("{report}");
            }
            // Only a change the mode is willing to make is a rejection: a
            // finding it has already refused to name (``blocked``) is reported
            // above, but `--check` may not demand a rewrite the same run would
            // decline to write (`docs/design/TYPES.md` §3 C item 2).
            let findings = outcome.changes.len()
                + outcome.types.iter().filter(|f| f.blocked.is_none()).count();
            if findings == 0 {
                return Ok(OK);
            }
            let d = tool_diagnostic(
                ErrorCode::Parse,
                "FORMAT",
                format!(
                    "`{path}` is not in the normal form: {} change(s) and {} type finding(s) \
                     (`constraints` in docs/design/TYPES.md §3 B/C)",
                    outcome.changes.len(),
                    outcome.types.len()
                ),
            );
            return Ok(report_one(&path, &src, &d, args.flag("json")));
        }
        if args.flag("write") {
            if outcome.text != src {
                std::fs::write(&path, &outcome.text).map_err(|e| io_error(&path, "write", &e))?;
            }
            // A refusal is printed even though nothing was written: "we did not
            // touch it" has a reason, and silence would read as "it was already
            // in normal form".
            print!("{report}");
            return Ok(OK);
        }
        print!("{}", outcome.text);
        return Ok(OK);
    }
    let formatted = format::format_source_with(&src, fmt_opts);
    if args.flag("check") {
        if formatted.text == src {
            return Ok(OK);
        }
        let d = tool_diagnostic(
            ErrorCode::Parse,
            "FORMAT",
            format!("`{path}` is not canonically formatted"),
        );
        return Ok(report_one(&path, &src, &d, args.flag("json")));
    }
    if args.flag("write") {
        if formatted.text != src {
            std::fs::write(&path, &formatted.text).map_err(|e| io_error(&path, "write", &e))?;
            println!("formatted {path}");
        }
        return Ok(OK);
    }
    print!("{}", formatted.text);
    Ok(OK)
}

/// `lat audit-repo` — the Iron Gate audit of the repository itself (§16 suite 30).
/// `lat hash <file>` / `lat hash --domain constants` / `lat hash <file> --regression <prev>`
/// (§2.4, §15.2). Prints the canonical content address of every function, one
/// `name #hex` per line, sorted by name. `--regression` compares against a
/// previous output and exits 1 on any changed, added or removed item.
fn cmd_hash(args: &Args) -> Result<i32, CliError> {
    if let Some(dom) = args.value("domain") {
        if dom != "constants" {
            return Err(usage_error(&format!(
                "`hash --domain` takes `constants`, got `{dom}`"
            )));
        }
        for (name, value) in lattice_tool::audit::constants_table() {
            println!("{name} = {value}");
        }
        return Ok(OK);
    }
    let a = load(args)?;
    if a.failed() {
        return Ok(report(&a, false, args.flag("first")));
    }
    let current: std::collections::BTreeMap<String, String> = a
        .core
        .functions
        .iter()
        .map(|f| (f.name.clone(), f.hash.hex.clone()))
        .collect();
    let Some(prev) = args.value("regression") else {
        for (name, hex) in &current {
            println!("{name} #{hex}");
        }
        return Ok(OK);
    };
    let text = std::fs::read_to_string(prev)
        .map_err(|e| format!("lat hash: cannot read `{prev}`: {e}"))?;
    let mut want = std::collections::BTreeMap::new();
    for line in text.lines().filter(|l| !l.trim().is_empty()) {
        let mut it = line.split_whitespace();
        match (it.next(), it.next()) {
            (Some(name), Some(h)) => {
                want.insert(name.to_string(), h.trim_start_matches('#').to_string());
            }
            _ => {
                return Err(CliError::Usage(format!(
                    "lat hash: malformed line in `{prev}`: `{line}`"
                )))
            }
        }
    }
    let mut changed = 0usize;
    for (name, hex) in &current {
        match want.get(name) {
            Some(w) if w == hex => {}
            Some(w) => {
                println!("HASH_REGRESSION {name} #{w} -> #{hex}");
                changed += 1;
            }
            None => {
                println!("HASH_NEW {name} #{hex}");
                changed += 1;
            }
        }
    }
    for name in want.keys().filter(|n| !current.contains_key(*n)) {
        println!("HASH_REMOVED {name}");
        changed += 1;
    }
    if changed == 0 {
        println!("hashes stable: {} items", current.len());
        Ok(OK)
    } else {
        Ok(REJECTED)
    }
}

/// `lat mcp` (§13): `--stats <file>` and `--mask <file|surface>` print one
/// JSON object and exit; with neither, serve JSON-RPC 2.0 on stdin/stdout.
/// `lat verify-bundle <file.latb> [--trusted-pubkey hex]` (§11.4, §15.2).
///
/// Establishes the trust step only: the signature against the given key, or
/// the TCB check when no key is given. The capability-against-manifest step
/// needs a manifest, which this command does not take, so it is not performed
/// here (DEVIATIONS D-38). With no key and no TCB verifier wired in, the
/// bundle is refused (`PCC_UNAVAILABLE`), never run.
/// `lat replay <file.lat> <file.latr> [--entry n]` (§12.6, §15.2).
///
/// The trace is verified (framing, record count, dense sequence), the program is
/// re-run in deterministic mode, and the two event streams must agree field for
/// field. A v2 trace verifies but carries no determinism claim (`E8003`, a
/// warning). The library's prefix rule is stricter here: a length difference
/// fails, because the trace names events the program did not produce.
/// `lat conformance --op-matrix all [--fp-mode strict|fast] [--json]` (§11.4).
/// Exit 0: every case agrees with the reference and the native side was
/// checked. Exit 1: VM/LLVM disagree or an available backend fails. Exit 3:
/// nothing disagrees, but a required side (LLVM, or fast-mode γ sampling) was
/// not checked, so the gate cannot be claimed green.
fn cmd_conformance(args: &Args) -> Result<i32, CliError> {
    let matrix = args
        .value("op-matrix")
        .ok_or_else(|| usage_error("`conformance` needs --op-matrix all"))?;
    let mode_name = args.value("fp-mode").unwrap_or("strict");
    let mode = lattice_vm::conformance::FpMode::parse(mode_name).ok_or_else(|| {
        usage_error(&format!(
            "--fp-mode takes strict or fast, got `{mode_name}`"
        ))
    })?;
    let report = lattice_vm::conformance::run(matrix, mode).map_err(|e| usage_error(&e))?;
    let failures: Vec<&lattice_vm::conformance::Case> =
        report.cases.iter().filter(|c| !c.ok).collect();
    let code = if !failures.is_empty() {
        1
    } else if report.green() {
        0
    } else {
        UNAVAILABLE
    };
    let status = if code == 0 {
        "green"
    } else if code == 1 {
        "red"
    } else {
        "unchecked"
    };
    let unchecked: Vec<String> = [
        report.native_skipped.clone(),
        report.gamma_skipped.clone(),
        report.aarch64_skipped.clone(),
    ]
    .into_iter()
    .flatten()
    .collect();
    if args.flag("json") {
        let doc = json_object(vec![
            ("command", Json::Str("conformance".into())),
            ("op_matrix", Json::Str(matrix.into())),
            ("fp_mode", Json::Str(report.mode.into())),
            ("status", Json::Str(status.into())),
            ("passed", Json::Int(report.passed() as i64)),
            ("failed", Json::Int(report.failed() as i64)),
            ("native_checked", Json::Int(report.native_checked as i64)),
            ("aarch64_compiled", Json::Bool(report.aarch64_compiled)),
            (
                "unchecked",
                json_array(unchecked.iter().map(|u| Json::Str(u.clone())).collect()),
            ),
            (
                "failures",
                json_array(
                    failures
                        .iter()
                        .take(200)
                        .map(|c| {
                            json_object(vec![
                                ("family", Json::Str(c.family.into())),
                                ("type", Json::Str(c.ty.clone())),
                                (
                                    "operands",
                                    json_array(
                                        c.operands.iter().map(|o| Json::Str(o.clone())).collect(),
                                    ),
                                ),
                                ("expected", Json::Str(c.expected.clone())),
                                ("actual", Json::Str(c.actual.clone())),
                            ])
                        })
                        .collect(),
                ),
            ),
        ]);
        println!("{}", doc.compact());
    } else {
        println!(
            "conformance --op-matrix {matrix} --fp-mode {}: {} passed, {} failed",
            report.mode,
            report.passed(),
            report.failed()
        );
        if report.native_skipped.is_none() {
            println!("LLVM: {} native cases compared", report.native_checked);
        }
        if report.aarch64_compiled {
            println!(
                "AArch64: matrix IR compiles for aarch64-linux-gnu (compile only; not executed)"
            );
        }
        for c in failures.iter().take(20) {
            println!(
                "  FAIL {} {} {:?}: expected {}, got {}",
                c.family, c.ty, c.operands, c.expected, c.actual
            );
        }
        for u in &unchecked {
            println!("  unchecked: {u}");
        }
        println!("status: {status}");
    }
    if code == UNAVAILABLE {
        eprintln!(
            "lat conformance: gate not claimed green; unchecked: {}",
            unchecked.join("; ")
        );
    }
    Ok(code)
}

fn cmd_replay(args: &Args) -> Result<i32, CliError> {
    let latr = args
        .positional
        .get(1)
        .ok_or_else(|| usage_error("`replay` needs a .lat file and a .latr trace"))?;
    let bytes = std::fs::read(latr).map_err(|e| io_error(latr, "read", &e))?;
    let recorded = match Replay::read_v2(&bytes) {
        Ok(r) => r,
        Err(e) => return Ok(report_diagnostic(&e.diagnostic(), false)),
    };
    let a = load(args)?;
    if a.failed() {
        return Ok(report(&a, false, false));
    }
    if let Some(code) = refuse_unverified_ffi(&a, "replay") {
        return Ok(code);
    }
    let entry = match args.value("entry") {
        Some(e) => e.to_string(),
        None => default_entry(&a)?,
    };
    let st = match settings_for(args) {
        Ok(st) => st,
        Err(d) => return Ok(report_diagnostic(&d, false)),
    };
    // Replay is always deterministic (§12.6); the grant set is the manifest's.
    let rs = match settings::resolve_run(&st, None, true) {
        Ok(rs) => rs,
        Err(d) => return Ok(report_diagnostic(&d, false)),
    };
    let (lir, _erase) = match erase_checked_for_execution(&a) {
        Ok(value) => value,
        Err(d) => return Ok(report_one(&a.path, &a.src, &d, false)),
    };
    let function = entry_function(&lir, &entry)?;
    let vals = entry_arguments(function, &entry, &args.values("arg"))?;
    let trace = std::sync::Arc::new(lattice_runtime::recorder::Recorder::new(recorded.seed));
    let mut machine = lattice_vm::machine::Machine::new(&lir)
        .with_caps(rs.caps.clone())
        .with_trace(trace.clone());
    if let Err(d) = machine.run(&entry, vals) {
        return Ok(report_one(&a.path, &a.src, &d, false));
    }
    let replayed = Replay {
        version: LATR_VERSION,
        seed: recorded.seed,
        records: trace.records(),
        declared_version: LATR_VERSION,
    };
    let verdict = match check_replay(&recorded, &replayed) {
        Ok(v) => v,
        Err(e) => return Ok(report_diagnostic(&e.diagnostic(), false)),
    };
    match verdict {
        ReplayVerdict::Identical { records } => {
            println!("replay identical over {records} records");
            Ok(OK)
        }
        ReplayVerdict::VerifiedWithoutClaim { records } => {
            eprintln!(
                "warning[E8003/LATR_TOO_OLD]: trace is version {}; version {LATR_VERSION} is required for a determinism claim",
                recorded.declared_version
            );
            println!("trace verified over {records} records; no determinism claim");
            Ok(OK)
        }
        ReplayVerdict::Diverged(d) => Ok(report_diagnostic(&d.diagnostic(), false)),
        ReplayVerdict::LengthMismatch { recorded, replayed } => {
            eprintln!("replay length differs: {recorded} recorded, {replayed} replayed");
            Ok(REJECTED)
        }
    }
}

fn cmd_verify_bundle(args: &Args) -> Result<i32, CliError> {
    let path = args
        .positional
        .first()
        .ok_or_else(|| usage_error("`verify-bundle` needs a .latb file"))?;
    let key = match args.value("trusted-pubkey") {
        Some(h) => Some(parse_pubkey_hex(h).map_err(|e| usage_error(&e))?),
        None => None,
    };
    let bytes = std::fs::read(path).map_err(|e| io_error(path, "read", &e))?;
    let container = match lattice_vm::container::Container::parse(&bytes) {
        Ok(c) => c,
        Err(d) => return Ok(report_diagnostic(&d, false)),
    };
    // Without a key the §11.4 TCB check runs — and for a LIR-form bundle that
    // check *is* the certificate bundle (D-96): receipts re-checked against
    // their goals, chained to the declared Core program, covering every
    // cert-claiming instruction. A source-form bundle is re-derived by
    // `run`/`check`, which hold the frontend; here it establishes nothing.
    let certs = container.certs.clone();
    let check = |claim: &Claim, payload: &[u8]| -> Result<(), Diagnostic> {
        match lattice_vm::container::payload_of(payload)? {
            lattice_vm::container::Payload::Lir(program) => {
                let Some(bytes) = &certs else {
                    return Err(bundle_diagnostic(
                        "LIR bundle without a certificate bundle cannot establish trust",
                    )
                    .with_subcode("NO_BUNDLE"));
                };
                lattice_vm::container::verify_cert_bundle(claim, &program, bytes)
            }
            lattice_vm::container::Payload::Source(_) => Err(bundle_diagnostic(
                "source-form bundle: the certificate TCB step applies to LIR payloads; `run`/`check` re-derive this form",
            )),
        }
    };
    let trust = match key {
        Some(pk) => lattice_vm::container::Trust::Pubkey(pk),
        None => lattice_vm::container::Trust::Tcb(&check),
    };
    // §11.4: with a key the signature alone establishes trust. Without one the
    // full TCB step runs — the certificates above *plus* the capability mask
    // against the manifest resolved for this bundle (the same upward search
    // `run` uses, §1.2; no manifest found means the default manifest, which
    // allows nothing, so a bundle declaring capabilities outside a project is
    // refused `E8002` rather than trusted blind). D-38.
    let outcome = if key.is_some() {
        lattice_vm::container::establish_trust(&container, trust)
    } else {
        match settings_for(args) {
            Ok(st) => lattice_vm::container::verify(&container, trust, &st.manifest, &[])
                .map(|verified| verified.by),
            Err(d) => Err(d),
        }
    };
    match outcome {
        Ok(by) => {
            println!("{path}: bundle trust established ({by:?})");
            Ok(OK)
        }
        Err(d) => Ok(report_diagnostic(&d, false)),
    }
}

/// A 32-byte Ed25519 public key as 64 hex digits.
fn parse_pubkey_hex(h: &str) -> Result<lattice_vm::ed25519::PublicKey, String> {
    if h.len() != 64 || !h.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err("--trusted-pubkey must be 64 hex digits (a 32-byte Ed25519 key)".into());
    }
    let mut out = [0u8; 32];
    for (i, b) in out.iter_mut().enumerate() {
        *b = u8::from_str_radix(&h[2 * i..2 * i + 2], 16).map_err(|e| e.to_string())?;
    }
    Ok(lattice_vm::ed25519::PublicKey(out))
}

fn cmd_mcp(args: &Args) -> Result<i32, CliError> {
    if args.flag("stats") {
        let path = args
            .positional
            .first()
            .ok_or_else(|| usage_error("`mcp --stats` needs a source file"))?;
        println!("{}", mcp::stats_json(path)?.compact());
        return Ok(OK);
    }
    if let Some(src) = args.value("mask") {
        println!("{}", mcp::mask_json(src)?.compact());
        return Ok(OK);
    }
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    mcp::serve(stdin.lock(), stdout.lock()).map_err(|e| format!("lat mcp: {e}"))?;
    Ok(OK)
}

fn cmd_lsp() -> Result<i32, CliError> {
    let stdin = std::io::stdin();
    let stdout = std::io::stdout();
    lsp::serve(stdin.lock(), stdout.lock()).map_err(|e| format!("lat lsp: {e}"))?;
    Ok(OK)
}

fn cmd_audit(args: &Args) -> Result<i32, CliError> {
    let root = match args.value("root") {
        Some(r) => std::path::PathBuf::from(r),
        None => std::env::current_dir().map_err(|e| format!("lat: no working directory: {e}"))?,
    };
    if !root.join("crates").is_dir() {
        return Err(usage_error(&format!(
            "`audit-repo` needs the workspace root (no `crates/` in {})",
            root.display()
        )));
    }
    let mut report = lattice_tool::audit::audit_repo(&root);
    // §12.4 conformance of `core`/`std` (§16 suite 26): examples and the parts
    // of a `cost`/`eff` claim that are derivable from the sources. The library is
    // part of this repository, so its conformance is part of this audit — a
    // stdlib item without an example or with a false contract is a repository
    // defect, not a documentation gap.
    let stdlib = args
        .value("std-dir")
        .map(std::path::PathBuf::from)
        .map(|p| if p.is_absolute() { p } else { root.join(p) })
        .unwrap_or_else(|| root.join("stdlib"));
    if stdlib.is_dir() {
        report.checks.extend(stdlib_audit::checks(&stdlib));
    }
    for (flag, id, label) in [
        ("std-dir", "stdlib-dir", "standard library directory"),
        ("runtime-dir", "runtime-dir", "runtime source directory"),
    ] {
        if let Some(raw) = args.value(flag) {
            let supplied = std::path::PathBuf::from(raw);
            let dir = if supplied.is_absolute() {
                supplied
            } else {
                root.join(supplied)
            };
            let ok = dir.is_dir();
            let entries = if ok {
                std::fs::read_dir(&dir)
                    .map(|entries| entries.count())
                    .unwrap_or(0)
            } else {
                0
            };
            report.checks.push(lattice_tool::audit::Check {
                id,
                claim: format!("`{label}` exists and is readable ({flag})"),
                ok,
                detail: if ok {
                    format!("{} ({entries} entries)", dir.display())
                } else {
                    format!("{} does not exist or is not a directory", dir.display())
                },
            });
        }
    }
    if args.flag("json") {
        println!("{}", report.to_json().compact());
    } else {
        print!("{}", report.report());
    }
    Ok(if report.passed() { OK } else { REJECTED })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn help_json_is_the_inventory_and_exits_zero() {
        assert_eq!(run(&argv("--help --json")), OK);
    }

    /// The batch driver marks which test's bytes follow, and the parser has to
    /// believe the markers and nothing else: an off-by-one in the marker length
    /// turned every test into "native did not pass" the first time this ran.
    #[test]
    fn a_batch_stream_is_split_at_its_own_markers() {
        let tests = vec![
            ("first".to_string(), true),
            ("second".to_string(), true),
            ("never".to_string(), true),
        ];
        // Two tests that printed different things, and a third the batch never
        // reached because the process died inside the second.
        let stream = b"<<<T:first>>>\none\n<<<V:1>>>\n<<<T:second>>>\ntwo\nlines\n<<<V:0>>>\n";
        let split = batch_stream(stream, &tests);
        assert_eq!(split["first"], (b"one\n".to_vec(), Some(true)));
        assert_eq!(split["second"], (b"two\nlines\n".to_vec(), Some(false)));
        assert_eq!(split["never"], (Vec::new(), None));
    }

    /// A marker at the very end of the stream, with no bytes between it and the
    /// verdict: a test that printed nothing must come back empty, not missing.
    #[test]
    fn a_silent_test_is_an_empty_slice_not_a_missing_one() {
        let tests = vec![("quiet".to_string(), false)];
        let stream = b"<<<T:quiet>>>\n<<<V:1>>>\n";
        let split = batch_stream(stream, &tests);
        assert_eq!(split["quiet"], (Vec::new(), Some(true)));
    }

    #[test]
    fn an_unknown_mod_subcommand_is_a_usage_error() {
        assert_eq!(run(&argv("mod frobnicate")), USAGE);
    }

    fn argv(s: &str) -> Vec<String> {
        s.split_whitespace().map(|x| x.to_string()).collect()
    }

    /// A disagreement between the executers is reported as a divergence, with both
    /// answers named. No program in the suite is known to diverge any more — D-75's
    /// `<<` and D-76's loop arithmetic were the last two — so the reporting is
    /// pinned here, on the comparison itself, instead of on a fixture that would
    /// have to be a bug to exist.
    #[test]
    fn a_disagreement_between_the_executors_is_a_divergence() {
        let vm = Some(VmAnswer::Rejected(Diagnostic::new(
            ErrorCode::Backend,
            lattice_ast::Span::dummy(),
            "`286` does not fit in u8 (checked arithmetic)",
        )));
        let native = Some(NativeRun::Observed {
            passed: true,
            detail: "exit 0".to_string(),
            stdout: Vec::new(),
            stderr: Vec::new(),
        });
        match both_verdict("wraps", &vm, &native, &(Vec::new(), Vec::new())) {
            Verdict::Fail { diagnostic, line } => {
                assert_eq!(diagnostic.subcode, Some("DIVERGENCE"));
                assert_eq!(diagnostic.code, ErrorCode::Backend);
                assert!(line.starts_with("DIVERGED wraps (VM saw trap"), "{line}");
                assert!(line.contains("native saw exit 0"), "{line}");
            }
            Verdict::Pass { note } => panic!("a disagreement is not a pass: {note}"),
        }
        // The same two answers from opposite sides is the same verdict.
        let vm = Some(VmAnswer::Pass("true".to_string()));
        let native = Some(NativeRun::Observed {
            passed: false,
            detail: "exit 1".to_string(),
            stdout: Vec::new(),
            stderr: Vec::new(),
        });
        match both_verdict("misses", &vm, &native, &(Vec::new(), Vec::new())) {
            Verdict::Fail { line, .. } => {
                assert!(line.starts_with("DIVERGED misses (VM saw true"), "{line}")
            }
            Verdict::Pass { note } => panic!("a disagreement is not a pass: {note}"),
        }
    }

    /// Same verdict, different bytes: the `print!` family (§12.2) makes output a
    /// first-class part of the answer, so two executors that both return `true`
    /// while printing different text are a divergence, not a pass.
    #[test]
    fn a_difference_in_printed_bytes_is_a_divergence() {
        let vm = Some(VmAnswer::Pass("bool true".to_string()));
        let native = Some(NativeRun::Observed {
            passed: true,
            detail: "exit 0".to_string(),
            stdout: b"-0\n".to_vec(),
            stderr: Vec::new(),
        });
        match both_verdict("prints", &vm, &native, &(b"0\n".to_vec(), Vec::new())) {
            Verdict::Fail { diagnostic, line } => {
                assert_eq!(diagnostic.subcode, Some("DIVERGENCE"));
                assert!(line.starts_with("DIVERGED prints (VM printed"), "{line}");
                assert!(line.contains("\"0\\n\""), "{line}");
                assert!(line.contains("\"-0\\n\""), "{line}");
            }
            Verdict::Pass { note } => panic!("different output is not a pass: {note}"),
        }
        // Identical bytes on both sides leave the ordinary verdict alone.
        let native = Some(NativeRun::Observed {
            passed: true,
            detail: "exit 0".to_string(),
            stdout: b"0\n".to_vec(),
            stderr: Vec::new(),
        });
        match both_verdict("prints", &vm, &native, &(b"0\n".to_vec(), Vec::new())) {
            Verdict::Pass { note } => assert!(note.contains("vm == native"), "{note}"),
            Verdict::Fail { line, .. } => panic!("same bytes are not a divergence: {line}"),
        }
    }

    #[test]
    fn version_is_a_meta_flag_not_a_command() {
        assert_eq!(run(&argv("--version")), OK);
        assert_eq!(run(&argv("--version=3.0.6")), USAGE);
        assert_eq!(run(&argv("version")), USAGE);
        assert_eq!(run(&argv("help")), USAGE);
    }

    #[test]
    fn no_command_is_a_usage_error() {
        assert_eq!(run(&[]), USAGE);
        assert_eq!(run(&argv("--help")), OK);
    }

    #[test]
    fn an_unknown_command_is_a_usage_error() {
        assert_eq!(run(&argv("frobnicate")), USAGE);
    }

    #[test]
    fn unknown_targets_are_rejected_with_the_list() {
        let e = target_of("wasm").unwrap_err();
        assert!(e.contains("llvm-ir"), "{e}");
        assert!(target_of("lbc").is_err());
        assert_eq!(target_of("llvm-ir").unwrap(), BuildTarget::LlvmIr);
    }

    #[test]
    fn values_parse_including_floats_and_bools() {
        use lattice_vm::value::Value;
        assert_eq!(value_of("42").unwrap(), Value::Int(42));
        assert_eq!(value_of("true").unwrap(), Value::Bool(true));
        assert!(matches!(value_of("1.5").unwrap(), Value::Float(_)));
        assert!(value_of("nope").is_err());
        let ptr = LirTy::Ptr {
            to: Box::new(LirTy::int(8, false)),
            mutable: false,
        };
        assert!(value_for(&ptr, "1").is_err());
    }

    #[test]
    fn the_provider_set_enters_the_program_hash_and_nothing_else_changes() {
        // Rule 4: two roots differing only in the provider they name are
        // different binaries. The bodies below are identical text except the
        // clause value, and both call the same method on the bound `fs`:
        // linking follows method calls, so a provider whose `Fs` impl is
        // never called is not linked and the clause reads as "does not
        // implement" — the bodies must not be the difference.
        // Block 8 puts the construction inside the clause, so the cores
        // differ as well; the set is still recorded beside the hash (and
        // beside the lockfile fingerprint) as `kind=<written expression>`.
        let with = |clause: &str| {
            format!(
                "use std::sim::fs::Fs;\nuse std::sim::fs::file;\nuse std::sim::fs::mem;\nuse std::sim::fs::tmp_dir;\n\npub fn main() -> i64\n  {clause}\n  eff(fs) cost(time <= 65536, work <= 65536, mem <= 65536)\n{{\n  let mut data: own Vec[u8] = Vec::new();\n  data.push(7u8);\n  let w1 = match fs.write(\"x.txt\", &data) {{ Result::Ok(_) => 0u64, Result::Err(_) => 1u64 }};\n  data.free();\n  fs.free();\n  if w1 == 0u64 {{ 0 }} else {{ 1 }}\n}}\n"
            )
        };
        let a = pipeline::analyze(
            "a.lat",
            &with("provides(fs = mem(file(\"a\", 1u64), file(\"b\", 1u64), file(\"c\", 1u64), file(\"d\", 1u64)))"),
            &pipeline::Options::default(),
        );
        let b = pipeline::analyze(
            "b.lat",
            &with("provides(fs = tmp_dir())"),
            &pipeline::Options::default(),
        );
        assert!(a.diagnostics.is_empty(), "{:?}", a.diagnostics);
        assert!(b.diagnostics.is_empty(), "{:?}", b.diagnostics);
        assert_eq!(
            provider_set(&a),
            vec!["fs=mem(file(\"a\", 1u64), file(\"b\", 1u64), file(\"c\", 1u64), file(\"d\", 1u64))".to_string()]
        );
        assert_eq!(provider_set(&b), vec!["fs=tmp_dir()".to_string()]);
        assert_ne!(
            core_program_hash(&a.core, &provider_set(&a)),
            core_program_hash(&b.core, &provider_set(&b))
        );
    }
}
