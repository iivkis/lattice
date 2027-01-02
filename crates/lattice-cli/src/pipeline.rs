//! The compiler pipeline the commands share: read → parse → expand → lower →
//! solve obligations → order.
//!
//! Every command goes through the *same* function, so `lat stats` can never
//! report on a program `lat check` would reject: there is one program.

use lattice_ast::core::{ArithMode, CertRef, CoreProgram, Op};
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::DEFAULT_LOCAL_CONTEXT;
use lattice_ast::Span;
use lattice_core::cert_check::{check_proof, LemmaFact, LemmaTable};
use lattice_expand::check::{expand_module, ExpandConfig, Expansion};
use lattice_expand::gates::CrateShape;
use lattice_expand::lower::{ObligationKind, ObligationRequest};
use lattice_lir::erase::stored_lir_ty;
use lattice_lir::{lir::LirTy, LayoutEnv, Repr};
use lattice_solver::counterexample::Reject;
use lattice_solver::tactics::{solve, Obligation, SolveOutcome, Tactic};

/// What one source file became.
#[derive(Clone)]
pub struct Analyzed {
    pub path: String,
    pub src: String,
    pub diagnostics: Vec<Diagnostic>,
    pub core: CoreProgram,
    /// Present only when the file parsed and expanded.
    pub expansion: Option<Expansion>,
    /// The capability mask a `.latb` container claims (§11.4), when the input was
    /// one. `run` narrows the runtime grant to it: a bundle was built for a
    /// program that declared these caps, so it cannot be run with more.
    pub bundle_caps: Option<Vec<String>>,
    /// The program a `.latb` carried, when the payload was the LIR form: already
    /// decoded and linearly verified by `lattice_lir::payload::verify`, so the
    /// frontend does not run at all. `core` is empty for such an input, and the
    /// commands that read source refuse it rather than print an empty program.
    pub artifact: Option<lattice_lir::LirProgram>,
}

impl Analyzed {
    pub fn failed(&self) -> bool {
        !self.diagnostics.is_empty()
    }
    /// Names of functions in source order, which `run` and `test` need.
    pub fn function_names(&self) -> Vec<String> {
        self.core.functions.iter().map(|f| f.name.clone()).collect()
    }
    /// The executable Core after closing generic templates, plus a separate
    /// validation-only core for unresolved enum payload layouts. The public
    /// `core` field deliberately remains the lowered source program so
    /// `view --human`, `view --core` and source diagnostics can still show an
    /// uninstantiated generic declaration.
    pub fn execution_cores(&self) -> (CoreProgram, CoreProgram) {
        let Some(expansion) = &self.expansion else {
            return (
                self.core.clone(),
                CoreProgram {
                    functions: Vec::new(),
                },
            );
        };
        let monomorphised = lattice_expand::monomorphise::monomorphise_for_execution(
            &expansion.lowered.funcs,
            &expansion.types,
        );
        (
            CoreProgram {
                functions: monomorphised.functions,
            },
            CoreProgram {
                functions: monomorphised.enum_layout_validation,
            },
        )
    }

    /// Attach the program's bind table to an erased program (SPEC §7.2,
    /// DEVIATIONS D-105): the metadata a bind call needs to cross the C
    /// boundary — symbol, library, erased signature — which the source
    /// `#[bind]` blocks carry but erasure never sees. A parameter or result
    /// with no erased form refuses the attach rather than dropping the bind
    /// silently (a dropped bind would resurface as an undefined symbol).
    pub fn attach_binds(&self, program: &mut lattice_lir::lir::LirProgram) -> Result<(), String> {
        let Some(expansion) = &self.expansion else {
            return Ok(());
        };
        let layout = layout_env(expansion);
        let mut binds = std::collections::BTreeMap::new();
        for block in expansion.binds.blocks.values() {
            for f in &block.funs {
                let mut params = Vec::new();
                for p in f.params.iter().filter(|p| !p.attr_only) {
                    let ty = stored_lir_ty(&p.ty, &layout).ok_or_else(|| {
                        format!(
                            "bind `{}` parameter `{}` ({:?}) has no erased form",
                            f.name, p.name, p.ty
                        )
                    })?;
                    params.push(ty);
                }
                let mut rets = Vec::new();
                for (_, ty) in &f.rets {
                    let ty = stored_lir_ty(ty, &layout).ok_or_else(|| {
                        format!("bind `{}` has a result with no erased form", f.name)
                    })?;
                    rets.push(ty);
                }
                binds.insert(
                    f.name.clone(),
                    lattice_lir::lir::BindFn {
                        name: f.name.clone(),
                        symbol: f.symbol.clone(),
                        lib: block.lib.clone(),
                        params,
                        rets,
                    },
                );
            }
        }
        // A bind declared in a submodule is called by its qualified name
        // (`clock::clock_gettime`), while the table above is keyed by the
        // bare one. Alias every qualified call target whose head names a
        // bind and which no program function owns, so both executors find
        // the crossing by the name the call site actually carries.
        {
            use lattice_lir::lir::LirInstr;
            let fn_names: std::collections::BTreeSet<&str> =
                program.functions.iter().map(|f| f.name.as_str()).collect();
            let mut aliases: Vec<(String, lattice_lir::lir::BindFn)> = Vec::new();
            for f in &program.functions {
                for region in &f.regions {
                    for ins in &region.instrs {
                        if let LirInstr::Call { target, .. } = ins {
                            if fn_names.contains(target.as_str()) || binds.contains_key(target) {
                                continue;
                            }
                            if let Some(bare) = target.rsplit("::").next() {
                                if let Some(bf) = binds.get(bare) {
                                    aliases.push((target.clone(), bf.clone()));
                                }
                            }
                        }
                    }
                }
            }
            for (target, bf) in aliases {
                binds.insert(target, bf);
            }
        }
        program.binds = binds;
        Ok(())
    }
}

/// Build the type layout used by both export validation and erasure. Keeping
/// this in the shared pipeline prevents `lat check` from counting a runtime
/// `Fin` return differently from the LIR backend.
pub fn layout_env(expansion: &Expansion) -> LayoutEnv {
    let mut layout = LayoutEnv::default();
    // Qualified keys first (D-119): erasure resolves a type by its rendered
    // path before its head, so two same-spelled types in different modules
    // carry different layouts. Bare entries follow for bare spellings, and
    // standard types also fill their bare slot when a user type of the same
    // name suppressed the bare fallback map — a bare spelling in a standard
    // signature still denotes the standard type.
    for (name, info) in &expansion.types.qualified_enums {
        layout.add_enum(name.clone(), info.variants.clone());
        layout.add_enum_generics(name.clone(), info.generics.clone());
    }
    for (name, s) in &expansion.types.qualified_structs {
        layout.add_named_struct(
            name.clone(),
            if s.repr_c { Repr::C } else { Repr::None },
            s.fields.clone(),
        );
        layout
            .struct_generics
            .insert(name.clone(), s.generic_arities.clone());
    }
    for (name, info) in &expansion.types.enums {
        layout.add_enum(name.clone(), info.variants.clone());
        layout.add_enum_generics(name.clone(), info.generics.clone());
    }
    for (name, s) in &expansion.types.structs {
        layout.add_named_struct(
            name.clone(),
            if s.repr_c { Repr::C } else { Repr::None },
            s.fields.clone(),
        );
        layout
            .struct_generics
            .insert(name.clone(), s.generic_arities.clone());
    }
    for (name, info) in &expansion.types.qualified_enums {
        if name.starts_with("std::") || name.starts_with("core::") {
            let bare = name.rsplit("::").next().unwrap_or(name);
            if !layout.enum_variants.contains_key(bare) {
                layout.add_enum(bare.to_string(), info.variants.clone());
                layout.add_enum_generics(bare.to_string(), info.generics.clone());
            }
        }
    }
    for (name, s) in &expansion.types.qualified_structs {
        if name.starts_with("std::") || name.starts_with("core::") {
            let bare = name.rsplit("::").next().unwrap_or(name);
            if !layout.structs.contains_key(bare) {
                layout.add_named_struct(
                    bare.to_string(),
                    if s.repr_c { Repr::C } else { Repr::None },
                    s.fields.clone(),
                );
                layout
                    .struct_generics
                    .entry(bare.to_string())
                    .or_insert_with(|| s.generic_arities.clone());
            }
        }
    }
    layout
}

/// Check aggregate return types at a C export boundary. Multi-value returns
/// are checked again after erasure, when their caller-owned result layout is
/// known; erased/proof-only components must not cause a false rejection.
/// Module items are visited recursively because export symbols are qualified
/// after lowering.
fn validate_export_returns(core: &CoreProgram, expansion: &Expansion) -> Vec<Diagnostic> {
    let layout = layout_env(expansion);
    fn visit(
        items: &[lattice_ast::surface::Item],
        module: &mut Vec<String>,
        core: &CoreProgram,
        layout: &LayoutEnv,
        out: &mut Vec<Diagnostic>,
    ) {
        for item in items {
            match &item.kind {
                lattice_ast::surface::ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        module.push(m.name.name.clone());
                        visit(inner, module, core, layout, out);
                        module.pop();
                    }
                }
                lattice_ast::surface::ItemKind::Fn(decl) if item.has_attr("export") => {
                    let qualified = if module.is_empty() {
                        decl.name.name.clone()
                    } else {
                        format!("{}::{}", module.join("::"), decl.name.name)
                    };
                    let function = core.functions.iter().find(|f| f.name == qualified);
                    let non_erased = function
                        .map(|f| {
                            f.rets
                                .iter()
                                .filter(|ty| stored_lir_ty(ty, layout).is_some())
                                .count()
                        })
                        .unwrap_or_else(|| {
                            decl.ret
                                .as_ref()
                                .map(|r| {
                                    r.components
                                        .iter()
                                        .filter(|component| {
                                            stored_lir_ty(&component.ty, layout).is_some()
                                        })
                                        .count()
                                })
                                .unwrap_or(0)
                        });
                    let span = decl.ret.as_ref().map(|r| r.span).unwrap_or(decl.span);
                    if non_erased == 1 {
                        let return_ty = function
                            .and_then(|f| {
                                if f.rets.len() == 1 {
                                    f.rets.first()
                                } else {
                                    None
                                }
                            })
                            .or_else(|| {
                                decl.ret.as_ref().and_then(|r| {
                                    if r.components.len() == 1 {
                                        r.components.first().map(|c| &c.ty)
                                    } else {
                                        None
                                    }
                                })
                            });
                        if let Some(LirTy::Struct { name, size, .. }) =
                            return_ty.and_then(|ty| stored_lir_ty(ty, layout))
                        {
                            let valid = size > 0
                                && matches!(
                                    layout.structs.get(&name),
                                    Some((Repr::C, fields)) if !fields.is_empty()
                                );
                            if !valid {
                                out.push(
                                    Diagnostic::new(
                                        ErrorCode::NotPodCabi,
                                        span,
                                        format!(
                                            "export `{qualified}` returns aggregate `{name}`, but C aggregate returns require a non-empty #[repr(\"C\")] struct"
                                        ),
                                    )
                                    .with_subcode("NOT_CABI"),
                                );
                            }
                        }
                    }
                    // Multiple non-erased returns are represented by the
                    // generated caller-owned result structure after erasure.
                    // Do not reject them at the surface layer.
                }
                _ => {}
            }
        }
    }

    let mut diagnostics = Vec::new();
    visit(
        &expansion.items,
        &mut Vec::new(),
        core,
        &layout,
        &mut diagnostics,
    );
    diagnostics
}

/// Analysis options that map onto declared policy rather than convenience.
#[derive(Clone, Debug)]
pub struct Options {
    /// Run the §8 policy gates (quality findings are diagnostics too).
    pub policy: bool,
    /// Run the `clang` header preflight (§7).
    pub preflight: bool,
    /// Crate shape from the manifest (`[package] kind`, `[arch] role`,
    /// `[quality] profile`) — §1.2/§8. Resolved once by `settings`.
    pub shape: CrateShape,
    /// `[solver] budget_steps`: solver iterations per obligation (§6.3).
    pub budget_steps: u64,
    /// `[solver] local_context`: how many facts one obligation may be built
    /// over. Past this the obligation is refused with the place to split it,
    /// before the solver is asked (D-72, §3.3 of `docs/DIRECTION.md`).
    pub local_context: usize,
    /// `[quality] type_budget`: the token budget of §8 `E7014/TYPE_BLOAT`
    /// (`docs/TYPES.md` §3 B).
    pub type_budget: usize,
    /// `--triple T`, already parsed: the target whose facts `#[cfg]` evaluates
    /// against (§3.2). `None` means the host facts (`linux`/`x86_64`). The CLI
    /// rejects a malformed triple as a usage error, so nothing here needs to.
    pub facts: Option<lattice_expand::cfg::TargetFacts>,
    /// The build list as directories, when the program has one (§1.3.9). String
    /// and content imports are attached to the program from these sources; with
    /// `None` (no manifest, or a caller that does not build) every such import
    /// stays what it was before — a checked name with nothing behind it.
    pub externs: Option<crate::pkg::load::Sources>,
}

impl Default for Options {
    fn default() -> Options {
        Options {
            policy: true,
            preflight: false,
            shape: CrateShape::default(),
            budget_steps: 20_000,
            local_context: DEFAULT_LOCAL_CONTEXT,
            type_budget: lattice_ast::manifest::TYPE_BUDGET,
            facts: None,
            externs: None,
        }
    }
}

/// Analyze `src` as if it lived at `path`.
pub fn analyze(path: &str, src: &str, opts: &Options) -> Analyzed {
    analyze_inner(path, src, opts)
}

fn analyze_inner(path: &str, src: &str, opts: &Options) -> Analyzed {
    let mut file = lattice_expand::parse_file(src);
    // §3.2 file modules: `mod x;` is loaded from `<dir>/x.lat` or `<dir>/x/mod.lat`.
    let mut module_diags = Vec::new();
    let dir = std::path::Path::new(path)
        .parent()
        .unwrap_or(std::path::Path::new("."));
    load_module_files(&mut file.items, dir, &mut module_diags);
    // §1.3.9: the sources of imported modules, attached as modules at the import
    // site. Before expansion, so the ordinary name/visibility/cost machinery
    // sees one program — a dependency is not a second compilation unit here.
    let mut externs: Vec<Vec<String>> = Vec::new();
    if let Some(sources) = &opts.externs {
        externs = crate::pkg::load::attach(&mut file.items, sources, &mut module_diags);
    }
    if !file.diagnostics.is_empty() || !module_diags.is_empty() {
        let mut diagnostics = file.diagnostics.clone();
        diagnostics.extend(module_diags);
        order(&mut diagnostics);
        return Analyzed {
            path: path.into(),
            src: src.into(),
            diagnostics,
            core: CoreProgram {
                functions: Vec::new(),
            },
            expansion: None,
            bundle_caps: None,
            artifact: None,
        };
    }
    let facts = opts
        .facts
        .clone()
        .unwrap_or_else(lattice_expand::cfg::TargetFacts::linux_x86_64);
    let mut ex = expand_module(
        &file.items,
        &ExpandConfig {
            externs: externs.clone(),
            policy: opts.policy,
            preflight: opts.preflight,
            shape: opts.shape,
            facts,
            type_budget: opts.type_budget,
            ..ExpandConfig::default()
        },
    );
    let mut diagnostics = ex.diagnostics.clone();
    diagnostics.extend(ex.policy.iter().cloned());
    // Obligations are solved by the same solver the compiler uses; a rejection
    // becomes an E4002/E4003/E4004-family diagnostic carrying its CE (§15).
    // Non-arithmetic certificates are re-checked independently of the solver.
    let mut lemmas = LemmaTable::default();
    for (name, laws) in &ex.types.diff_laws {
        lemmas.add(LemmaFact {
            name: name.clone(),
            params: Vec::new(),
            requires: Vec::new(),
            ensures: Vec::new(),
            monoid_ensures: laws.clone(),
        });
    }
    let mut proved = Vec::new();
    let mut traps = Vec::new();
    for req in &ex.lowered.reqs {
        if let Some(proof) = &req.proof {
            match check_proof(&req.goal, proof, &lemmas) {
                Ok(()) => proved.push((req.clone(), proof.clone())),
                Err(error) => {
                    let mut reject = Reject::new("E2002", "CERT", error.message);
                    if let Some(residual) = error.residual {
                        reject = reject.with_residual(residual);
                    }
                    diagnostics.push(reject_diagnostic(req, reject));
                }
            }
            continue;
        }
        let tactic = if req.goal.product.is_some() {
            match Tactic::parse(&req.tactic) {
                Some(Tactic::Auto | Tactic::Cong) => Tactic::Cong,
                _ => Tactic::Lia,
            }
        } else {
            tactic_for(req.kind)
        };
        // The budget is checked before the solver runs, not after it gives up:
        // an obligation over a neighbourhood past the declared budget is refused
        // together with the place to split it. Checking it afterwards would mean
        // paying for the search that the budget exists to avoid (D-72).
        if req.facts > opts.local_context {
            diagnostics.push(nonlocal_diagnostic(req, opts.local_context));
            continue;
        }
        let mut ob = Obligation::new(req.goal.clone(), tactic);
        ob.budget_steps = opts.budget_steps;
        ob.lemmas = lemmas.clone();
        match solve(&ob) {
            SolveOutcome::Proved(proof) => proved.push((req.clone(), proof)),
            SolveOutcome::Rejected(r) => {
                // Integer overflow is an operational check (§3.3/H-1): an
                // undischarged obligation becomes a checked trap, not a rejection.
                // Keep solver-budget failures as diagnostics: exhausting the
                // compiler's budget is not evidence that a trap is safe or that
                // the program is correct. Contractual obligations always reject.
                if req.kind == ObligationKind::Overflow && r.sub != "SOLVER_BUDGET" {
                    if let Some(site) = req.site {
                        traps.push((req.function.clone(), site));
                        continue;
                    }
                }
                diagnostics.push(reject_diagnostic(req, r));
            }
        }
    }
    for (req, proof) in proved {
        let Some(site) = req.site else {
            continue;
        };
        if let Some(function) = ex
            .lowered
            .funcs
            .iter_mut()
            .find(|function| function.name == req.function)
        {
            if let Some(region) = function.regions.iter_mut().find(|r| r.id == site.region) {
                if let Some(instruction) = region.instrs.get_mut(site.instr) {
                    instruction.cert = Some(CertRef::new(
                        req.id,
                        proof.kind(),
                        lattice_ast::hash::hash_str(&format!(
                            "{}:{}:{:?}:{}:{:?}",
                            req.function,
                            req.id,
                            req.kind,
                            req.goal.cert_seed(),
                            proof
                        ))
                        .to_string(),
                    ));
                }
            }
        }
    }
    for (function_name, site) in traps {
        if let Some(function) = ex
            .lowered
            .funcs
            .iter_mut()
            .find(|function| function.name == function_name)
        {
            if let Some(region) = function.regions.iter_mut().find(|r| r.id == site.region) {
                if let Some(instruction) = region.instrs.get_mut(site.instr) {
                    instruction.trap = true;
                    instruction.cert = None;
                }
            }
        }
    }
    // Fail closed at the IR boundary as well: a checked source operation must
    // have either a certificate or an explicit trap. This covers operations
    // whose obligation could not be represented by lowering, and prevents a
    // missing certificate from becoming an unchecked native operation.
    for function in &mut ex.lowered.funcs {
        for region in &mut function.regions {
            for instruction in &mut region.instrs {
                let unchecked = match &instruction.op {
                    Op::Arith {
                        mode: ArithMode::Checked,
                        ..
                    }
                    | Op::Neg { .. } => instruction.cert.is_none(),
                    _ => false,
                };
                if unchecked {
                    instruction.trap = true;
                }
            }
        }
    }
    // Lowering computes hashes before obligations are solved. Recompute after
    // attaching certificates and trap markers so the public content address
    // describes the Core that the backends actually receive.
    for function in &mut ex.lowered.funcs {
        function.hash = lattice_ast::hash::canonical_fn(function);
    }
    // Keep the lowered source program here.  `Analyzed::execution_core`
    // monomorphises only at the executable boundary, after certificates and
    // traps have been attached; inspection layers must not lose templates.
    let core = CoreProgram {
        functions: ex.lowered.funcs.clone(),
    };
    diagnostics.extend(validate_export_returns(&core, &ex));
    order(&mut diagnostics);
    Analyzed {
        path: path.into(),
        src: src.into(),
        diagnostics,
        core,
        expansion: Some(ex),
        bundle_caps: None,
        artifact: None,
    }
}

/// Read and analyze a file.
pub fn analyze_file(path: &str, opts: &Options) -> std::io::Result<Analyzed> {
    let src = std::fs::read_to_string(path)?;
    Ok(analyze(path, &src, opts))
}

/// Resolve every `mod name;` in `items` against `dir` (§3.2): the module file is
/// `<dir>/name.lat` or `<dir>/name/mod.lat`, and exactly one must exist. A loaded
/// file's own `mod` declarations resolve against the directory it lives in.
pub(crate) fn load_module_files(
    items: &mut [lattice_ast::surface::Item],
    dir: &std::path::Path,
    out: &mut Vec<Diagnostic>,
) {
    use lattice_ast::surface::ItemKind;
    for item in items.iter_mut() {
        let ItemKind::Mod(m) = &mut item.kind else {
            continue;
        };
        if let Some(inner) = &mut m.items {
            load_module_files(inner, dir, out);
            continue;
        }
        let name = m.name.name.clone();
        let flat = dir.join(format!("{name}.lat"));
        let nested = dir.join(&name).join("mod.lat");
        let found: Vec<std::path::PathBuf> =
            [flat, nested].into_iter().filter(|p| p.is_file()).collect();
        match found.as_slice() {
            [] => out.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    m.span,
                    format!(
                        "`mod {name};` has no module file `{name}.lat` or `{name}/mod.lat` (§3.2)"
                    ),
                )
                .with_subcode("MODULE_FILE_NOT_FOUND"),
            ),
            [path] => match std::fs::read_to_string(path) {
                Err(e) => out.push(Diagnostic::new(
                    ErrorCode::Lex,
                    m.span,
                    format!("cannot read `{}`: {e}", path.display()),
                )
                .with_subcode("IO")),
                Ok(src) => {
                    let mut file = lattice_expand::parse_file(&src);
                    out.append(&mut file.diagnostics);
                    let child = path.parent().unwrap_or(std::path::Path::new("."));
                    load_module_files(&mut file.items, child, out);
                    m.items = Some(file.items);
                }
            },
            _ => out.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    m.span,
                    format!("`mod {name};` is ambiguous: both `{name}.lat` and `{name}/mod.lat` exist (§3.2)"),
                )
                .with_subcode("AMBIGUOUS_MODULE_FILE"),
            ),
        }
    }
}

fn tactic_for(kind: ObligationKind) -> Tactic {
    match kind {
        ObligationKind::Index => Tactic::Arr,
        // A shift's obligation is `amount < bit width`: a linear inequality over
        // the shift amount. Sending it to the bit-vector tactic rejected every
        // shift — including `a << 3` — as "outside the generated fragment".
        _ => Tactic::Lia,
    }
}

fn reject_diagnostic(req: &ObligationRequest, r: Reject) -> Diagnostic {
    let mut d = Diagnostic::new(error_code(r.code), req.span, r.message).with_subcode(r.sub);
    d.goal = Some(req.goal.statement.clone());
    d.counterexample = r.counterexample.map(|c| c.ce_field());
    d.residual = r.residual;
    d
}

/// An obligation that is not local, refused with the place to split it (D-72).
///
/// The message has to be applicable, not just correct: it says which function,
/// which construct the obligation sits in, how far past the budget it is, and
/// which surface feature makes a fact local — a contract (`requires`/`ensures`)
/// on a helper function, or an `invariant` on the loop. A proof that needs to
/// read a stretch of the program is a defect of the obligation, not a difficulty
/// of the program, so the diagnosis names the split rather than suggesting a
/// bigger budget.
fn nonlocal_diagnostic(req: &ObligationRequest, budget: usize) -> Diagnostic {
    let place = match req.scope {
        Some("loop") => "inside a loop or a reduction",
        _ => "in straight-line code",
    };
    let advice = match req.scope {
        Some("loop") => format!(
            "state the fact the loop keeps as its `invariant`, and let the loop body prove only \
             one step of it; `{}` then has a local obligation per iteration instead of one \
             obligation over the whole run",
            req.function
        ),
        _ => format!(
            "split `{}` at the point where the two values are compared and give the helper an \
             `ensures` (or `requires`) that states the relation — a contract is what makes the \
             fact local to the caller",
            req.function
        ),
    };
    Diagnostic::new(
        ErrorCode::Proof,
        req.span,
        format!(
            "obligation `{}` is not local: it was built over {} facts, the declared budget \
             (`[solver] local_context`) is {budget}, and it sits {place}. A proof over a \
             neighbourhood this size cannot be checked cheaply, so the obligation is refused \
             instead of searched — {advice} (DEVIATIONS D-72)",
            req.tag, req.facts
        ),
    )
    .with_subcode("NONLOCAL")
}

/// Turn a solver's `&'static str` code into the enum, defaulting to `E4002`
/// because a rejection with an unknown label is still a failed proof.
fn error_code(code: &str) -> ErrorCode {
    use ErrorCode::*;
    match code {
        "E1001" => Lex,
        "E1002" => Parse,
        "E1003" => Macro,
        "E1004" => Name,
        "E1005" => Cfg,
        "E1006" => Package,
        "E2001" => Type,
        "E2002" => NotCopy,
        "E2003" => NotPodCabi,
        "E2004" => Exhaustive,
        "E2005" => NotSend,
        "E2006" => NotSync,
        "E2007" => MutBorrow,
        "E2008" => Derive,
        "E3001" => DoubleConsume,
        "E3002" => Borrow,
        "E3003" => Leak,
        "E3004" => SecretLeak,
        "E3005" => Capability,
        "E3006" => LockOrder,
        "E3007" => Concurrency,
        "E4001" => Contract,
        "E4003" => Assert,
        "E4004" => Bounds,
        "E4005" => Termination,
        "E4006" => Separation,
        "E4007" => Cost,
        "E4008" => CostUnderivable,
        "E5001" => RawEscape,
        "E5002" => FfiBoundary,
        "E5003" => HeaderMismatch,
        "E5004" => Shim,
        "E5005" => Backend,
        "E5006" => Erasure,
        "E6001" => ChorLocality,
        "E6002" => ChorKoc,
        "E6003" => ChorShape,
        "E6004" => DiffTarget,
        "E7001" => DeadDecl,
        "E7002" => UselessValue,
        "E7003" => Hollow,
        "E7004" => VacuousWrapper,
        "E7005" => ExternInApp,
        "E7006" => Clone,
        "E7007" => SchemaCoupling,
        "E7008" => LossyError,
        "E7009" => PrimitiveObsession,
        "E7010" => UnreachableArm,
        "E7012" => Disconnected,
        "E7013" => TrapSite,
        "E7014" => TypeForm,
        "E8001" => Bundle,
        "E8002" => RuntimeCap,
        "E8003" => LatrTooOld,
        "E8004" => Lock,
        "E8005" => Vendor,
        "E8006" => Fetch,
        _ => Proof,
    }
}

/// Sort into §15.1.1 precedence: `E1 → E5(bind) → E2 → E3 → E4 → E6 → E7 →
/// E5(backend) → E8`, numeric inside a class, then position.
///
/// `ErrorCode::precedence` already encodes the class order; E5 is split here
/// because a header mismatch (`E5003`) is a bind-preflight finding while a
/// missing toolchain (`E5005`) is a backend one, and the spec orders them apart.
/// Order diagnostics by precedence class, code, position and message, and
/// collapse exact repeats.
///
/// Two stages can legitimately discover the same fact (a declaration-site
/// check and the instantiated body of the item it generated). Reporting it
/// twice is noise, and a caller counting diagnostics would double-count a
/// single defect. Only an identical code, subcode, file, span and message is
/// dropped — two different findings at one position are both kept.
pub fn order(diags: &mut Vec<Diagnostic>) {
    diags.sort_by(|a, b| {
        let ka = class(a.code);
        let kb = class(b.code);
        ka.cmp(&kb)
            .then(a.code.code().cmp(b.code.code()))
            .then(a.span.start.cmp(&b.span.start))
            .then(a.message.cmp(&b.message))
            .then(a.subcode.cmp(&b.subcode))
    });
    diags.dedup_by(|a, b| {
        a.code == b.code
            && a.subcode == b.subcode
            && a.file == b.file
            && a.span == b.span
            && a.message == b.message
    });
}

fn class(code: ErrorCode) -> u8 {
    match code.code() {
        c if c.starts_with("E1") => 0,
        "E5005" | "E5006" | "E5004" => 7,
        c if c.starts_with("E5") => 1,
        c if c.starts_with("E2") => 2,
        c if c.starts_with("E3") => 3,
        c if c.starts_with("E4") => 4,
        c if c.starts_with("E6") => 5,
        c if c.starts_with("E7") => 6,
        _ => 8,
    }
}

/// A diagnostic whose span is a source position, for tool-level failures.
pub fn tool_diagnostic(code: ErrorCode, sub: &'static str, msg: impl Into<String>) -> Diagnostic {
    Diagnostic::new(code, Span::dummy(), msg).with_subcode(sub)
}

/// A source test and its explicit semantic §16 suite assignments.
/// Plain `#[test]` has no numbered assignment and therefore runs in `all`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestCase {
    pub name: String,
    pub suites: Vec<usize>,
    /// The test answers `bool`, so a second executor can report the same verdict
    /// rather than merely "did not trap".
    pub returns_bool: bool,
}

/// Tests in source order (attributes are visible on the expanded items).
pub fn test_cases(a: &Analyzed) -> Vec<TestCase> {
    use lattice_ast::surface::{AttrArg, AttrValue};
    let Some(ex) = &a.expansion else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for item in &ex.items {
        if let lattice_ast::surface::ItemKind::Fn(f) = &item.kind {
            let mut suites = Vec::new();
            let mut is_test = false;
            for attr in &item.attrs {
                if attr.name() != "test" {
                    continue;
                }
                is_test = true;
                let lattice_ast::surface::Attr::Plain { args, .. } = attr else {
                    continue;
                };
                for arg in args {
                    let value = match arg {
                        AttrArg::Lit(AttrValue::Int(value)) => Some(*value),
                        AttrArg::NameValue(id, AttrValue::Int(value)) if id.name == "suite" => {
                            Some(*value)
                        }
                        _ => None,
                    };
                    if let Some(value) = value.and_then(|v| usize::try_from(v).ok()) {
                        if (1..=33).contains(&value) && !suites.contains(&value) {
                            suites.push(value);
                        }
                    }
                }
            }
            if is_test {
                let returns_bool = f.ret.as_ref().is_some_and(|ret| {
                    matches!(ret.components.as_slice(),
                        [component] if matches!(&component.ty.kind,
                            lattice_ast::surface::TypeKind::Path { path, args }
                                if args.is_empty()
                                    && path.segments.len() == 1
                                    && path.segments[0].name == "bool"))
                });
                out.push(TestCase {
                    name: f.name.name.clone(),
                    suites,
                    returns_bool,
                });
            }
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    const OK: &str = "pub fn add(a: u64, b: u64) -> u64\n  requires a + b <= u64::MAX\n  eff() cost(time <= 4, work <= 4, mem = 0) { a + b }\n";

    #[test]
    fn a_clean_program_has_no_diagnostics_and_one_core_function() {
        let a = analyze("t.lat", OK, &Options::default());
        assert!(a.diagnostics.is_empty(), "{:?}", messages(&a));
        assert_eq!(a.function_names(), vec!["add"]);
    }

    #[test]
    fn overflow_is_certified_or_marked_as_a_trap() {
        let unproved = analyze(
            "t.lat",
            "pub fn f(a: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { a + 1 }",
            &Options::default(),
        );
        assert!(unproved.diagnostics.is_empty(), "{:?}", messages(&unproved));
        let instruction = unproved.core.functions[0].regions[0]
            .instrs
            .iter()
            .find(|instruction| matches!(instruction.op, Op::Arith { .. }))
            .expect("arithmetic instruction");
        assert!(instruction.trap);
        assert!(instruction.cert.is_none());
        assert_eq!(
            unproved.core.functions[0].hash,
            lattice_ast::hash::canonical_fn(&unproved.core.functions[0])
        );

        let proved = analyze(
            "t.lat",
            "pub fn f(a: u64) -> u64 requires a < 10 eff() cost(time <= 2, work <= 2, mem = 0) { a + 1 }",
            &Options::default(),
        );
        assert!(proved.diagnostics.is_empty(), "{:?}", messages(&proved));
        let instruction = proved.core.functions[0].regions[0]
            .instrs
            .iter()
            .find(|instruction| matches!(instruction.op, Op::Arith { .. }))
            .expect("arithmetic instruction");
        assert!(!instruction.trap);
        assert!(instruction.cert.is_some());
    }

    #[test]
    fn overflow_budget_exhaustion_still_rejects() {
        let opts = Options {
            budget_steps: 0,
            ..Options::default()
        };
        // A relational fact is outside the box fragment, so this goal really does
        // need the search: exhausting the budget is then a diagnostic, never a
        // silent trap. (`a + 1` alone is decided by the box fragment, which needs
        // no budget at all — see the test below.)
        let analyzed = analyze(
            "t.lat",
            "pub fn f(a: u64, b: u64) -> u64\n  requires b >= a\n  requires b < 10\n  eff() cost(time <= 4, work <= 4, mem = 0) { a + 1 }",
            &opts,
        );
        assert!(analyzed.failed());
        assert!(
            analyzed.diagnostics.iter().any(|diagnostic| {
                diagnostic.code.code() == "E4002" && diagnostic.subcode == Some("SOLVER_BUDGET")
            }),
            "{:?}",
            messages(&analyzed)
        );
    }

    #[test]
    fn a_box_goal_is_decided_without_a_search_budget() {
        // The bound fragment is a decision procedure with a certificate, not a
        // search: it must not be reported as a budget exhaustion, and it must not
        // turn a provable operation into a trap.
        let opts = Options {
            budget_steps: 0,
            ..Options::default()
        };
        let analyzed = analyze(
            "t.lat",
            "pub fn f(a: u64) -> u64 requires a < 10 eff() cost(time <= 2, work <= 2, mem = 0) { a + 1 }",
            &opts,
        );
        assert!(analyzed.diagnostics.is_empty(), "{:?}", messages(&analyzed));
        let instruction = analyzed.core.functions[0].regions[0]
            .instrs
            .iter()
            .find(|instruction| matches!(instruction.op, Op::Arith { .. }))
            .expect("arithmetic instruction");
        assert!(!instruction.trap);
        assert!(instruction.cert.is_some());
    }

    #[test]
    fn a_parse_error_stops_before_lowering() {
        let a = analyze("t.lat", "fn f( {", &Options::default());
        assert!(a.failed());
        assert!(a.expansion.is_none());
        assert_eq!(a.diagnostics[0].code, ErrorCode::Parse);
    }

    #[test]
    fn diagnostics_are_ordered_by_precedence_then_position() {
        let mut d = vec![
            Diagnostic::new(ErrorCode::Proof, Span::new(5, 6), "b"),
            Diagnostic::new(ErrorCode::Backend, Span::new(1, 2), "c"),
            Diagnostic::new(ErrorCode::Type, Span::new(9, 10), "a"),
            Diagnostic::new(ErrorCode::Type, Span::new(3, 4), "a"),
        ];
        order(&mut d);
        let codes: Vec<_> = d.iter().map(|x| x.code.code()).collect();
        assert_eq!(codes, vec!["E2001", "E2001", "E4002", "E5005"]);
        assert_eq!(d[0].span.start, 3);
    }

    #[test]
    fn test_attributes_are_discovered() {
        let src = "#[test]\nfn t_one() eff() cost(time <= 2, work <= 2, mem = 0) { }\n";
        let a = analyze("t.lat", src, &Options::default());
        let cases = test_cases(&a);
        assert_eq!(cases.len(), 1);
        assert_eq!(cases[0].name, "t_one");
        assert!(cases[0].suites.is_empty());
    }

    fn messages(a: &Analyzed) -> Vec<String> {
        a.diagnostics
            .iter()
            .map(|d| format!("{} {}", d.code.code(), d.message))
            .collect()
    }
}
