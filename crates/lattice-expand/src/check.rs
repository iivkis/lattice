//! The expansion driver: one deterministic pass from parsed items to Core IR,
//! certificates and policy findings (SPEC §3.3).
//!
//! The order is fixed and each stage is a pure function of the previous one:
//!
//! 1. `#[cfg]` elision (`E1005`),
//! 2. sandboxed macro expansion (`E1003`),
//! 3. item collection and visibility (`E1004`),
//! 4. const/type evaluation and predicate certificates (`E4004`),
//! 5. bind blocks and their C-ABI boundary certificates (`E5002`),
//! 6. capture analysis (`E3001`),
//! 7. effect inference and attachment (`E3002`),
//! 8. Surface → Core lowering,
//! 9. policy gates (`E7001`–`E7012`).
//!
//! Soundness stages never *repair* a program: a stage either produces a
//! certificate that `lattice-core` re-checks, or it emits a diagnostic.

use crate::bind::{self, BindTable, Preflight};
use crate::capture;
use crate::cfg::{self, TargetFacts};
use crate::derive;
use crate::effects;
use crate::gates::{self, CrateShape};
use crate::lower::{self, Lowered};
use crate::macros::MacroTable;
use crate::name::{self, ModuleTree};
use crate::types::TypeTable;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::PackageKind;
use lattice_ast::surface::{FnDecl, Item, ItemKind, Pattern};
use lattice_ast::Span;
use lattice_core::{EffectCert, FfiBoundaryCert};
use std::collections::BTreeMap;

/// Knobs the CLI may set. `lat.toml` supplies the crate shape (§1.2); nothing
/// here can relax a soundness check.
#[derive(Clone, Debug)]
pub struct ExpandConfig {
    pub shape: CrateShape,
    pub facts: TargetFacts,
    /// Header search path for the C preflight (`-I`).
    pub include_dirs: Vec<String>,
    /// Run the `clang -fsyntax-only` preflight (off for `lat check` in a
    /// toolchain-less build; `lat build` always runs it).
    pub preflight: bool,
    /// Emit policy findings (`lat check` does; `lat lower` may skip them).
    pub policy: bool,
    /// Features enabled for `#[cfg(feature = "…")]`.
    pub features: Vec<String>,
}

impl Default for ExpandConfig {
    fn default() -> Self {
        ExpandConfig {
            shape: CrateShape::default(),
            facts: TargetFacts::linux_x86_64(),
            include_dirs: Vec::new(),
            preflight: false,
            policy: true,
            features: Vec::new(),
        }
    }
}

/// Everything one module produces.
#[derive(Clone, Debug, Default)]
pub struct Expansion {
    pub items: Vec<Item>,
    pub tree: ModuleTree,
    pub types: TypeTable,
    pub macro_table: MacroTable,
    pub binds: BindTable,
    /// Declared-or-inferred effect set per function.
    pub effects: BTreeMap<String, Vec<String>>,
    pub effect_certs: Vec<(String, EffectCert)>,
    pub bind_certs: Vec<(String, FfiBoundaryCert)>,
    pub preflight: Vec<Preflight>,
    pub lowered: Lowered,
    pub diagnostics: Vec<Diagnostic>,
    pub policy: Vec<Diagnostic>,
    /// Functions elided by `#[cfg]`.
    pub cfg_elided: usize,
    /// Items kept because `#[cfg]` was true (or absent).
    pub cfg_kept: usize,
}

impl Expansion {
    pub fn has_errors(&self) -> bool {
        !self.diagnostics.is_empty()
    }

    /// All diagnostics, soundness errors first (§15.1.1 precedence).
    pub fn all_diagnostics(&mut self) -> Vec<Diagnostic> {
        let mut all = self.diagnostics.clone();
        all.append(&mut self.policy.clone());
        all.sort_by(|a, b| {
            a.code
                .precedence()
                .cmp(&b.code.precedence())
                .then(a.span.start.cmp(&b.span.start))
                .then(a.message.cmp(&b.message))
        });
        // Wrapper and call-site lowering can both validate the same derived
        // operation.  Keep one diagnostic for an identical derive failure,
        // while retaining distinct fields, spans, and subcodes.
        let mut seen = Vec::new();
        all.retain(|diagnostic| {
            if diagnostic.code != ErrorCode::Derive {
                return true;
            }
            let key = (
                diagnostic.subcode,
                diagnostic.file,
                diagnostic.span.start,
                diagnostic.span.end,
                diagnostic.message.clone(),
            );
            if seen.contains(&key) {
                false
            } else {
                seen.push(key);
                true
            }
        });
        all
    }
}

/// Expand and lower one module.
pub fn expand_module(items: &[Item], config: &ExpandConfig) -> Expansion {
    let mut ex = Expansion::default();

    // 1. `#[cfg]` elision.
    let mut facts = config.facts.clone();
    for f in &config.features {
        facts.set_feature(f, true);
    }
    let mut kept = Vec::new();
    for item in items {
        match cfg::item_enabled(&item.attrs, &facts) {
            Ok(Some(false)) => ex.cfg_elided += 1,
            Ok(_) => {
                ex.cfg_kept += 1;
                kept.push(item.clone());
            }
            Err(d) => {
                ex.diagnostics.push(d);
                kept.push(item.clone());
            }
        }
    }

    // The items as the programmer wrote them, before `#[derive]` synthesis.
    let user_items = kept.clone();

    // 1b. `#[derive]` synthesis (§12.2): generated impls are ordinary items.
    let kept = derive::expand_derives(&kept, &mut ex.diagnostics);

    // 2. Macro expansion (bounded, hygienic).
    let (macro_table, macro_diags) = MacroTable::collect(&kept);
    ex.diagnostics.extend(macro_diags);
    let mut expanded = macro_table.expand_items(&kept, &mut ex.diagnostics);
    // Expression-level invocations are expanded where they are lowered.
    expanded.retain(|i| !matches!(&i.kind, ItemKind::Macro(_) | ItemKind::Syntax(_)));

    // 3. Items, modules and visibility.
    let mut name_diags = Vec::new();
    let tree = name::collect(&expanded, &[], &mut name_diags);
    name::check_coherence(&tree, &mut name_diags);
    name::check_glob_imports(&tree, &mut name_diags);
    ex.diagnostics.append(&mut name_diags);

    // 4. Types, predicates and layout.
    let types = TypeTable::build(&expanded);
    derive::validate_derived_items(&user_items, &types, &mut ex.diagnostics);
    copy_clone_overlap(&user_items, &types, &mut ex.diagnostics);

    // 5. Binds. Binds live inside modules as often as at the top of a file
    // (`§14.10`'s `mod sql { extern "C" … }` is the canonical FFI program), so
    // the block list is built from the flattened items — otherwise a bind inside
    // a module is never certified and the preflight never sees it (D-08).
    let mut flat: Vec<(Vec<String>, Item)> = Vec::new();
    flatten_items(&expanded, &mut Vec::new(), &mut flat);
    let flat_items: Vec<Item> = flat.iter().map(|(_, item)| item.clone()).collect();

    // §7.2 makes the C header the ground truth, so the preflight runs *before*
    // the certificates are built and the certificate is marked from its answer,
    // not from the request to run it (D-08). A header that disagrees
    // with the declared prototypes is `E5003/HEADER_MISMATCH` carrying clang's
    // own words; "no clang" and "no such header here" are not rejections — they
    // reach the caller as `Unavailable`/`NoHeader`, which `lat check|build|run|
    // test` answer with exit 3 (unchecked), the same way `conformance` answers
    // for a missing native side.
    let mut bind_diags = Vec::new();
    let blocks = bind::collect_blocks(&flat_items, &types, &mut bind_diags);
    for block in &blocks {
        let answer = if config.preflight && block.header.as_deref() != Some("none") {
            let result = bind::preflight(block, &types, &config.include_dirs);
            if let bind::Preflight::Failed { output } = &result {
                bind_diags.push(
                    Diagnostic::new(
                        ErrorCode::HeaderMismatch,
                        block.span,
                        format!(
                            "`clang -fsyntax-only` rejected the prototypes declared for bind block `{}`: {}",
                            block.lib,
                            bind::first_error_line(output)
                        ),
                    )
                    .with_subcode("HEADER_MISMATCH"),
                );
            }
            let status = bind::HeaderCheck::of(&result);
            ex.preflight.push(result);
            status
        } else {
            // `header = "none"` declares no ground truth to compare against, so
            // the certificate keeps the TCB's "never validated" refusal.
            bind::HeaderCheck::NotRequested
        };
        let certs = block.certificates(&types, &answer, &mut bind_diags);
        ex.bind_certs.extend(certs);
    }
    ex.diagnostics.append(&mut bind_diags);
    ex.binds = BindTable::collect(&expanded, &types, &mut Vec::new());

    // 6./7. Effects, then lowering (which performs capture analysis).
    let callees = effects::callee_effects(&expanded);
    let bind_effs = effects::bind_effects(&expanded);
    let mut lowered = Lowered::default();
    for (module, item) in &flat {
        let ItemKind::Fn(decl) = &item.kind else {
            continue;
        };
        let entry = tree
            .find(module, &decl.name.name)
            .cloned()
            .unwrap_or_else(|| synth_entry(decl));
        let reachable = effects::reachable_caps(decl);
        let inferred = effects::infer_effects(decl, &callees, &bind_effs);
        let must = effects::must_declare(&entry, decl);
        match effects::check_fn_effects(decl, &inferred, &reachable, None, must, decl.span) {
            Ok(Some(cert)) => {
                ex.effects.insert(
                    decl.name.name.clone(),
                    cert.declared.caps.iter().cloned().collect(),
                );
                ex.effect_certs.push((decl.name.name.clone(), cert));
            }
            Ok(None) => {}
            Err(d) => {
                ex.diagnostics.push(d);
                ex.effects.insert(
                    decl.name.name.clone(),
                    inferred.caps.iter().cloned().collect(),
                );
            }
        }
    }
    for (module, item) in &flat {
        match &item.kind {
            ItemKind::Fn(decl) => {
                let name = if module.is_empty() {
                    decl.name.name.clone()
                } else {
                    format!("{}::{}", module.join("::"), decl.name.name)
                };
                lower_one(decl, &name, None, None, module, &types, &mut lowered);
            }
            ItemKind::Impl(imp) => {
                // A method is called as `Type::name` (`lower_method`), so it is
                // lowered under that qualified name (D-45).
                let owner = lattice_expand_head(&imp.self_ty);
                // `impl Trait[Arg] for T` may repeat a method name per `Arg`
                // (`From[E]`), so the symbol carries the argument head.
                let arg = imp
                    .trait_ref
                    .as_ref()
                    .and_then(|(_, args, _)| args.first())
                    .and_then(|a| match a {
                        lattice_ast::surface::TypeArg::Type(t) => Some(lattice_expand_head(t)),
                        _ => None,
                    });
                for it in &imp.items {
                    if let lattice_ast::surface::ImplItem::Fn(decl) = it {
                        let qualified = match &arg {
                            Some(a) => lower::method_symbol(&owner, &decl.name.name, Some(a)),
                            None => format!("{owner}::{}", decl.name.name),
                        };
                        let qualified = if module.is_empty() {
                            qualified
                        } else {
                            format!("{}::{qualified}", module.join("::"))
                        };
                        lower_one(
                            decl,
                            &qualified,
                            Some(&imp.self_ty),
                            Some(&imp.generics),
                            module,
                            &types,
                            &mut lowered,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    ex.diagnostics.append(&mut lowered.diags);

    // 9. Policy.
    if config.policy {
        ex.policy = gates::run(&expanded, &tree, &types, &config.shape);
        if config
            .shape
            .enables(lattice_ast::diag::ErrorCode::UselessValue)
        {
            for (span, ty) in &lowered.par_discards {
                ex.policy.push(
                    Diagnostic::new(
                        lattice_ast::diag::ErrorCode::UselessValue,
                        *span,
                        format!(
                            "`par` in statement position discards a non-`()` result of type `{ty}`"
                        ),
                    )
                    .with_subcode("USELESS_VALUE"),
                );
            }
        }
        ex.policy.sort_by(|a, b| {
            a.code
                .precedence()
                .cmp(&b.code.precedence())
                .then(a.span.start.cmp(&b.span.start))
                .then(a.message.cmp(&b.message))
        });
    }
    ex.lowered = lowered;
    ex.items = expanded;
    ex.tree = tree;
    ex.types = types;
    ex.macro_table = macro_table;
    ex
}

/// Flatten nested modules into `(module path, item)` pairs so that effects and
/// lowering see the whole crate, not only the root module.
fn flatten_items(items: &[Item], module: &mut Vec<String>, out: &mut Vec<(Vec<String>, Item)>) {
    for item in items {
        if let ItemKind::Mod(m) = &item.kind {
            if let Some(inner) = &m.items {
                module.push(m.name.name.clone());
                flatten_items(inner, module, out);
                module.pop();
            }
            continue;
        }
        out.push((module.clone(), item.clone()));
    }
}

fn synth_entry(decl: &FnDecl) -> name::ItemEntry {
    name::ItemEntry {
        module: Vec::new(),
        name: decl.name.name.clone(),
        vis: lattice_ast::surface::Vis::Private,
        class: name::ItemClass::Fn,
        span: decl.span,
        is_export: false,
    }
}

/// The head name of an impl's self type, as method calls spell it.
/// §3.2: a `Copy` type MUST NOT have a manual `Clone` impl; `Clone` for it is
/// compiler-provided. Only the programmer's own impls are checked (derived ones
/// are generated, not written).
fn copy_clone_overlap(items: &[Item], types: &TypeTable, out: &mut Vec<Diagnostic>) {
    for item in items {
        let ItemKind::Impl(imp) = &item.kind else {
            continue;
        };
        let Some((path, _, _)) = &imp.trait_ref else {
            continue;
        };
        if path.segments.last().map(|s| s.name.as_str()) != Some("Clone") {
            continue;
        }
        if types.holds(&imp.self_ty, "Copy") {
            out.push(
                Diagnostic::new(
                    lattice_ast::diag::ErrorCode::Name,
                    imp.span,
                    format!(
                        "`{}` is Copy and must not implement Clone manually: Clone is compiler-provided (SPEC §3.2)",
                        lattice_expand_head(&imp.self_ty)
                    ),
                )
                .with_subcode("COPY_CLONE_OVERLAP"),
            );
        }
    }
}

fn lattice_expand_head(ty: &lattice_ast::surface::Type) -> String {
    crate::types::head_name(ty)
}

fn lower_one(
    decl: &FnDecl,
    name: &str,
    self_ty: Option<&lattice_ast::surface::Type>,
    impl_generics: Option<&lattice_ast::surface::Generics>,
    module: &[String],
    types: &TypeTable,
    out: &mut Lowered,
) {
    let kind = if decl.is_stream {
        lattice_ast::core::FnKind::Stream
    } else if decl.chor.is_some() {
        lattice_ast::core::FnKind::Chor
    } else {
        lattice_ast::core::FnKind::Sync
    };
    let mut lowerer = lower::Lowerer::new(types, module.to_vec(), name.to_string());
    if let Some(t) = self_ty {
        lowerer.set_self_ty(t.clone());
    }
    if let Some(g) = impl_generics {
        lowerer.set_impl_generics(g);
    }
    let f = lowerer.lower_fn(decl, kind);
    if let Some(f) = f {
        out.funcs.push(f);
    }
    out.diags.extend(lowerer.take_diags());
    out.reqs.extend(lowerer.take_requests());
    out.captures.extend(lowerer.take_captures());
    out.contract_skips.extend(lowerer.take_contract_skips());
    out.par_discards.extend(lowerer.take_par_discards());
}

/// Capture analysis entry point used by the tests and by `lat check`'s
/// `--show-captures` mode: analyse one closure body.
pub fn captures_of(patterns: &[Pattern], body: &lattice_ast::surface::Block) -> Vec<String> {
    let outer: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let body_expr = lattice_ast::surface::Expr::new(
        lattice_ast::surface::ExprKind::Block(body.clone()),
        body.span,
    );
    capture::analyse(patterns, &body_expr, &outer, false).free
}

/// Friendly accessor used by the CLI to report a `Span` in context.
pub fn explain(d: &Diagnostic) -> String {
    let mut s = format!("[{}]: {}", d.label(), d.message);
    if let Some(g) = &d.goal {
        s.push_str(&format!("\n  goal: {g}"));
    }
    if let Some(ce) = &d.counterexample {
        s.push_str(&format!("\n  CE: {ce}"));
    }
    s
}

/// Crate shape from a manifest, with `core`/`std` layering flags derived from
/// the package name (`§1.2`, `§8`).
pub fn shape_for(manifest: &lattice_ast::manifest::Manifest) -> CrateShape {
    let core_like = matches!(
        manifest.name.as_str(),
        "lattice-core" | "lattice-ast" | "lattice-hash"
    );
    let std_facade = manifest.name == "lattice-std";
    CrateShape {
        kind: manifest.kind,
        role: manifest.role,
        profile: manifest.profile,
        layer_is_core: core_like,
        layer_is_std_facade: std_facade,
    }
}

/// True when the crate is a binary (whose `main` is a policy root).
pub fn is_bin(shape: &CrateShape) -> bool {
    shape.kind == PackageKind::Bin
}

/// Span of the first error, if any (the CLI reports one CEGSS line per error).
pub fn first_error_span(diags: &[Diagnostic]) -> Option<Span> {
    diags.first().map(|d| d.span)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::lower::ObligationKind;
    use crate::parse_file;

    fn run(src: &str) -> Expansion {
        let f = parse_file(src);
        assert!(
            f.diagnostics.is_empty(),
            "{:?}",
            f.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        expand_module(
            &f.items,
            &ExpandConfig {
                policy: false,
                ..ExpandConfig::default()
            },
        )
    }

    #[test]
    fn a_literal_divisor_needs_no_obligation_but_a_zero_literal_does() {
        // `x / 2` is decided at lowering; `x / 0` is statically false and must
        // carry an unsatisfiable goal rather than silently pass.
        let ok =
            run("pub fn half(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x / 2 }\n");
        assert!(
            !ok.lowered
                .reqs
                .iter()
                .any(|r| r.kind == ObligationKind::DivZero),
            "a literal divisor is not an obligation"
        );
        let bad =
            run("pub fn boom(x: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x / 0 }\n");
        let dz: Vec<_> = bad
            .lowered
            .reqs
            .iter()
            .filter(|r| r.kind == ObligationKind::DivZero)
            .collect();
        assert_eq!(dz.len(), 1, "one div-zero obligation");
        assert!(
            dz[0].goal.statement.contains("non-zero divisor"),
            "{}",
            dz[0].goal.statement
        );
    }

    #[test]
    fn an_unsigned_divisor_gets_a_non_zero_goal() {
        let ex = run("pub fn ratio(x: u64, d: u64) -> u64 eff() cost(time <= 2, work <= 2, mem = 0) { x / d }\n");
        let dz = ex
            .lowered
            .reqs
            .iter()
            .find(|r| r.kind == ObligationKind::DivZero)
            .expect("a runtime divisor is an obligation");
        // `d >= 1`, not the vacuous `d >= -1`: the goal has to mean "non-zero".
        let stmt = &dz.goal.statement;
        assert!(stmt.contains("non-zero"), "{stmt}");
    }

    #[test]
    fn cfg_false_items_are_elided() {
        let src = r#"
fn main() { }
#[cfg(os = "wasm")]
fn wasm_only() -> u32 { 1 }
"#;
        let ex = run(src);
        assert_eq!(ex.cfg_elided, 1);
        assert!(ex
            .items
            .iter()
            .all(|i| !matches!(&i.kind, ItemKind::Fn(f) if f.name.name == "wasm_only")));
    }

    #[test]
    fn unknown_cfg_fact_is_rejected() {
        let src = r#"
#[cfg(favourite_colour = "blue")]
fn odd() { }
fn main() { }
"#;
        let f = parse_file(src);
        assert!(f.diagnostics.is_empty());
        let ex = expand_module(&f.items, &ExpandConfig::default());
        assert!(
            ex.diagnostics
                .iter()
                .any(|d| d.subcode == Some("CFG_UNKNOWN_FACT")),
            "{:?}",
            ex.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn lowering_produces_core_functions_and_obligations() {
        let src = r#"
fn f(i: Fin[4]) -> u32 {
    i as u32
}
"#;
        let ex = run(src);
        assert_eq!(ex.lowered.funcs.len(), 1);
        assert!(!ex.lowered.reqs.is_empty(), "expected a cast obligation");
        assert!(
            ex.lowered
                .reqs
                .iter()
                .any(|r| r.kind == crate::lower::ObligationKind::Cast),
            "got {:?}",
            ex.lowered.reqs.iter().map(|r| r.kind).collect::<Vec<_>>()
        );
    }

    #[test]
    fn macro_expansion_runs_before_collection() {
        let src = r#"
macro idfn { ($name:ident) => { fn $name() -> u32 { 0 } }; }
idfn!(made);
fn main() { made(); }
"#;
        let ex = run(src);
        assert!(
            ex.items
                .iter()
                .any(|i| matches!(&i.kind, ItemKind::Fn(f) if f.name.name == "made")),
            "{:?}",
            ex.items
                .iter()
                .map(|i| match &i.kind {
                    ItemKind::Fn(f) => f.name.name.clone(),
                    _ => "?".into(),
                })
                .collect::<Vec<_>>()
        );
    }

    #[test]
    fn soundness_stage_never_repairs() {
        // An unexpanded invocation is a diagnostic, not a silent skip.
        let src = r#"
fn main() { missing!(); }
"#;
        let ex = run(src);
        assert!(ex
            .diagnostics
            .iter()
            .any(|d| d.code == lattice_ast::ErrorCode::Macro));
    }

    #[test]
    fn diagnostics_are_stably_ordered() {
        let src = r#"
#[cfg(nope = "x")]
fn a() { }
#[cfg(nope = "y")]
fn b() { }
fn main() { }
"#;
        let f = parse_file(src);
        let mut one = expand_module(&f.items, &ExpandConfig::default());
        let mut two = expand_module(&f.items, &ExpandConfig::default());
        let d1 = one.all_diagnostics();
        let d2 = two.all_diagnostics();
        assert_eq!(d1.len(), d2.len());
        for (a, b) in d1.iter().zip(d2.iter()) {
            assert_eq!(a.message, b.message);
        }
    }
}
