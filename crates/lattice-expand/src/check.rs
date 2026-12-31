//! The expansion driver: one deterministic pass from parsed items to Core IR,
//! certificates and policy findings (SPEC §3.3).
//!
//! The order is fixed and each stage is a pure function of the previous one:
//!
//! 0. linking — the `core`/`std` bodies the program names join it, and
//!    expansion re-runs until the set of named items stops growing
//!    (`stdlib_link`; a signature without a body is `E1004/STDLIB_UNLINKED`),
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
use crate::cfg::{self, TargetFacts};
use crate::derive;
use crate::effects;
use crate::gates::{self, CrateShape};
use crate::lower::{self, Lowered};
use crate::name::{self, ModuleTree};
use crate::surfaces::SurfaceTable;
use crate::types::TypeTable;
use crate::visibility;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    BinOp, CostBound, CostDim, Expr, ExprKind, FnDecl, Item, ItemKind, Lit, Param, ParamKind, UnOp,
};
use lattice_core::{EffectCert, FfiBoundaryCert};
use std::collections::{BTreeMap, BTreeSet};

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
    /// `[quality] type_budget`: the token budget of §8 `E7014/TYPE_BLOAT`
    /// (`docs/design/TYPES.md` §3 B). A budget, not a heuristic: it is declared in the
    /// manifest, printed in the message, and the patch the message carries is
    /// what brings the type under it.
    pub type_budget: usize,
    /// `[quality] providers = "strict"`: a root that transitively needs a
    /// kind it does not provide is refused at check (`E3005/UNPROVIDED`), and
    /// a provider trait's methods must declare `cost` (§4.7).
    pub providers_strict: bool,
    /// Module paths that came from packages (§1.3.9): each is a full path
    /// (`["h"]` at the root, `["a", "b"]` for one inside module `a`). Only these
    /// are held to "a package is its `pub` surface" — see `visibility.rs` and
    /// `DEVIATIONS.md` D-103 for why the general rule is not turned on here.
    pub externs: Vec<Vec<String>>,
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
            externs: Vec::new(),
            type_budget: crate::typeform::TYPE_BUDGET,
            providers_strict: false,
        }
    }
}

/// Everything one module produces.
#[derive(Clone, Debug, Default)]
pub struct Expansion {
    pub items: Vec<Item>,
    pub tree: ModuleTree,
    pub types: TypeTable,
    pub macro_table: SurfaceTable,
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
/// The owned containers' `Free` impls, as source (§12.2; DEVIATIONS D-01.2).
///
/// A `Vec[T]` of elements the runtime cannot drop (`String`, `Vec` and `Copy`
/// have runtime kinds; a nominal type does not) is released by draining it and
/// freeing each element with `T::free`. That is a program, not a runtime entry
/// point, so it is written here in the language it belongs to and lowers like
/// any other item. `Copy` and `String`/`Vec` elements keep the runtime fast
/// path; only a nominal element reaches these helpers.
///
/// The drain uses `take_last` rather than `pop` on purpose: `pop` builds an
/// `Option[T]`, and an *uninstantiated* generic template that constructs an enum
/// is refused by the layout check (`E5006`) — which would make every program
/// that never needs drop glue fail.
fn drop_glue_items() -> Vec<Item> {
    // The parameter is on the *function*, not on an impl: a monomorphised
    // `impl[T: Free] Free for Vec[T]` keeps `T` in its body (the erasure stage
    // then has no layout for `Option[T]`), while a generic function is
    // substituted correctly — measured, and the reason this is a free function.
    // `#[allow_dead]`: the call sites are emitted by the lowering, not written
    // in the program, so reachability cannot see the edge. `take_last` keeps the
    // vector drain free of an `Option` (see the note below); the deque drains
    // through `pop_front`, whose `Option` is fine because an unused helper is
    // pruned before the layout check ever sees it.
    const SOURCE: &str = r#"
#[allow_dead]
pub fn __lat_drop_vec[T: Free](v: &mut Vec[T]) {
  while !v.is_empty() {
    let last = v.take_last();
    last.free();
  }
}

#[allow_dead]
pub fn __lat_drop_deque[T: Free](q: &mut VecDeque[T]) {
  while !q.is_empty() {
    match q.pop_front() {
      Some(x) => x.free(),
      None => {}
    }
  }
}
"#;
    lattice_parser::parse_program(0, SOURCE).program.items
}

/// Drop the injected container helpers that no function calls (D-01.2).
fn prune_unused_drop_helpers(funcs: &mut Vec<lattice_ast::core::CoreFn>) {
    use lattice_ast::core::{CallTarget, Op};
    let called: std::collections::BTreeSet<String> = funcs
        .iter()
        .flat_map(|function| function.regions.iter())
        .flat_map(|region| region.instrs.iter())
        .filter_map(|ins| match &ins.op {
            Op::Call {
                target: CallTarget::Builtin(name),
                ..
            } => Some(name.clone()),
            _ => None,
        })
        .collect();
    funcs.retain(|function| {
        !function.name.starts_with("__lat_drop_") || called.contains(&function.name)
    });
}

/// Expand and lower one module, linking the `core`/`std` bodies it names.
///
/// A standard declaration is a signature: a call to one type checks, gets a
/// cost and an effect set, and then names a function no executor has. So
/// expansion runs to a fixed point — each round splices in the bodies of the
/// standard keys the previous round consulted (`crate::stdlib_link`), which
/// brings the bodies they name in turn. A program that names no standard item
/// expands once, and a key is spliced at most once, so the loop terminates.
pub fn expand_module(items: &[Item], config: &ExpandConfig) -> Expansion {
    let mut items = items.to_vec();
    let mut linked: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut ex = expand_once(&items, config);
    loop {
        let wanted: std::collections::BTreeSet<String> = {
            let resolved = ex.types.resolved_standard.borrow();
            resolved.difference(&linked).cloned().collect()
        };
        if wanted.is_empty() {
            return ex;
        }
        // Marked before the splice: a key with no body to link is reported once
        // and never retried, `splice` says which ones those are.
        linked.extend(wanted.iter().cloned());
        let missing = crate::stdlib_link::splice(&mut items, &wanted);
        if !missing.is_empty() {
            ex.diagnostics.push(
                Diagnostic::new(
                    ErrorCode::Name,
                    lattice_ast::span::Span::dummy(),
                    format!(
                        "`{}` is declared in the standard signature table but has no body to \
                         link; a call to it would type check and then fail in every executor",
                        missing.join("`, `")
                    ),
                )
                .with_subcode("STDLIB_UNLINKED"),
            );
            return ex;
        }
        ex = expand_once(&items, config);
    }
}

fn expand_once(items: &[Item], config: &ExpandConfig) -> Expansion {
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
    let (macro_table, macro_diags) = SurfaceTable::collect(&kept);
    ex.diagnostics.extend(macro_diags);
    let mut expanded = macro_table.expand_items(&kept, &mut ex.diagnostics);
    // Expression-level invocations are expanded where they are lowered.
    expanded.retain(|i| !matches!(&i.kind, ItemKind::Surface(_)));

    // 2b. `type` aliases expand before anything looks at a type (§3 B
    // `docs/design/TYPES.md`): a name for a type is that type, so the name may not
    // reach the type table, the lowering or the content hash — that is what
    // makes "introducing a name does not change the program" checkable.
    crate::alias::expand(&mut expanded);

    // 2b'. `some`/`any` (`docs/design/TYPES.md` §A, D-118): a `some`
    // argument is a hidden type parameter, desugared here — after
    // aliases (its bound may name one) and before the type table,
    // the name tree and every gate — so the rest of the pipeline sees
    // the explicit generic it always understood. Positions without
    // semantics yet refuse here, once, with the landing step named.
    crate::someany::desugar(&mut expanded, &mut ex.diagnostics);

    // 3. Items, modules and visibility.
    let mut name_diags = Vec::new();
    let tree = name::collect(&expanded, &[], &mut name_diags);
    name::check_coherence(&tree, &mut name_diags);
    name::check_glob_imports(&tree, &mut name_diags);
    ex.diagnostics.append(&mut name_diags);

    // 3b. Element drop glue (§12.2, DEVIATIONS D-01.2). A container's element is
    // released by the element type's own `Free` impl, which lives in the
    // program — the runtime cannot call back into it — so the walk is a program
    // too: `__lat_drop_vec` is written here, in the language, and monomorphised
    // per element type. It joins the item list *after* the name tree is built:
    // it is support code, not an item the program declares, so module rules
    // about public items and anchors do not apply to it, and an unused helper is
    // pruned below rather than reported as dead code.
    expanded.extend(drop_glue_items());

    // 4. Types, predicates and layout.
    let types = TypeTable::build(&expanded);
    check_any_sets(&expanded, &types, &mut ex.diagnostics);
    derive::validate_derived_items(&user_items, &types, &mut ex.diagnostics);
    copy_clone_overlap(&user_items, &types, &mut ex.diagnostics);

    // 5. Binds. Binds live inside modules as often as at the top of a file
    // (`§14.10`'s `mod sql { extern "C" … }` is the canonical FFI program), so
    // the block list is built from the flattened items — otherwise a bind inside
    // a module is never certified and the preflight never sees it (D-08).
    let mut flat: Vec<(Vec<String>, Item)> = Vec::new();
    flatten_items(&expanded, &mut Vec::new(), &mut flat);

    // 4b. §1.3.1/§3.2: a package is its `pub` surface. This is the one part of
    // the visibility rule that is not ambiguous, so it is enforced (D-103 names
    // the part that is not: `pub` between `mod`s of one program needs a real
    // crate identity first).
    ex.diagnostics
        .extend(visibility::check(&flat, &tree, &config.externs));
    let flat_items: Vec<Item> = flat.iter().map(|(_, item)| item.clone()).collect();

    // 4c. `docs/design/AI.md` stage B: a declared `time`/`work` bound may not ignore an
    // input that bounds a loop. The claim is asymptotic, so a bound that does not
    // grow with the parameter is false for a large enough argument whatever the
    // unit of `time` is — the one case that needs no unit to decide (D-109).
    ex.diagnostics.extend(crate::cost::check_items(&flat_items));
    // §4.7: a trait method's declared cost is the contract boundary; an
    // impl's declared bound must fit inside it (`impl_cost_fits_trait`).
    let derived = derived_impl_pairs(&flat_items);
    impl_cost_fits_trait(&flat_items, &types, &derived, &mut ex.diagnostics);
    // §7.1: `unsafe` on a function. The parser accepts the keyword and the
    // checker used to ignore it, so the function was checked exactly like a
    // safe one while claiming the oracle's trust. Refuse until §7.1 has
    // semantics (D-87, DIRECTION §10.5). `is_unsafe` was previously unread.
    for item in &flat_items {
        if let ItemKind::Fn(f) = &item.kind {
            let is_unsafe = f.is_unsafe;
            if is_unsafe {
                ex.diagnostics.push(
                    Diagnostic::new(
                        ErrorCode::RawEscape,
                        f.span,
                        "`unsafe` on a function is §7.1 surface and this build has no \
                         semantics for it (D-87): the body would be checked as ordinary safe \
                         code, so the guarantee the keyword names would be claimed and not \
                         proved. Remove the keyword; safe code needs no oracle",
                    )
                    .with_subcode("RAW_ESCAPE"),
                );
            }
        }
    }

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
    let mut decls_by_name: std::collections::BTreeMap<String, &FnDecl> =
        std::collections::BTreeMap::new();
    for (_module, item) in &flat {
        if let ItemKind::Fn(d) = &item.kind {
            decls_by_name.insert(d.name.name.clone(), d);
        }
    }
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
        // `provides` is the *root's* way to name what serves a kind: the kinds it
        // provides count as reachable for that function, which is what lets a
        // root declare `eff(k)` without a `&Cap[k]` — and `check_provides` (below)
        // makes the clause pay for that by refusing any reach that bypasses the
        // provider trait (`docs/design/TESTABILITY.md` §2a).
        let mut reachable = effects::reachable_caps(decl);
        let provided = item.has_attr("test") || item.has_attr("export") || decl.name.name == "main";
        reachable.caps.extend(effects::provided_kinds(decl).caps);
        effects::check_provides(
            decl,
            &effects::ProvideContext {
                is_root: provided,
                types: &types,
                callees: &callees,
                binds: &bind_effs,
                strict: config.providers_strict,
                decls: &decls_by_name,
            },
            &mut ex.diagnostics,
        );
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
    // §2.2: a module constant's float literal must fit its format
    // (`E1001/FLOAT_LIT_RANGE`), and its integer literal its integer type
    // (`E1001/INT_LIT_RANGE`). Constants reach uses by symbol, so no
    // instruction ever carries the literal to the lowering sweep.
    for (_, item) in &flat {
        if let ItemKind::Const(c) = &item.kind {
            check_const_float_range(c, &mut ex.diagnostics);
            check_const_int_range(c, &mut ex.diagnostics);
        }
    }
    // D-104 phase 3: spawn targets are segmented entries too.
    let mut spawn_targets: BTreeSet<String> = BTreeSet::new();
    for (_, item) in &flat {
        match &item.kind {
            ItemKind::Fn(decl) => collect_spawn_targets(&decl.body, &mut spawn_targets),
            ItemKind::Impl(imp) => {
                for it in &imp.items {
                    if let lattice_ast::surface::ImplItem::Fn(decl) = it {
                        collect_spawn_targets(&decl.body, &mut spawn_targets);
                    }
                }
            }
            _ => {}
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
                lower_one(
                    decl,
                    &name,
                    None,
                    None,
                    module,
                    &types,
                    &macro_table,
                    item.has_attr("test") || item.has_attr("export") || decl.name.name == "main",
                    &spawn_targets,
                    &ex.binds,
                    &mut lowered,
                );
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
                            &macro_table,
                            false,
                            &spawn_targets,
                            &ex.binds,
                            &mut lowered,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    ex.diagnostics.append(&mut lowered.diags);
    // Declared-vs-inferred cost (D-01, AI.md stage B): a constant declared
    // `time`/`work` bound below the cheapest execution of the lowered body
    // (§4.7 weighted Core operations, calls substituted with inferred
    // minima) is false for every argument and is refused here.
    // COST-AUTO Phase B: derive worst-path bounds for dimensions left open
    // (or written `<= auto`), materialise them into `CoreFn.cost` before
    // hashing, and judge derived impl bounds against their traits.
    let (synth_diags, synth_bounds) = crate::cost::synthesize(
        &mut lowered.funcs,
        &flat,
        config.shape.kind == lattice_ast::manifest::PackageKind::Lib,
    );
    ex.diagnostics.extend(synth_diags);
    check_synthesized_impls(
        &flat_items,
        &types,
        config.providers_strict,
        &derived,
        &synth_bounds,
        &mut ex.diagnostics,
    );
    check_declared_against_derived(&flat_items, &synth_bounds, &mut ex.diagnostics);
    ex.diagnostics
        .extend(crate::cost::check_core(&lowered.funcs, &flat));

    // 9. Policy.
    if config.policy {
        ex.policy = gates::run(&expanded, &tree, &types, &config.shape);
        // `E7014` is judged on the items *as written*: `alias::expand` (step 2b)
        // has already replaced names by their expansions, and after that a
        // program that obeyed the rule would look like one that broke it.
        gates::check_type_form(
            &user_items,
            &config.shape,
            config.type_budget,
            &mut ex.policy,
        );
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
    // A drop helper nothing calls is not part of this program: `lat view` shows
    // the program and not its support code, and an uninstantiated template that
    // constructs an enum is refused by the layout check — an unused helper must
    // not be able to fail a program it never touches (D-01.2).
    prune_unused_drop_helpers(&mut lowered.funcs);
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
/// Closed existentials (D-118 §3A step 4): every `any T` in a signature
/// names the whole implementation set of `T` in this program. The set
/// must be closable — `T` declared here, every implementor declared
/// here, and at least one implementor — or the program refuses with
/// `OPEN_SET` (or an empty-set `TYPE_MISMATCH`) instead of silently
/// virtualising over a set it cannot enumerate.
fn check_any_sets(
    items: &[lattice_ast::surface::Item],
    types: &TypeTable,
    diags: &mut Vec<Diagnostic>,
) {
    use lattice_ast::surface::TypeArg;
    use lattice_ast::Span;

    fn collect(ty: &lattice_ast::Type, out: &mut BTreeMap<String, Span>) {
        match &ty.kind {
            lattice_ast::surface::TypeKind::Path { path, args } => {
                let head = path
                    .segments
                    .last()
                    .map(|seg| seg.name.clone())
                    .unwrap_or_default();
                if let Some(trait_name) = head.strip_prefix("__Any") {
                    if !trait_name.is_empty() {
                        out.entry(trait_name.to_string()).or_insert(ty.span);
                    }
                }
                for a in args {
                    if let TypeArg::Type(t) = a {
                        collect(t, out);
                    }
                }
            }
            lattice_ast::surface::TypeKind::Borrow { inner, .. }
            | lattice_ast::surface::TypeKind::Own(inner)
            | lattice_ast::surface::TypeKind::Slice(inner) => collect(inner, out),
            lattice_ast::surface::TypeKind::Tuple(ts) => {
                for t in ts {
                    collect(t, out);
                }
            }
            _ => {}
        }
    }

    fn sig_tys(f: &FnDecl, out: &mut BTreeMap<String, Span>) {
        for p in &f.params {
            if let Some(ty) = p.ty() {
                collect(ty, out);
            }
        }
        if let Some(ret) = &f.ret {
            for c in &ret.components {
                collect(&c.ty, out);
            }
        }
    }

    fn walk(items: &[lattice_ast::surface::Item], out: &mut BTreeMap<String, Span>) {
        for item in items {
            match &item.kind {
                lattice_ast::surface::ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        walk(inner, out);
                    }
                }
                lattice_ast::surface::ItemKind::Fn(f) => sig_tys(f, out),
                lattice_ast::surface::ItemKind::Impl(imp) => {
                    for it in &imp.items {
                        if let lattice_ast::surface::ImplItem::Fn(f) = it {
                            sig_tys(f, out);
                        }
                    }
                }
                _ => {}
            }
        }
    }

    let declared_locally = |name: &str| {
        types.structs.contains_key(name)
            || types.enums.contains_key(name)
            || types
                .qualified_structs
                .keys()
                .any(|k| k == name || k.ends_with(&format!("::{name}")))
            || types
                .qualified_enums
                .keys()
                .any(|k| k == name || k.ends_with(&format!("::{name}")))
    };

    let mut traits: BTreeMap<String, Span> = BTreeMap::new();
    walk(items, &mut traits);
    for (trait_name, span) in traits {
        if !types.trait_methods.contains_key(&trait_name) {
            diags.push(
                Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    format!(
                        "`{trait_name}` is not declared in this program, so the \
                         implementation set of `any {trait_name}` cannot be closed \
                         (D-118, `OPEN_SET`); declare the trait here, or name a concrete type"
                    ),
                )
                .with_subcode("OPEN_SET"),
            );
            continue;
        }
        let members = types.any_sets.get(&trait_name).cloned().unwrap_or_default();
        if members.is_empty() {
            diags.push(
                Diagnostic::new(
                    ErrorCode::Type,
                    span,
                    format!(
                        "`any {trait_name}` has an empty implementation set: no type \
                         in this program implements `{trait_name}` (D-118); implement \
                         it here, or name a concrete type"
                    ),
                )
                .with_subcode("TYPE_MISMATCH"),
            );
            continue;
        }
        for m in &members {
            if !declared_locally(m) {
                diags.push(
                    Diagnostic::new(
                        ErrorCode::Type,
                        span,
                        format!(
                            "`{m}` implements `{trait_name}` but is not declared in \
                             this program — it enters through `bind`, so the \
                             `any {trait_name}` set is open (D-118, `OPEN_SET`); \
                             keep every implementor of `{trait_name}` in the program"
                        ),
                    )
                    .with_subcode("OPEN_SET"),
                );
            }
        }
    }
}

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

/// `(type, trait)` pairs whose impls the compiler generated from a
/// `#[derive(...)]` attribute (SPEC §12.2). Bare-name granularity — the same
/// granularity at which `TypeTable::trait_methods` is keyed — so a collision
/// across modules can only exempt an impl, never accuse one.
fn derived_impl_pairs(items: &[Item]) -> BTreeSet<(String, String)> {
    let mut pairs = BTreeSet::new();
    for item in items {
        let type_name = match &item.kind {
            ItemKind::Struct(decl) => decl.name.name.clone(),
            ItemKind::Enum(decl) => decl.name.name.clone(),
            _ => continue,
        };
        for attr in &item.attrs {
            let lattice_ast::surface::Attr::Plain { name, args, .. } = attr else {
                continue;
            };
            if name.name != "derive" {
                continue;
            }
            for arg in args {
                if let lattice_ast::surface::AttrArg::Flag(id) = arg {
                    pairs.insert((type_name.clone(), id.name.clone()));
                }
            }
        }
    }
    pairs
}

/// The first declared bound per dimension. A clause list repeating a
/// dimension is earlier-checked nowhere; first-wins keeps this pass total
/// without inventing a meaning for the rest.
fn bounds_by_dim(cost: &[CostBound]) -> Vec<(CostDim, &CostBound)> {
    let mut out: Vec<(CostDim, &CostBound)> = Vec::new();
    for bound in cost {
        if !out.iter().any(|(dim, _)| *dim == bound.dim) {
            out.push((bound.dim, bound));
        }
    }
    out
}

fn cost_dim_name(dim: CostDim) -> &'static str {
    match dim {
        CostDim::Time => "time",
        CostDim::Work => "work",
        CostDim::Mem => "mem",
        CostDim::Span => "span",
        CostDim::Model => "model",
    }
}

/// Parameter name → position over the whole parameter list (self included),
/// for position-based atom keys.
pub(crate) fn param_positions(params: &[Param]) -> BTreeMap<String, usize> {
    let mut out = BTreeMap::new();
    for (i, param) in params.iter().enumerate() {
        let name = match &param.kind {
            ParamKind::Named { name, .. } => Some(name.name.as_str()),
            ParamKind::SelfValue | ParamKind::SelfRef { .. } => Some("self"),
            ParamKind::AttrOnly(_) => None,
        };
        if let Some(name) = name {
            out.entry(name.to_string()).or_insert(i);
        }
    }
    out
}

/// Replace parameter-name path roots by `#<position>` throughout an atom, so
/// `data.len()` in the trait and `bytes.len()` in the impl — same parameter
/// position — key identically. Subexpressions outside the walked variants
/// keep their written names (a mismatch then reads as undecidable below,
/// never as a false witness).
fn rewrite_param_positions(expr: &Expr, positions: &BTreeMap<String, usize>) -> Expr {
    fn go(e: &mut Expr, positions: &BTreeMap<String, usize>) {
        match &mut e.kind {
            ExprKind::Path { path, .. } => {
                if let Some(first) = path.segments.first_mut() {
                    if let Some(idx) = positions.get(&first.name) {
                        first.name = format!("#{idx}");
                    }
                }
            }
            ExprKind::Binary { lhs, rhs, .. } => {
                go(lhs, positions);
                go(rhs, positions);
            }
            ExprKind::Unary { expr, .. } | ExprKind::Cast { expr, .. } => go(expr, positions),
            ExprKind::MethodCall {
                recv, call_args, ..
            } => {
                go(recv, positions);
                for arg in call_args {
                    go(arg, positions);
                }
            }
            ExprKind::Field { recv, .. } | ExprKind::TupleIndex { recv, .. } => go(recv, positions),
            ExprKind::Index {
                recv,
                index,
                range_end,
                ..
            } => {
                go(recv, positions);
                go(index, positions);
                if let Some(Some(end)) = range_end {
                    go(end, positions);
                }
            }
            ExprKind::Call { callee, args } => {
                go(callee, positions);
                for arg in args {
                    go(arg, positions);
                }
            }
            _ => {}
        }
    }
    let mut cloned = expr.clone();
    go(&mut cloned, positions);
    cloned
}

/// A declared cost bound as a polynomial over atoms: a constant plus
/// monomial → coefficient, a monomial being a sorted list of atom keys
/// (length 1 is linear). Atom keys are rendered texts with parameter
/// positions substituted (`#<index>`), so a trait bound and an impl bound
/// written over differently-named parameters still meet atom for atom.
/// Products expand: `(n + 1) * (n + 1)` is `n*n + 2n + 1`, not one opaque
/// atom — Block 4 atomised the product whole and refused equal bounds.
/// Anything still undecomposed — a call, a division, a cast — is one atom
/// keyed by its whole rewritten text.
#[derive(Clone, PartialEq)]
pub(crate) struct PolyBound {
    pub(crate) constant: i128,
    pub(crate) terms: BTreeMap<Vec<String>, i128>,
}

/// Expansion caps: past them the comparison is undecidable here and the
/// pair passes, as overflow always has.
const POLY_MAX_DEGREE: usize = 8;
const POLY_MAX_TERMS: usize = 256;

impl PolyBound {
    pub(crate) fn constant(v: i128) -> Self {
        PolyBound {
            constant: v,
            terms: BTreeMap::new(),
        }
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.constant == 0 && self.terms.is_empty()
    }

    pub(crate) fn add_term(&mut self, mono: Vec<String>, coeff: i128) -> Option<()> {
        let entry = self.terms.entry(mono.clone()).or_insert(0);
        *entry = entry.checked_add(coeff)?;
        if *entry == 0 {
            self.terms.remove(&mono);
        }
        Some(())
    }

    pub(crate) fn absorb(&mut self, other: &PolyBound, sign: i128) -> Option<()> {
        self.constant = self
            .constant
            .checked_add(other.constant.checked_mul(sign)?)?;
        for (mono, coeff) in &other.terms {
            let c = coeff.checked_mul(sign)?;
            self.add_term(mono.clone(), c)?;
        }
        Some(())
    }

    pub(crate) fn scale(&mut self, k: i128) -> Option<()> {
        self.constant = self.constant.checked_mul(k)?;
        for coeff in self.terms.values_mut() {
            *coeff = coeff.checked_mul(k)?;
        }
        self.terms.retain(|_, c| *c != 0);
        Some(())
    }

    pub(crate) fn mul(&mut self, other: &PolyBound) -> Option<()> {
        let mut out = PolyBound::constant(self.constant.checked_mul(other.constant)?);
        for (mono, coeff) in &self.terms {
            out.add_term(mono.clone(), coeff.checked_mul(other.constant)?)?;
        }
        for (mono, coeff) in &other.terms {
            out.add_term(mono.clone(), coeff.checked_mul(self.constant)?)?;
        }
        for (m1, c1) in &self.terms {
            for (m2, c2) in &other.terms {
                if m1.len() + m2.len() > POLY_MAX_DEGREE {
                    return None;
                }
                let mut mono = m1.clone();
                mono.extend(m2.iter().cloned());
                mono.sort();
                out.add_term(mono, c1.checked_mul(*c2)?)?;
                if out.terms.len() > POLY_MAX_TERMS {
                    return None;
                }
            }
        }
        *self = out;
        Some(())
    }

    /// The linear reading `(constant, atom → coefficient)`, if every
    /// monomial has degree ≤ 1.
    pub(crate) fn linear_part(&self) -> Option<(i128, BTreeMap<String, i128>)> {
        let mut terms = BTreeMap::new();
        for (mono, coeff) in &self.terms {
            if mono.len() != 1 {
                return None;
            }
            terms.insert(mono[0].clone(), *coeff);
        }
        Some((self.constant, terms))
    }

    /// Coefficient of the highest power of `t` in `D` along the ray
    /// `atom = t`, everything else 0. Only pure-`atom` monomials survive
    /// the ray; the constant is the degree-0 term.
    fn leading_on_atom_ray(&self, atom: &str) -> i128 {
        let mut best: Option<(usize, i128)> = Some((0, self.constant));
        for (mono, coeff) in &self.terms {
            if mono.iter().all(|a| a == atom) {
                let deg = mono.len();
                if best.is_none_or(|(d, _)| deg > d) {
                    best = Some((deg, *coeff));
                }
            }
        }
        best.map(|(_, c)| c).unwrap_or(0)
    }

    /// Coefficient of the highest power of `t` in `D` along the ray where
    /// every atom in `D` equals `t`.
    fn leading_on_all_ray(&self) -> i128 {
        let max_deg = self.terms.keys().map(Vec::len).max().unwrap_or(0);
        if max_deg == 0 {
            return self.constant;
        }
        let mut sum: i128 = 0;
        for (mono, coeff) in &self.terms {
            if mono.len() == max_deg {
                sum = sum.checked_add(*coeff).unwrap_or(i128::MAX);
            }
        }
        sum
    }
}

fn poly_of(expr: &Expr, positions: &BTreeMap<String, usize>) -> Option<PolyBound> {
    let key = crate::lower::expr_text(&rewrite_param_positions(expr, positions));
    let mut terms = BTreeMap::new();
    terms.insert(vec![key], 1);
    Some(PolyBound { constant: 0, terms })
}

/// Expand a bound expression into a polynomial; `None` only past the caps
/// or on overflow — shapes with no integer reading are not decided here.
pub(crate) fn poly_bound(expr: &Expr, positions: &BTreeMap<String, usize>) -> Option<PolyBound> {
    match &expr.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(PolyBound::constant(*value)),
        ExprKind::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let mut l = poly_bound(lhs, positions)?;
            l.absorb(&poly_bound(rhs, positions)?, 1)?;
            Some(l)
        }
        ExprKind::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let mut l = poly_bound(lhs, positions)?;
            l.absorb(&poly_bound(rhs, positions)?, -1)?;
            Some(l)
        }
        ExprKind::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            let mut l = poly_bound(lhs, positions)?;
            let r = poly_bound(rhs, positions)?;
            l.mul(&r)?;
            Some(l)
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => {
            let mut p = poly_bound(expr, positions)?;
            p.scale(-1)?;
            Some(p)
        }
        _ => poly_of(expr, positions),
    }
}

/// One linear inequality `Σ coeff·atom ≤ rhs` over the bound atoms — a
/// `requires` conjunct in the currency the comparison spends.
#[derive(Clone)]
struct LinForm {
    coeffs: BTreeMap<String, i128>,
    rhs: i128,
}

impl LinForm {
    fn negated(&self) -> LinForm {
        LinForm {
            coeffs: self.coeffs.iter().map(|(k, c)| (k.clone(), -c)).collect(),
            rhs: -self.rhs,
        }
    }

    /// `self * k + other`, checked; zero coefficients pruned.
    fn scale_add(&self, k: i128, other: &LinForm) -> Option<LinForm> {
        let mut coeffs = other.coeffs.clone();
        for (atom, c) in &self.coeffs {
            let add = c.checked_mul(k)?;
            let entry = coeffs.entry(atom.clone()).or_insert(0);
            *entry = entry.checked_add(add)?;
            if *entry == 0 {
                coeffs.remove(atom);
            }
        }
        Some(LinForm {
            coeffs,
            rhs: self.rhs.checked_mul(k)?.checked_add(other.rhs)?,
        })
    }

    /// `Σ coeff·point[atom]` (atoms absent from the point read 0), checked.
    fn eval(&self, point: &BTreeMap<String, i128>) -> Option<i128> {
        let mut sum: i128 = 0;
        for (atom, c) in &self.coeffs {
            let v = point.get(atom).copied().unwrap_or(0);
            sum = sum.checked_add(c.checked_mul(v)?)?;
        }
        Some(sum)
    }

    /// Does the ray `atom = t, others 0` satisfy this form for all large
    /// `t`? (Negative coefficient there, or none and the constant holds.)
    fn admits_atom_ray(&self, atom: &str) -> bool {
        let c = self.coeffs.get(atom).copied().unwrap_or(0);
        c < 0 || (c == 0 && self.rhs >= 0)
    }

    /// Does the ray `every atom = t` satisfy this form for all large `t`?
    fn admits_all_ray(&self) -> bool {
        let sum: i128 = self.coeffs.values().sum();
        sum < 0 || (sum == 0 && self.rhs >= 0)
    }
}

/// Collect one leaf conjunct of a `requires` clause into linear forms
/// (`None` = a conjunct this pass cannot read — a disjunction, `!=`, a
/// nonlinear comparison). The leaf's forms land only on success, so a
/// failed conjunct leaves `out` untouched.
fn collect_conjunct(
    expr: &Expr,
    positions: &BTreeMap<String, usize>,
    out: &mut Vec<LinForm>,
) -> Option<()> {
    match &expr.kind {
        ExprKind::Lit(Lit::Bool(true)) => Some(()),
        ExprKind::Lit(Lit::Bool(false)) => {
            out.push(LinForm {
                coeffs: BTreeMap::new(),
                rhs: -1,
            });
            Some(())
        }
        ExprKind::Binary { op, lhs, rhs }
            if matches!(
                op,
                BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt | BinOp::Eq
            ) =>
        {
            let mut d = poly_bound(lhs, positions)?;
            d.absorb(&poly_bound(rhs, positions)?, -1)?;
            let (constant, terms) = d.linear_part()?;
            // `lhs − rhs = Σt·x + constant`; `lhs ≤ rhs` is `Σt·x ≤ −constant`,
            // and over the integers `lhs < rhs` tightens the right side by 1.
            let le = LinForm {
                coeffs: terms,
                rhs: -constant,
            };
            match op {
                BinOp::Le => out.push(le),
                BinOp::Lt => out.push(LinForm {
                    rhs: le.rhs.checked_sub(1)?,
                    ..le
                }),
                BinOp::Ge => out.push(le.negated()),
                BinOp::Gt => out.push(LinForm {
                    rhs: le.rhs.checked_add(1)?,
                    ..le.negated()
                }),
                BinOp::Eq => {
                    out.push(le.clone());
                    out.push(le.negated());
                }
                _ => unreachable!(),
            }
            Some(())
        }
        _ => None,
    }
}

/// Collect a `requires` clause conjunct by conjunct (Block 11): readable
/// conjuncts land in `out`, unreadable ones are skipped and reported.
/// Dropping a conjunct only weakens the hypothesis set, so entailment over
/// what remains is sound; the dropped conjuncts are not forgotten either —
/// a refusal point is verified against the full clauses by evaluation
/// (see `opaque_witness`). Returns false when any conjunct was opaque.
fn collect_requires(
    expr: &Expr,
    positions: &BTreeMap<String, usize>,
    out: &mut Vec<LinForm>,
) -> bool {
    match &expr.kind {
        ExprKind::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => {
            let l = collect_requires(lhs, positions, out);
            let r = collect_requires(rhs, positions, out);
            l && r
        }
        _ => {
            let mut leaf = Vec::new();
            if collect_conjunct(expr, positions, &mut leaf).is_some() {
                out.extend(leaf);
                true
            } else {
                false
            }
        }
    }
}

/// The linear hypotheses both sides' `requires` clauses state, over the
/// shared position atoms, and whether any conjunct stayed opaque. With no
/// opaque conjunct the forms are the whole hypothesis set (possibly empty:
/// no constraint reads exactly as Block 4's hypothesis-free comparison).
fn requires_hypotheses(
    impl_requires: &[Expr],
    impl_pos: &BTreeMap<String, usize>,
    trait_requires: &[Expr],
    trait_pos: &BTreeMap<String, usize>,
) -> (Vec<LinForm>, bool) {
    let mut out = Vec::new();
    let mut opaque = false;
    for expr in impl_requires {
        opaque |= !collect_requires(expr, impl_pos, &mut out);
    }
    for expr in trait_requires {
        opaque |= !collect_requires(expr, trait_pos, &mut out);
    }
    (out, opaque)
}

/// Evaluate a polynomial bound at a candidate point (atoms absent from the
/// point read 0), checked.
fn eval_poly(p: &PolyBound, point: &BTreeMap<String, i128>) -> Option<i128> {
    let mut sum = p.constant;
    for (mono, coeff) in &p.terms {
        let mut prod: i128 = 1;
        for atom in mono {
            prod = prod.checked_mul(point.get(atom).copied().unwrap_or(0))?;
        }
        sum = sum.checked_add(coeff.checked_mul(prod)?)?;
    }
    Some(sum)
}

/// Evaluate an integer subexpression of a `requires` clause at a candidate
/// point, mirroring `poly_bound`'s decomposition: literals and
/// `+`/`-`/`*`/unary `-` compute structurally; anything else is one atom
/// keyed exactly as `poly_of` keys it. A plain atom absent from the point
/// reads 0 (the Fourier–Motzkin completion); a tied atom absent from the
/// point cannot be evaluated — `None`, and the point verifies nothing.
fn eval_int(
    expr: &Expr,
    positions: &BTreeMap<String, usize>,
    point: &BTreeMap<String, i128>,
) -> Option<i128> {
    match &expr.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(*value),
        ExprKind::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => eval_int(lhs, positions, point)?.checked_add(eval_int(rhs, positions, point)?),
        ExprKind::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => eval_int(lhs, positions, point)?.checked_sub(eval_int(rhs, positions, point)?),
        ExprKind::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => eval_int(lhs, positions, point)?.checked_mul(eval_int(rhs, positions, point)?),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => eval_int(expr, positions, point)?.checked_neg(),
        _ => {
            let key = crate::lower::expr_text(&rewrite_param_positions(expr, positions));
            match point.get(&key) {
                Some(v) => Some(*v),
                None if plain_atom(&key) => Some(0),
                None => None,
            }
        }
    }
}

/// Evaluate a boolean subexpression of a `requires` clause at a candidate
/// point. `&&`/`||` short-circuit: a pure clause decided by one operand is
/// decided whatever the other side would compute, so an unevaluable other
/// side does not block the verdict (it does block it when it is needed).
fn eval_bool(
    expr: &Expr,
    positions: &BTreeMap<String, usize>,
    point: &BTreeMap<String, i128>,
) -> Option<bool> {
    match &expr.kind {
        ExprKind::Lit(Lit::Bool(b)) => Some(*b),
        ExprKind::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } => match eval_bool(lhs, positions, point)? {
            false => Some(false),
            true => eval_bool(rhs, positions, point),
        },
        ExprKind::Binary {
            op: BinOp::Or,
            lhs,
            rhs,
        } => match eval_bool(lhs, positions, point)? {
            true => Some(true),
            false => eval_bool(rhs, positions, point),
        },
        ExprKind::Unary {
            op: UnOp::Not,
            expr,
        } => eval_bool(expr, positions, point).map(|b| !b),
        ExprKind::Binary { op, lhs, rhs }
            if matches!(
                op,
                BinOp::Le | BinOp::Lt | BinOp::Ge | BinOp::Gt | BinOp::Eq | BinOp::Ne
            ) =>
        {
            if let (Some(l), Some(r)) = (
                eval_int(lhs, positions, point),
                eval_int(rhs, positions, point),
            ) {
                return Some(match op {
                    BinOp::Le => l <= r,
                    BinOp::Lt => l < r,
                    BinOp::Ge => l >= r,
                    BinOp::Gt => l > r,
                    BinOp::Eq => l == r,
                    _ => l != r,
                });
            }
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                let (l, r) = (
                    eval_bool(lhs, positions, point)?,
                    eval_bool(rhs, positions, point)?,
                );
                return Some(if matches!(op, BinOp::Eq) {
                    l == r
                } else {
                    l != r
                });
            }
            None
        }
        _ => None,
    }
}

/// Do both sides' full `requires` clauses hold at the candidate point?
/// An unevaluable clause (a tied atom the point does not carry, overflow)
/// verifies nothing: the point is not admitted.
fn requires_hold(
    impl_requires: &[Expr],
    impl_pos: &BTreeMap<String, usize>,
    trait_requires: &[Expr],
    trait_pos: &BTreeMap<String, usize>,
    point: &BTreeMap<String, i128>,
) -> bool {
    impl_requires
        .iter()
        .all(|e| eval_bool(e, impl_pos, point) == Some(true))
        && trait_requires
            .iter()
            .all(|e| eval_bool(e, trait_pos, point) == Some(true))
}

enum FmOutcome {
    /// `H ∧ x ≥ 0 ∧ D ≥ 1` is infeasible over ℚ: `D ≤ 0` follows from the
    /// requires clauses, so the impl bound fits.
    Entailed,
    /// An integer point inside `H` with `D ≥ 1`, verified exactly — a
    /// realizable input on which the impl bound exceeds the trait's.
    Countermodel(BTreeMap<String, i128>),
    /// Caps, overflow, or only fractional countermodels: not decided here.
    Unknown,
}

const FM_MAX_FORMS: usize = 512;

fn floor_div(a: i128, positive_b: i128) -> i128 {
    a.div_euclid(positive_b)
}

fn ceil_div(a: i128, positive_b: i128) -> i128 {
    match a.checked_neg() {
        Some(n) => -n.div_euclid(positive_b),
        None => a / positive_b,
    }
}

/// Decide `D ≤ 0` under hypotheses `h` (plus `x ≥ 0` per atom, the omega
/// convention of Block 4) by Fourier–Motzkin elimination over ℚ. Entailment
/// is accepted on the ℚ proof (an integer proof is the same combination);
/// refusal needs a verified integer countermodel, extracted by
/// back-substitution and checked with exact arithmetic, so a fractional-only
/// countermodel decides nothing here.
fn fm_decide(h: &[LinForm], d_constant: i128, d_terms: &BTreeMap<String, i128>) -> FmOutcome {
    fn go(h: &[LinForm], d_constant: i128, d_terms: &BTreeMap<String, i128>) -> Option<FmOutcome> {
        let mut vars: BTreeSet<String> = d_terms.keys().cloned().collect();
        for form in h {
            vars.extend(form.coeffs.keys().cloned());
        }
        let vars: Vec<String> = vars.into_iter().collect();
        let mut forms: Vec<LinForm> = h.to_vec();
        for v in &vars {
            let mut coeffs = BTreeMap::new();
            coeffs.insert(v.clone(), -1);
            forms.push(LinForm { coeffs, rhs: 0 });
        }
        // ¬(D ≤ 0) over the integers is D ≥ 1, i.e. `−D ≤ −1`:
        // `Σ(−d)·x ≤ d_constant − 1`.
        forms.push(LinForm {
            coeffs: d_terms.iter().map(|(k, c)| (k.clone(), -c)).collect(),
            rhs: d_constant.checked_sub(1)?,
        });
        struct Snapshot {
            var: String,
            pos: Vec<LinForm>,
            neg: Vec<LinForm>,
        }
        let mut snaps: Vec<Snapshot> = Vec::new();
        for v in &vars {
            let (mut pos, mut neg, mut rest) = (Vec::new(), Vec::new(), Vec::new());
            for form in forms {
                match form.coeffs.get(v).copied().unwrap_or(0) {
                    c if c > 0 => pos.push(form),
                    c if c < 0 => neg.push(form),
                    _ => rest.push(form),
                }
            }
            for p in &pos {
                for n in &neg {
                    // `(−cₙ)·p + cₚ·n` cancels `v` (cₚ > 0 > cₙ).
                    let mut combined = p.scale_add(-n.coeffs[v], n)?;
                    combined.coeffs.remove(v);
                    rest.push(combined);
                    if rest.len() > FM_MAX_FORMS {
                        return Some(FmOutcome::Unknown);
                    }
                }
            }
            snaps.push(Snapshot {
                var: v.clone(),
                pos,
                neg,
            });
            forms = rest;
        }
        if forms.iter().any(|f| f.coeffs.is_empty() && f.rhs < 0) {
            return Some(FmOutcome::Entailed);
        }
        // Back-substitute in reverse elimination order: each snapshot's
        // forms mention only `var` and later-eliminated variables, which
        // are already assigned.
        let mut point: BTreeMap<String, i128> = BTreeMap::new();
        for snap in snaps.iter().rev() {
            let v = &snap.var;
            let mut lo: i128 = 0;
            let mut hi: Option<i128> = None;
            for form in &snap.pos {
                let c = form.coeffs[v];
                let mut known = form.eval(&point)?;
                // `form` still carries `v` itself; subtract its unset 0.
                known = known.checked_sub(c.checked_mul(point.get(v).copied().unwrap_or(0))?)?;
                let bound = floor_div(form.rhs.checked_sub(known)?, c);
                hi = Some(hi.map_or(bound, |h| h.min(bound)));
            }
            for form in &snap.neg {
                let c = form.coeffs[v];
                let mut known = form.eval(&point)?;
                known = known.checked_sub(c.checked_mul(point.get(v).copied().unwrap_or(0))?)?;
                // `c·v ≤ rhs − known` with c < 0: `v ≥ ceil((known − rhs)/(−c))`.
                let bound = ceil_div(known.checked_sub(form.rhs)?, -c);
                lo = lo.max(bound);
            }
            if hi.is_some_and(|h| lo > h) {
                return Some(FmOutcome::Unknown);
            }
            point.insert(v.clone(), lo);
        }
        for form in h {
            if form.eval(&point)? > form.rhs {
                return Some(FmOutcome::Unknown);
            }
        }
        let mut d_val = d_constant;
        for (atom, c) in d_terms {
            d_val = d_val.checked_add(c.checked_mul(point.get(atom).copied().unwrap_or(0))?)?;
        }
        if d_val >= 1 {
            Some(FmOutcome::Countermodel(point))
        } else {
            Some(FmOutcome::Unknown)
        }
    }
    go(h, d_constant, d_terms).unwrap_or(FmOutcome::Unknown)
}

/// A plain atom: `#<digits>` optionally followed by a field chain and/or
/// a trailing `.len()` (`#0`, `#0.items`, `#0.len()`, `#0.items.len()`) —
/// a parameter, or a length reached from one without arithmetic. Such an
/// atom is a free nonnegative quantity a witness may send anywhere. A tied
/// atom (`#0 % 2`, a call's text) is determined by its inputs: a ray or a
/// countermodel treating it as free would be a guess, so refusals are
/// never built over one. Entailment needs no gate — freeing a tied atom
/// only enlarges the model set, making a proof harder, never unsound.
fn plain_atom(key: &str) -> bool {
    let Some(rest) = key.strip_prefix('#') else {
        return false;
    };
    let digits = rest.bytes().take_while(|b| b.is_ascii_digit()).count();
    if digits == 0 {
        return false;
    }
    let tail = &rest[digits..];
    let tail = tail.strip_suffix(".len()").unwrap_or(tail);
    !tail.ends_with('.')
        && tail
            .chars()
            .all(|c| c.is_alphanumeric() || c == '_' || c == '.')
}

/// The opaque-`requires` comparison (Block 11): some conjunct of either
/// side's clauses is unreadable as a linear form — a disjunction, a
/// nonlinear comparison. Block 4's fallback refused on hypothesis-free
/// rays here, which is a guess: the clauses might exclude every exceeding
/// input (and in the pin that named this remainder, they did). Two tiers,
/// neither of which guesses:
///
/// * acceptance by entailment over the readable conjuncts alone — they
///   are a subset of the true hypotheses, so entailment under them is
///   entailment under all;
/// * refusal only on a candidate point verified against the full clauses
///   by evaluation (`requires_hold`): the Fourier–Motzkin countermodel
///   over the readable subset when every atom is plain, the zero point,
///   axis points, and the all-atoms point on a ladder of magnitudes. A
///   point the clauses exclude, or that cannot be evaluated (a tied atom
///   it does not carry), verifies nothing.
///
/// No verified point and no entailment: the pair passes undecided, like
/// every other undecidable pair in this pass.
#[allow(clippy::too_many_arguments)] // mirrors `bound_witness`'s inputs, plus the readable forms
fn opaque_witness(
    d: &PolyBound,
    li: &PolyBound,
    lt: &PolyBound,
    forms: &[LinForm],
    linear: &Option<(i128, BTreeMap<String, i128>)>,
    impl_requires: &[Expr],
    trait_requires: &[Expr],
    impl_pos: &BTreeMap<String, usize>,
    trait_pos: &BTreeMap<String, usize>,
    names: &[(usize, String)],
    dim_name: &str,
) -> Option<(String, String)> {
    let display = |key: &str| -> String {
        let mut out = key.to_string();
        for (i, n) in names {
            out = out.replace(&format!("#{i}"), n);
        }
        out
    };
    let mut d_atoms: BTreeSet<&String> = BTreeSet::new();
    for mono in d.terms.keys() {
        d_atoms.extend(mono.iter());
    }
    let d_plain = d_atoms.iter().all(|a| plain_atom(a));
    let forms_plain = forms.iter().all(|f| f.coeffs.keys().all(|a| plain_atom(a)));
    // A verified point: full clauses hold there and the impl bound exceeds
    // the trait's — `(impl value, trait value, rendered point)`.
    let verified = |point: &BTreeMap<String, i128>| -> Option<(i128, i128, String)> {
        if !requires_hold(impl_requires, impl_pos, trait_requires, trait_pos, point) {
            return None;
        }
        let iv = eval_poly(li, point)?;
        let tv = eval_poly(lt, point)?;
        if iv <= tv {
            return None;
        }
        let rendered: Vec<String> = point
            .iter()
            .filter(|(_, v)| **v != 0)
            .map(|(atom, val)| format!("{} = {}", display(atom), val))
            .collect();
        let at = if rendered.is_empty() {
            "zero inputs".to_string()
        } else {
            rendered.join(", ")
        };
        Some((iv, tv, at))
    };
    let refuse = |iv: i128, tv: i128, at: &str| -> (String, String) {
        (
            format!(
                "at {at}: the impl's `{dim_name}` is {iv} against the \
                 trait's {tv} — the requires clauses admit this input"
            ),
            format!(
                "{dim_name} exceeds the trait bound by {} at {at} \
                 (requires admitted)",
                iv - tv
            ),
        )
    };
    // Tier 1 (entailment over the readable subset) + its countermodel as
    // the first tier-2 candidate.
    if let Some((d_constant, d_terms)) = linear {
        match fm_decide(forms, *d_constant, d_terms) {
            FmOutcome::Entailed => return None,
            FmOutcome::Countermodel(point) if d_plain && forms_plain => {
                if let Some((iv, tv, at)) = verified(&point) {
                    return Some(refuse(iv, tv, &at));
                }
            }
            FmOutcome::Countermodel(_) | FmOutcome::Unknown => {}
        }
    }
    // Tier 2 candidates: zero, axis rays, all-atoms ray — concrete points
    // on a magnitude ladder, each verified by evaluation before it may
    // refuse anything.
    const LADDER: [i128; 8] = [1, 8, 64, 512, 4096, 32768, 262144, 2097152];
    if let Some((iv, tv, at)) = verified(&BTreeMap::new()) {
        return Some(refuse(iv, tv, &at));
    }
    for atom in &d_atoms {
        if !plain_atom(atom) {
            continue;
        }
        for t in LADDER {
            let mut point = BTreeMap::new();
            point.insert((*atom).clone(), t);
            if let Some((iv, tv, at)) = verified(&point) {
                return Some(refuse(iv, tv, &at));
            }
        }
    }
    let plain_atoms: Vec<&String> = d_atoms.iter().filter(|a| plain_atom(a)).copied().collect();
    if plain_atoms.len() > 1 {
        for t in LADDER {
            let mut point = BTreeMap::new();
            for atom in &plain_atoms {
                point.insert((*atom).clone(), t);
            }
            if let Some((iv, tv, at)) = verified(&point) {
                return Some(refuse(iv, tv, &at));
            }
        }
    }
    None
}

/// Decide `impl ≤ trait` for one dimension. Returns
/// `Some((clause, counterexample))` only on a witness, never on a guess:
///
/// * a verified integer countermodel under both sides' `requires` clauses
///   (Fourier–Motzkin over ℚ decides entailment; the extracted point is
///   re-checked exactly, so fractional-only countermodels refuse nothing);
/// * a ray witness — the constant margin at zero inputs, or a monomial
///   outgrowing the trait along a ray (`atom = t`, or every atom `= t`)
///   that the `requires` forms admit. With no readable requires this is
///   Block 4's comparison: constant margin, then coefficient margins in
///   atom order, with the same messages.
///
/// When some conjunct is opaque (Block 11) the readable ones still form
/// hypotheses, but no refusal rides on them alone: entailment over the
/// readable subset accepts, and any refusal needs a candidate point the
/// full clauses evaluate true at (`opaque_witness`).
///
/// Atoms are independent nonnegative quantities (the omega convention), so
/// a missed refusal is possible where atoms correlate in ways neither the
/// rays nor the linear hypotheses see — but no refusal here is a guess:
/// rays and countermodels are built only over plain atoms (see
/// `plain_atom`), while entailment may read tied atoms as free.
fn bound_witness(
    ib: &CostBound,
    tb: &CostBound,
    impl_params: &[Param],
    trait_params: &[Param],
    impl_requires: &[Expr],
    trait_requires: &[Expr],
    dim_name: &str,
) -> Option<(String, String)> {
    let impl_pos = param_positions(impl_params);
    let trait_pos = param_positions(trait_params);
    let li = poly_bound(&ib.expr, &impl_pos)?;
    let lt = poly_bound(&tb.expr, &trait_pos)?;
    bound_witness_poly(
        &li,
        &lt,
        impl_params,
        trait_params,
        impl_requires,
        trait_requires,
        dim_name,
    )
}

/// The witness half of `bound_witness`, over already-read polynomials: the
/// synthesised-bound comparison (COST-AUTO Phase B) judges a derived impl
/// bound against its trait with the same entailment machinery.
#[allow(clippy::too_many_arguments)]
fn bound_witness_poly(
    li: &PolyBound,
    lt: &PolyBound,
    impl_params: &[Param],
    trait_params: &[Param],
    impl_requires: &[Expr],
    trait_requires: &[Expr],
    dim_name: &str,
) -> Option<(String, String)> {
    let impl_pos = param_positions(impl_params);
    let trait_pos = param_positions(trait_params);
    let mut d = li.clone();
    d.absorb(lt, -1)?;
    if d.is_zero() {
        return None;
    }
    // Render `#<position>` back to a name a human wrote (trait side first,
    // descending index so `#10` is replaced before `#1` can nibble it).
    let mut names: Vec<(usize, String)> = trait_pos
        .iter()
        .map(|(n, i)| (*i, n.clone()))
        .chain(impl_pos.iter().map(|(n, i)| (*i, n.clone())))
        .collect();
    names.sort_by_key(|a| std::cmp::Reverse(a.0));
    names.dedup_by(|a, b| a.0 == b.0);
    let display = |key: &str| -> String {
        let mut out = key.to_string();
        for (i, n) in &names {
            out = out.replace(&format!("#{i}"), n);
        }
        out
    };
    let linear = d.linear_part();
    let (forms, opaque) = requires_hypotheses(impl_requires, &impl_pos, trait_requires, &trait_pos);
    if opaque {
        return opaque_witness(
            &d,
            li,
            lt,
            &forms,
            &linear,
            impl_requires,
            trait_requires,
            &impl_pos,
            &trait_pos,
            &names,
            dim_name,
        );
    }
    let hypotheses = Some(forms);
    let h: Option<&[LinForm]> = hypotheses.as_deref();
    let has_h = matches!(h, Some(forms) if !forms.is_empty());
    let mut d_atoms: BTreeSet<&String> = BTreeSet::new();
    for mono in d.terms.keys() {
        d_atoms.extend(mono.iter());
    }
    let d_plain = d_atoms.iter().all(|a| plain_atom(a));
    let h_plain =
        h.is_none_or(|forms| forms.iter().all(|f| f.coeffs.keys().all(|a| plain_atom(a))));
    if has_h {
        if let Some((d_constant, d_terms)) = &linear {
            match fm_decide(h.unwrap(), *d_constant, d_terms) {
                FmOutcome::Entailed => return None,
                FmOutcome::Countermodel(point) if d_plain && h_plain => {
                    let impl_val = eval_poly(li, &point)?;
                    let trait_val = eval_poly(lt, &point)?;
                    let rendered: Vec<String> = point
                        .iter()
                        .filter(|(_, v)| **v != 0)
                        .map(|(atom, val)| format!("{} = {}", display(atom), val))
                        .collect();
                    let at = if rendered.is_empty() {
                        "zero inputs".to_string()
                    } else {
                        rendered.join(", ")
                    };
                    return Some((
                        format!(
                            "at {at}: the impl's `{dim_name}` is {impl_val} against the \
                             trait's {trait_val} — the requires clauses admit this input"
                        ),
                        format!(
                            "{dim_name} exceeds the trait bound by {} at {at} \
                             (requires admitted)",
                            impl_val - trait_val
                        ),
                    ));
                }
                FmOutcome::Countermodel(_) | FmOutcome::Unknown => {}
            }
        }
    }
    // Rays read the hypotheses only when every atom involved is plain;
    // otherwise they fall back to Block 4's hypothesis-free reading.
    let ray_h: Option<&[LinForm]> = if has_h && d_plain && h_plain { h } else { None };
    let ray_has_h = ray_h.is_some();
    let admits_zero = ray_h.is_none_or(|forms| forms.iter().all(|f| f.rhs >= 0));
    if d.constant > 0 && d_plain && admits_zero {
        return Some((
            format!(
                "already at zero inputs: the impl's constant {} exceeds the trait's {}",
                li.constant, lt.constant
            ),
            format!(
                "{dim_name} = {} at zero inputs: the impl admits {} units the trait never promised",
                li.constant, li.constant
            ),
        ));
    }
    for atom in &d_atoms {
        let atom = atom.as_str();
        if !plain_atom(atom) {
            continue;
        }
        if d.leading_on_atom_ray(atom) <= 0 {
            continue;
        }
        let admitted = ray_h.is_none_or(|forms| forms.iter().all(|f| f.admits_atom_ray(atom)));
        if !admitted {
            continue;
        }
        let shown = display(atom);
        return Some(match (&linear, ray_has_h) {
            (Some(_), false) => {
                let ci = li.terms.get(&vec![atom.to_string()]).copied().unwrap_or(0);
                let ct = lt.terms.get(&vec![atom.to_string()]).copied().unwrap_or(0);
                (
                    format!(
                        "for large `{shown}`: the impl's coefficient {ci} exceeds the trait's {ct}"
                    ),
                    format!(
                        "{shown} unbounded: the impl's `{dim_name}` outgrows the trait's promise"
                    ),
                )
            }
            _ => (
                format!(
                    "for large `{shown}`: the impl's `{dim_name}` outgrows the trait's \
                     bound along that ray{}",
                    if ray_has_h {
                        ", and the requires clauses admit such inputs"
                    } else {
                        ""
                    }
                ),
                format!("{shown} unbounded: the impl's `{dim_name}` outgrows the trait's promise"),
            ),
        });
    }
    // The all-atoms ray only adds information beyond the axis rays when the
    // difference is nonlinear or hypotheses ruled the axes out.
    if d_plain && (linear.is_none() || ray_has_h) && d.leading_on_all_ray() > 0 {
        let admitted = ray_h.is_none_or(|forms| forms.iter().all(|f| f.admits_all_ray()));
        if admitted {
            return Some((
                format!(
                    "for large equal values of every parameter: the impl's \
                         `{dim_name}` outgrows the trait's bound along that ray{}",
                    if ray_has_h {
                        ", and the requires clauses admit such inputs"
                    } else {
                        ""
                    }
                ),
                format!(
                    "all parameters unbounded together: the impl's `{dim_name}` \
                         outgrows the trait's promise"
                ),
            ));
        }
    }
    None
}

/// §4.7 conformance of declared costs: a trait method's bound is the contract
/// boundary consumers budget against, so an impl's declared bound must fit
/// inside it — narrower is a stronger promise, wider is a lie the caller
/// cannot see. Measured before this existed (2026-12-29): `lat check`
/// accepted `cost(time <= 20)` under a trait promising `time <= 10`, and
/// `cost(mem <= 4)` under `mem = 0`.
///
/// What is decided here, deliberately:
/// * both bounds expand to polynomials over independent nonnegative atoms
///   (`=` reads as its upper bound on both sides: exactness is checked
///   nowhere (D-109) and the safety direction is `≤`); products expand,
///   so `(n + 1) * (n + 1)` and `n * n + 2 * n + 1` are the same bound;
/// * a linear difference is decided under both sides' `requires` clauses
///   when those linearise: Fourier–Motzkin proves the entailment or
///   extracts a countermodel, which is re-checked with exact integer
///   arithmetic before it refuses anything;
/// * anything past the expansion caps, or overflowing — not decided. The
///   refusal needs a witness (a verified countermodel, a constant margin,
///   or a ray the requires admit), so an undecidable pair passes rather
///   than being filled with a syntactic guess.
///
/// Declared-vs-declared comparison needs no unit: both claims are read in
/// the same declared-cost language whatever `time` finally measures. The
/// unit question (D-01) blocks declared-vs-body checking, which is a
/// different, still-open pass.
///
/// An impl declaring nothing on a dimension the trait bounds is judged by
/// `check_synthesized_impls` after cost synthesis (COST-AUTO Phase B): a
/// derived bound that fits is accepted like a declaration, and the strict
/// omission refusal lives there. A contradiction between two declarations
/// is wrong in any profile, so the widening refusal here is unconditional.
fn impl_cost_fits_trait(
    items: &[Item],
    types: &TypeTable,
    derived: &BTreeSet<(String, String)>,
    out: &mut Vec<Diagnostic>,
) {
    for item in items {
        let ItemKind::Impl(imp) = &item.kind else {
            continue;
        };
        let Some((path, _, _)) = &imp.trait_ref else {
            continue;
        };
        let trait_name = path.segments.last().map(|s| s.name.as_str()).unwrap_or("");
        let Some(trait_sigs) = types.trait_methods.get(trait_name) else {
            continue;
        };
        let owner = lattice_expand_head(&imp.self_ty);
        let _is_derived = derived.contains(&(owner.clone(), trait_name.to_string()));
        for it in &imp.items {
            let lattice_ast::surface::ImplItem::Fn(decl) = it else {
                continue;
            };
            let Some(tsig) = trait_sigs.get(&decl.name.name) else {
                continue;
            };
            let trait_bounds = bounds_by_dim(&tsig.clauses.cost);
            if trait_bounds.is_empty() {
                continue;
            }
            let impl_bounds = bounds_by_dim(&decl.clauses.cost);
            for (dim, tb) in &trait_bounds {
                let dim_name = cost_dim_name(*dim);
                let trait_op = match tb.op {
                    lattice_ast::surface::CostOp::Le => "<=",
                    lattice_ast::surface::CostOp::Eq => "=",
                };
                let trait_text = crate::lower::expr_text(&tb.expr);
                let impl_bound = impl_bounds.iter().find(|(d, _)| d == dim).map(|(_, b)| b);
                if let Some(ib) = impl_bound {
                    if let Some((clause, counterexample)) = bound_witness(
                        ib,
                        tb,
                        &decl.params,
                        &tsig.params,
                        &decl.clauses.requires,
                        &tsig.clauses.requires,
                        dim_name,
                    ) {
                        let mut diagnostic = Diagnostic::new(
                            ErrorCode::Cost,
                            ib.expr.span,
                            format!(
                                "`{owner}` declares a `{dim_name}` bound for \
                                     `{trait_name}::{method}` wider than the trait's \
                                     `{dim_name} {trait_op} {trait_text}` — {clause}: an \
                                     impl may narrow a trait bound, never widen it, \
                                     because callers budget against the trait's \
                                     declaration (§4.7)",
                                method = decl.name.name
                            ),
                        )
                        .with_subcode("COST_EXCEEDS_TRAIT")
                        .with_counterexample(counterexample);
                        diagnostic.goal = Some(format!(
                            "`{dim_name}` of `{owner}::{}` must fit `{trait_name}`'s bound",
                            decl.name.name
                        ));
                        out.push(diagnostic);
                    }
                }
            }
        }
    }
}

/// A declared bound must not sit below the bound the compiler derived from the
/// same body (`E4007/COST_BELOW_DERIVED`).
///
/// Synthesis is an upper bound of the body over the same §4.7 algebra the
/// declared bound is judged by, so a claim tighter than it is a claim nothing
/// here can check — the compiler would be trusting a number it can prove is
/// not needed, and `cost(time <= n)` on a quadratic body would pass unread
/// (measured before this check: `n` on a body costing `6n²`, and `time <= x`
/// with an `x` that may be zero, both accepted). The remedy is `<= auto`, not
/// a smaller number: the derived bound is the one the rest of the analysis
/// (callers substituting the callee's cost, trait conformance) is built on.
///
/// `auto` and an omitted dimension are not declared text here — synthesis
/// wrote them — so they are skipped.
fn check_declared_against_derived(
    items: &[Item],
    synth: &[crate::cost::SynthesizedFn],
    out: &mut Vec<Diagnostic>,
) {
    fn is_auto(e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Path { path, .. }
            if path.segments.len() == 1 && path.segments[0].name == "auto")
    }
    let synth_by_name: BTreeMap<&str, &crate::cost::SynthesizedFn> =
        synth.iter().map(|s| (s.name.as_str(), s)).collect();
    let mut judge = |decl: &FnDecl, core_name: &str| {
        let positions = param_positions(&decl.params);
        let mut ordered: Vec<String> = vec![String::new(); decl.params.len()];
        for (name, pos) in &positions {
            if *pos < ordered.len() {
                ordered[*pos] = name.clone();
            }
        }
        for (dim, bound) in bounds_by_dim(&decl.clauses.cost) {
            let sdim = match dim {
                CostDim::Time => crate::cost::SynthDim::Time,
                CostDim::Work => crate::cost::SynthDim::Work,
                CostDim::Span => crate::cost::SynthDim::Span,
                // `mem` is a peak over live bytes, and the object a body returns
                // is live inside it: every fixture that says `mem = 0` over
                // `Holder { … }` means "the call allocates nothing more", which
                // the unit `mem` does not express. The peak algebra is D-109's
                // business, not this rule's.
                CostDim::Mem | CostDim::Model => continue,
            };
            if is_auto(&bound.expr) {
                continue;
            }
            let Some(synth_fn) = synth_by_name.get(core_name) else {
                continue;
            };
            // A declared bound below a *loose* derivation proves nothing; only
            // the exact case (straight-line body, exact callees) is a witness.
            if !synth_fn.exact[sdim.idx()] {
                continue;
            }
            let Some(derived) = synth_fn.derived[sdim.idx()].as_ref() else {
                continue;
            };
            let Some(declared) = poly_bound(&bound.expr, &positions) else {
                continue;
            };
            // Only a literal claim is compared. A symbolic bound like
            // `time <= 10 * n` is zero at `n = 0` while a one-instruction body
            // still costs one, and refusing that would refuse the whole
            // standard library's idiom (`time <= n * 64` over a cheap trip) —
            // the zero point is not an input those bounds are written against.
            if !declared.terms.is_empty() {
                continue;
            }
            let derived_text =
                crate::cost::render_poly(derived, &ordered).unwrap_or_else(|| "auto".to_string());
            let dim_name = cost_dim_name(dim);
            let Some((_, _trait_wording)) = bound_witness_poly(
                derived,
                &declared,
                &decl.params,
                &decl.params,
                &decl.clauses.requires,
                &decl.clauses.requires,
                dim_name,
            ) else {
                continue;
            };
            // The trait comparison's own wording ("wider than the trait's")
            // does not apply here, so the counterexample is restated: the
            // derivation is a constant often enough that the zero point is a
            // concrete witness, and the difference is named when it is not.
            let counterexample = if declared.constant < derived.constant {
                format!(
                    "`{dim_name}` at zero inputs: the body derives {}, the declaration allows {}",
                    derived.constant, declared.constant
                )
            } else {
                format!(
                    "the body derives `{dim_name} <= {}`; the declaration is below it",
                    derived_text
                )
            };
            let op = match bound.op {
                lattice_ast::surface::CostOp::Le => "<=",
                lattice_ast::surface::CostOp::Eq => "=",
            };
            let text = crate::lower::expr_text(&bound.expr);
            let mut diagnostic = Diagnostic::new(
                ErrorCode::Cost,
                decl.name.span,
                format!(
                    "`{dim_name}` of `{}` is declared below the bound the body derives — \
                     {counterexample}: over the same §4.7 algebra the body costs \
                     `{dim_name} <= {derived_text}`, so `{dim_name} {op} {text}` is a \
                     claim nothing here can check (write `{dim_name} <= auto` to take \
                     the derived bound, or make the worst path cheaper)",
                    decl.name.name,
                ),
            )
            .with_subcode("COST_BELOW_DERIVED")
            .with_counterexample(counterexample);
            diagnostic.goal = Some(format!(
                "`{dim_name}` of `{}` must not be tighter than the derived bound",
                decl.name.name
            ));
            out.push(diagnostic);
        }
    };
    for item in items {
        match &item.kind {
            ItemKind::Fn(decl) => judge(decl, &decl.name.name),
            ItemKind::Impl(imp) => {
                let owner = lattice_expand_head(&imp.self_ty);
                for it in &imp.items {
                    if let lattice_ast::surface::ImplItem::Fn(decl) = it {
                        judge(decl, &format!("{owner}::{}", decl.name.name));
                    }
                }
            }
            _ => {}
        }
    }
}

/// Synthesised impl bounds against their traits (COST-AUTO §4), judged
/// after synthesis because reading a derived bound needs the lowered body:
/// a derived bound wider than the trait's is `E4007/COST_EXCEEDS_TRAIT`
/// exactly like a declared one, and under `[quality] providers = "strict"`
/// a dimension the impl neither declared nor synthesised is
/// `IMPL_COST_MISSING` (hand-written impls only; the generator's derived
/// impls are judged by the widening rule alone).
#[allow(clippy::too_many_arguments)]
fn check_synthesized_impls(
    items: &[Item],
    types: &TypeTable,
    strict: bool,
    derived: &BTreeSet<(String, String)>,
    synth: &[crate::cost::SynthesizedFn],
    out: &mut Vec<Diagnostic>,
) {
    fn is_auto(e: &Expr) -> bool {
        matches!(&e.kind, ExprKind::Path { path, .. }
            if path.segments.len() == 1 && path.segments[0].name == "auto")
    }
    let synth_by_name: BTreeMap<&str, &crate::cost::SynthesizedFn> =
        synth.iter().map(|s| (s.name.as_str(), s)).collect();
    for item in items {
        let ItemKind::Impl(imp) = &item.kind else {
            continue;
        };
        let Some((path, _, _)) = &imp.trait_ref else {
            continue;
        };
        let trait_name = path.segments.last().map(|s| s.name.as_str()).unwrap_or("");
        let Some(trait_sigs) = types.trait_methods.get(trait_name) else {
            continue;
        };
        let owner = lattice_expand_head(&imp.self_ty);
        let is_derived = derived.contains(&(owner.clone(), trait_name.to_string()));
        for it in &imp.items {
            let lattice_ast::surface::ImplItem::Fn(decl) = it else {
                continue;
            };
            let Some(tsig) = trait_sigs.get(&decl.name.name) else {
                continue;
            };
            // Derived impls are the generator's responsibility (§12.2), not
            // the synthesiser's: their bodies were never written against the
            // trait bound, so judging a derived bound here would refuse the
            // compiler's own generated code (e.g. a derived `Free::free`
            // over two fields against a trait that promises one step).
            if is_derived {
                continue;
            }
            let impl_bounds = bounds_by_dim(&decl.clauses.cost);
            let core_name = format!("{owner}::{}", decl.name.name);
            for (dim, tb) in bounds_by_dim(&tsig.clauses.cost) {
                // An explicitly declared dimension was already judged
                // against the trait on the surface; `<= auto` at the trait
                // is refused on the trait itself (E4008), not here.
                let declared = impl_bounds
                    .iter()
                    .find(|(d, _)| *d == dim)
                    .map(|(_, b)| &b.expr)
                    .is_some_and(|e| !is_auto(e));
                if declared || is_auto(&tb.expr) {
                    continue;
                }
                let dim_name = cost_dim_name(dim);
                let sdim = match dim {
                    CostDim::Time => crate::cost::SynthDim::Time,
                    CostDim::Work => crate::cost::SynthDim::Work,
                    CostDim::Mem => crate::cost::SynthDim::Mem,
                    CostDim::Span => crate::cost::SynthDim::Span,
                    CostDim::Model => continue,
                };
                let trait_op = match tb.op {
                    lattice_ast::surface::CostOp::Le => "<=",
                    lattice_ast::surface::CostOp::Eq => "=",
                };
                let trait_text = crate::lower::expr_text(&tb.expr);
                let derived_bound = synth_by_name
                    .get(core_name.as_str())
                    .and_then(|s| s.get(sdim));
                match derived_bound {
                    Some(p) => {
                        let trait_pos = param_positions(&tsig.params);
                        let Some(lt) = poly_bound(&tb.expr, &trait_pos) else {
                            continue;
                        };
                        if let Some((clause, counterexample)) = bound_witness_poly(
                            p,
                            &lt,
                            &decl.params,
                            &tsig.params,
                            &decl.clauses.requires,
                            &tsig.clauses.requires,
                            dim_name,
                        ) {
                            let mut diagnostic = Diagnostic::new(
                                ErrorCode::Cost,
                                decl.name.span,
                                format!(
                                    "`{owner}` derives a `{dim_name}` bound for \
                                     `{trait_name}::{}` wider than the trait's \
                                     `{dim_name} {trait_op} {trait_text}` — {clause}: an \
                                     impl may narrow a trait bound, never widen it, \
                                     derived or declared, because callers budget \
                                     against the trait's declaration (§4.7, COST-AUTO §4)",
                                    decl.name.name
                                ),
                            )
                            .with_subcode("COST_EXCEEDS_TRAIT")
                            .with_counterexample(counterexample);
                            diagnostic.goal = Some(format!(
                                "`{dim_name}` of `{owner}::{}` must fit `{trait_name}`'s bound",
                                decl.name.name
                            ));
                            out.push(diagnostic);
                        }
                    }
                    None if strict && !is_derived => {
                        let mut diagnostic = Diagnostic::new(
                            ErrorCode::Cost,
                            decl.name.span,
                            format!(
                                "`{owner}::{}` neither declares nor synthesises a                                  `{dim_name}` bound, but `{trait_name}::{}` promises                                  `{dim_name} {trait_op} {trait_text}`: under                                  `[quality] providers = \"strict\"` an impl must                                  resolve every bound its trait declares, by declaration                                  or derivation, so the contract callers budget                                  against is the one the impl signed (§4.7, COST-AUTO §4)",
                                decl.name.name, decl.name.name
                            ),
                        )
                        .with_subcode("IMPL_COST_MISSING");
                        diagnostic.goal = Some(format!(
                            "`{owner}::{}` must resolve a `{dim_name}` bound fitting the trait",
                            decl.name.name
                        ));
                        out.push(diagnostic);
                    }
                    None => {}
                }
            }
        }
    }
}

fn lattice_expand_head(ty: &lattice_ast::surface::Type) -> String {
    crate::types::head_name(ty)
}

/// §2.2 (`E1001/FLOAT_LIT_RANGE`) for module constants: the literal must fit
/// its suffix format when it has one, else the declared format. A leading
/// negation is part of the literal as written and rounds with it.
fn check_const_float_range(c: &lattice_ast::surface::ConstDecl, diags: &mut Vec<Diagnostic>) {
    use lattice_ast::core::FloatTy;
    let float_kind = |name: &str| match name {
        "f16" => Some(FloatTy::F16),
        "bf16" => Some(FloatTy::BF16),
        "f32" => Some(FloatTy::F32),
        "f64" => Some(FloatTy::F64),
        _ => None,
    };
    let (value, suffix) = match &c.value.kind {
        ExprKind::Lit(Lit::Float { value, suffix }) => (*value, suffix.as_deref()),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => match &expr.kind {
            ExprKind::Lit(Lit::Float { value, suffix }) => (-*value, suffix.as_deref()),
            _ => return,
        },
        _ => return,
    };
    let kind = match suffix.and_then(float_kind) {
        Some(kind) => Some(kind),
        None => float_kind(&crate::types::head_name(c.ty.strip_mode())),
    };
    if let Some(kind) = kind {
        if value.is_finite() && kind.round(value).is_infinite() {
            diags.push(
                Diagnostic::new(
                    ErrorCode::Lex,
                    c.value.span,
                    format!(
                        "float literal `{value}` is not representable as `{}`",
                        kind.name()
                    ),
                )
                .with_subcode("FLOAT_LIT_RANGE"),
            );
        }
    }
}

/// §2.2 (`E1001/INT_LIT_RANGE`) for module constants: the literal, with
/// its written negation, must fit its suffix type when it has one, else
/// the declared type. The mirror of `check_const_float_range`; the range
/// helpers themselves live beside the lowering sweep in `lower.rs`.
fn check_const_int_range(c: &lattice_ast::surface::ConstDecl, diags: &mut Vec<Diagnostic>) {
    fn int_bits(name: &str) -> Option<(u8, bool)> {
        Some(match name {
            "u8" => (8, false),
            "u16" => (16, false),
            "u32" => (32, false),
            "u64" | "usize" => (64, false),
            "i8" => (8, true),
            "i16" => (16, true),
            "i32" => (32, true),
            "i64" | "isize" => (64, true),
            _ => return None,
        })
    }
    let (value, suffix) = match &c.value.kind {
        ExprKind::Lit(Lit::Int { value, suffix }) => (*value, suffix.as_deref()),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => match &expr.kind {
            ExprKind::Lit(Lit::Int { value, suffix }) => (-*value, suffix.as_deref()),
            _ => return,
        },
        _ => return,
    };
    let (name, bits, signed) = match suffix.and_then(int_bits) {
        Some((bits, signed)) => (suffix.unwrap().to_string(), bits, signed),
        None => {
            let head = crate::types::head_name(c.ty.strip_mode());
            match int_bits(&head) {
                Some((bits, signed)) => (head, bits, signed),
                None => return,
            }
        }
    };
    let (min, max) = if signed {
        let endpoint = 1i128 << (bits - 1);
        (-endpoint, endpoint - 1)
    } else {
        (0, (1i128 << bits) - 1)
    };
    if value < min || value > max {
        diags.push(
            Diagnostic::new(
                ErrorCode::Lex,
                c.value.span,
                format!("integer literal `{value}` is not representable as `{name}`"),
            )
            .with_subcode("INT_LIT_RANGE"),
        );
    }
}

/// Does this body call `task::sleep` directly (D-104 phase 2)? A purely
/// syntactic scan: a sleep hidden by a macro is missed here and then
/// refused by lowering (`SUSPEND_CONTEXT`) — the safe direction.
fn contains_suspending_op(block: &lattice_ast::surface::Block) -> bool {
    fn expr_sleep(e: &lattice_ast::surface::Expr) -> bool {
        use lattice_ast::surface::ExprKind as K;
        match &e.kind {
            K::Call { callee, args } => {
                if let K::Path { path, .. } = &callee.kind {
                    let segs: Vec<&str> = path.segments.iter().map(|s| s.name.as_str()).collect();
                    if segs == ["task", "sleep"] || segs == ["task", "scope"] {
                        return true;
                    }
                }
                expr_sleep(callee) || args.iter().any(expr_sleep)
            }
            K::MethodCall {
                recv,
                name,
                call_args,
                ..
            } => {
                // `send`/`recv` on a channel endpoint suspend (D-104 phase
                // 2); `accept` does the same on a reactor listener
                // (REACTOR.md §8, R1). The scan is syntactic: a user method
                // of the same name segments the entry unnecessarily, which
                // is harmless on the VM leg, and a macro-hidden suspend is
                // refused later at lowering — both safe directions.
                matches!(
                    name.name.as_str(),
                    "send" | "recv" | "accept" | "spawn" | "join"
                ) || expr_sleep(recv)
                    || call_args.iter().any(expr_sleep)
            }
            K::Block(b) | K::UnsafeBlock(b) => block_sleep(b),
            K::If {
                cond,
                then_block,
                else_block,
            } => {
                expr_sleep(cond)
                    || block_sleep(then_block)
                    || else_block.as_ref().is_some_and(|b| expr_sleep(b))
            }
            K::Match { scrutinee, arms } => {
                expr_sleep(scrutinee) || arms.iter().any(|a| block_sleep(&a.body))
            }
            K::For { lo, hi, body, .. } => expr_sleep(lo) || expr_sleep(hi) || block_sleep(body),
            K::While {
                cond,
                body,
                else_block,
                ..
            } => {
                expr_sleep(cond)
                    || block_sleep(body)
                    || else_block.as_ref().is_some_and(block_sleep)
            }
            K::Fold { body, .. } => block_sleep(body),
            K::Par { lanes, .. } => lanes.iter().any(|l| expr_sleep(&l.value)),
            K::Closure { body, .. } => expr_sleep(body),
            K::Tuple(es) => es.iter().any(expr_sleep),
            K::StructLit { fields, base, .. } => {
                fields.iter().any(|f| expr_sleep(&f.value))
                    || base.as_ref().is_some_and(|b| expr_sleep(b))
            }
            K::Unary { expr, .. } | K::Cast { expr, .. } => expr_sleep(expr),
            K::Binary { lhs, rhs, .. } => expr_sleep(lhs) || expr_sleep(rhs),
            K::TryElse { expr, handler, .. } => expr_sleep(expr) || block_sleep(handler),
            K::Propagate(inner) | K::Await(inner) => expr_sleep(inner),
            K::Field { recv, .. } | K::Index { recv, .. } | K::TupleIndex { recv, .. } => {
                expr_sleep(recv)
            }
            _ => false,
        }
    }
    fn block_sleep(b: &lattice_ast::surface::Block) -> bool {
        use lattice_ast::surface::Stmt as S;
        b.stmts.iter().any(|s| match s {
            S::Let { value, .. } | S::Assign { value, .. } => expr_sleep(value),
            S::AssignPlace { value, .. } => expr_sleep(value),
            S::Return { values, .. } => values.iter().any(expr_sleep),
            S::Expr(e) | S::Value(e) => expr_sleep(e),
            _ => false,
        }) || b.tail.as_ref().is_some_and(|t| expr_sleep(t))
    }
    block_sleep(block)
}

/// Collect the targets of every `scope.spawn(f(...))` in a body (D-104
/// phase 3): those functions are segmented entries in their own right,
/// even though they are not program entries. Same syntactic walk as
/// `contains_suspending_op`; a macro-hidden spawn is simply missed
/// (the target then lowers as a sync function and the VM call refuses
/// it at run time — the safe direction).
fn collect_spawn_targets(root: &lattice_ast::surface::Block, out: &mut BTreeSet<String>) {
    fn expr(e: &lattice_ast::surface::Expr, out: &mut BTreeSet<String>) {
        use lattice_ast::surface::ExprKind as K;
        match &e.kind {
            K::Call { callee, args } => {
                expr(callee, out);
                args.iter().for_each(|a| expr(a, out));
            }
            K::MethodCall {
                recv,
                name,
                call_args,
                ..
            } => {
                if name.name == "spawn" {
                    if let Some(first) = call_args.first() {
                        if let K::Call { callee, .. } = &first.kind {
                            if let K::Path { path, .. } = &callee.kind {
                                if let Some(last) = path.segments.last() {
                                    out.insert(last.name.clone());
                                }
                            }
                        }
                    }
                }
                expr(recv, out);
                call_args.iter().for_each(|a| expr(a, out));
            }
            K::Block(b) | K::UnsafeBlock(b) => block(b, out),
            K::If {
                cond,
                then_block,
                else_block,
            } => {
                expr(cond, out);
                block(then_block, out);
                if let Some(b) = else_block {
                    expr(b, out);
                }
            }
            K::Match { scrutinee, arms } => {
                expr(scrutinee, out);
                arms.iter().for_each(|a| block(&a.body, out));
            }
            K::For { lo, hi, body, .. } => {
                expr(lo, out);
                expr(hi, out);
                block(body, out);
            }
            K::While {
                cond,
                body,
                else_block,
                ..
            } => {
                expr(cond, out);
                block(body, out);
                if let Some(b) = else_block {
                    block(b, out);
                }
            }
            K::Fold { body, .. } => block(body, out),
            K::Par { lanes, .. } => lanes.iter().for_each(|l| expr(&l.value, out)),
            K::Closure { body, .. } => expr(body, out),
            K::Tuple(es) => es.iter().for_each(|x| expr(x, out)),
            K::StructLit { fields, base, .. } => {
                fields.iter().for_each(|f| expr(&f.value, out));
                if let Some(b) = base {
                    expr(b, out);
                }
            }
            K::Unary { expr: inner, .. } | K::Cast { expr: inner, .. } => expr(inner, out),
            K::Binary { lhs, rhs, .. } => {
                expr(lhs, out);
                expr(rhs, out);
            }
            K::TryElse {
                expr: inner,
                handler,
                ..
            } => {
                expr(inner, out);
                block(handler, out);
            }
            K::Propagate(inner) | K::Await(inner) => expr(inner, out),
            K::Field { recv, .. } | K::Index { recv, .. } | K::TupleIndex { recv, .. } => {
                expr(recv, out)
            }
            _ => {}
        }
    }
    fn block(b: &lattice_ast::surface::Block, out: &mut BTreeSet<String>) {
        use lattice_ast::surface::Stmt as S;
        for stmt in &b.stmts {
            match stmt {
                S::Let { value, .. } | S::Assign { value, .. } => expr(value, out),
                S::AssignPlace { value, .. } => expr(value, out),
                S::Return { values, .. } => values.iter().for_each(|v| expr(v, out)),
                S::Expr(e) | S::Value(e) => expr(e, out),
                _ => {}
            }
        }
        if let Some(t) = &b.tail {
            expr(t, out);
        }
    }
    block(root, out);
}

#[allow(clippy::too_many_arguments)] // each parameter is one lowering input, passed explicitly
fn lower_one(
    decl: &FnDecl,
    name: &str,
    self_ty: Option<&lattice_ast::surface::Type>,
    impl_generics: Option<&lattice_ast::surface::Generics>,
    module: &[String],
    types: &TypeTable,
    macros: &SurfaceTable,
    is_entry: bool,
    spawn_targets: &BTreeSet<String>,
    binds: &crate::bind::BindTable,
    out: &mut Lowered,
) {
    let kind = if decl.is_stream {
        lattice_ast::core::FnKind::Stream
    } else if decl.chor.is_some() {
        lattice_ast::core::FnKind::Chor
    } else if (is_entry || spawn_targets.contains(name) || spawn_targets.contains(&decl.name.name))
        && self_ty.is_none()
        && contains_suspending_op(&decl.body)
    {
        // Segmented entry (D-104 phase 2): the body suspends directly, so
        // erasure cuts it into a poll function and the VM driver runs it.
        lattice_ast::core::FnKind::Async
    } else {
        lattice_ast::core::FnKind::Sync
    };
    let mut lowerer = lower::Lowerer::new(types, macros, module.to_vec(), name.to_string());
    lowerer.set_spawn_targets(spawn_targets.clone());
    lowerer.set_binds(binds.clone());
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
    // Closure bodies lowered into real Core functions (D-93) join the same
    // function list, so cost, monomorphisation and both executors treat them
    // exactly like a written function.
    out.funcs.extend(lowerer.take_closure_fns());
    out.diags.extend(lowerer.take_diags());
    out.reqs.extend(lowerer.take_requests());
    out.captures.extend(lowerer.take_captures());
    out.contract_skips.extend(lowerer.take_contract_skips());
    out.par_discards.extend(lowerer.take_par_discards());
    out.some_solved.extend(lowerer.take_some_solved());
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
surface idfn { ($name:ident) => { fn $name() -> u32 { 0 } }; }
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
