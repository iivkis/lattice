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
use crate::macros::MacroTable;
use crate::name::{self, ModuleTree};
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
    /// (`docs/TYPES.md` §3 B). A budget, not a heuristic: it is declared in the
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
    let (macro_table, macro_diags) = MacroTable::collect(&kept);
    ex.diagnostics.extend(macro_diags);
    let mut expanded = macro_table.expand_items(&kept, &mut ex.diagnostics);
    // Expression-level invocations are expanded where they are lowered.
    expanded.retain(|i| !matches!(&i.kind, ItemKind::Macro(_) | ItemKind::Syntax(_)));

    // 2b. `type` aliases expand before anything looks at a type (§3 B
    // `docs/TYPES.md`): a name for a type is that type, so the name may not
    // reach the type table, the lowering or the content hash — that is what
    // makes "introducing a name does not change the program" checkable.
    crate::alias::expand(&mut expanded);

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

    // 4c. `docs/AI.md` stage B: a declared `time`/`work` bound may not ignore an
    // input that bounds a loop. The claim is asymptotic, so a bound that does not
    // grow with the parameter is false for a large enough argument whatever the
    // unit of `time` is — the one case that needs no unit to decide (D-109).
    ex.diagnostics.extend(crate::cost::check_items(&flat_items));
    // §4.7: a trait method's declared cost is the contract boundary; an
    // impl's declared bound must fit inside it (`impl_cost_fits_trait`).
    let derived = derived_impl_pairs(&flat_items);
    impl_cost_fits_trait(
        &flat_items,
        &types,
        config.providers_strict,
        &derived,
        &mut ex.diagnostics,
    );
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
        // provider trait (`docs/TESTABILITY.md` §2a).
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
        CostDim::Model => "model",
    }
}

/// A declared cost bound linearised over atoms:
/// `constant + Σ coeff·atom`, coefficients nonzero. Atom keys are rendered
/// texts with parameter positions substituted (`#<index>`), so a trait bound
/// and an impl bound written over differently-named parameters still meet
/// atom for atom. Anything the lineariser cannot decompose — a product of
/// two non-constants, a call, a division — is one opaque atom keyed by its
/// whole rewritten text (the shape Lean's `omega` takes from Pugh's Omega
/// test, 1991: linearise what is linear, atomise the rest).
struct LinBound {
    constant: i128,
    terms: BTreeMap<String, i128>,
}

impl LinBound {
    fn constant(v: i128) -> Self {
        LinBound {
            constant: v,
            terms: BTreeMap::new(),
        }
    }

    fn add_term(&mut self, key: String, coeff: i128) -> Option<()> {
        let entry = self.terms.entry(key.clone()).or_insert(0);
        *entry = entry.checked_add(coeff)?;
        if *entry == 0 {
            self.terms.remove(&key);
        }
        Some(())
    }

    fn absorb(&mut self, other: LinBound, sign: i128) -> Option<()> {
        self.constant = self
            .constant
            .checked_add(other.constant.checked_mul(sign)?)?;
        let LinBound { terms, .. } = other;
        for (key, coeff) in terms {
            self.add_term(key, coeff.checked_mul(sign)?)?;
        }
        Some(())
    }

    fn scale(&mut self, k: i128) -> Option<()> {
        self.constant = self.constant.checked_mul(k)?;
        for coeff in self.terms.values_mut() {
            *coeff = coeff.checked_mul(k)?;
        }
        self.terms.retain(|_, c| *c != 0);
        Some(())
    }
}

/// Parameter name → position over the whole parameter list (self included),
/// for position-based atom keys.
fn param_positions(params: &[Param]) -> BTreeMap<String, usize> {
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

fn atom_bound(expr: &Expr, positions: &BTreeMap<String, usize>) -> LinBound {
    let key = crate::lower::expr_text(&rewrite_param_positions(expr, positions));
    let mut terms = BTreeMap::new();
    terms.insert(key, 1);
    LinBound { constant: 0, terms }
}

/// Linearise a bound expression; `None` only for shapes with no integer
/// reading (a non-integer literal, overflow) — everything else either
/// decomposes or becomes an atom.
fn linearize_bound(expr: &Expr, positions: &BTreeMap<String, usize>) -> Option<LinBound> {
    match &expr.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(LinBound::constant(*value)),
        ExprKind::Binary {
            op: BinOp::Add,
            lhs,
            rhs,
        } => {
            let mut l = linearize_bound(lhs, positions)?;
            l.absorb(linearize_bound(rhs, positions)?, 1)?;
            Some(l)
        }
        ExprKind::Binary {
            op: BinOp::Sub,
            lhs,
            rhs,
        } => {
            let mut l = linearize_bound(lhs, positions)?;
            l.absorb(linearize_bound(rhs, positions)?, -1)?;
            Some(l)
        }
        ExprKind::Binary {
            op: BinOp::Mul,
            lhs,
            rhs,
        } => {
            let l = linearize_bound(lhs, positions)?;
            let r = linearize_bound(rhs, positions)?;
            if l.terms.is_empty() {
                let mut r = r;
                r.scale(l.constant)?;
                Some(r)
            } else if r.terms.is_empty() {
                let mut l = l;
                l.scale(r.constant)?;
                Some(l)
            } else {
                Some(atom_bound(expr, positions))
            }
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => {
            let mut p = linearize_bound(expr, positions)?;
            p.scale(-1)?;
            Some(p)
        }
        _ => Some(atom_bound(expr, positions)),
    }
}

/// Decide `impl ≤ trait` for one dimension over independent nonnegative
/// atoms. Returns `Some((clause, counterexample))` only on a witness: a
/// constant margin (witnessed at zero inputs) or a coefficient margin
/// (witnessed by sending that atom to infinity — the one-inequality case
/// of Farkas' lemma over `x ≥ 0`). `None` covers both "fits" and "the
/// comparison is not decided here" — the caller refuses only on a witness,
/// never on a guess. Atoms are compared as independent quantities (the
/// `omega` convention), so a bound mixing correlated atoms can still be
/// refused although it fits on every realizable input; `requires` clauses
/// are not consulted. Both are named in D-119.
fn bound_witness(
    ib: &CostBound,
    tb: &CostBound,
    impl_params: &[Param],
    trait_params: &[Param],
    dim_name: &str,
) -> Option<(String, String)> {
    let impl_pos = param_positions(impl_params);
    let trait_pos = param_positions(trait_params);
    let li = linearize_bound(&ib.expr, &impl_pos)?;
    let lt = linearize_bound(&tb.expr, &trait_pos)?;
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
    if li.constant > lt.constant {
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
    let mut keys: BTreeSet<&String> = BTreeSet::new();
    keys.extend(li.terms.keys());
    keys.extend(lt.terms.keys());
    for key in keys {
        let ci = li.terms.get(key).copied().unwrap_or(0);
        let ct = lt.terms.get(key).copied().unwrap_or(0);
        if ci > ct {
            let shown = display(key);
            return Some((
                format!(
                    "for large `{shown}`: the impl's coefficient {ci} exceeds the trait's {ct}"
                ),
                format!("{shown} unbounded: the impl's `{dim_name}` outgrows the trait's promise"),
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
/// * both bounds linearise — compared coefficient-wise over independent
///   nonnegative atoms (`=` reads as its upper bound on both sides:
///   exactness is checked nowhere (D-109) and the safety direction is `≤`);
/// * anything that does not linearise, or overflows — not decided. The
///   refusal needs a witness (a constant margin or a coefficient margin),
///   so an undecidable pair passes and the remainder is named in D-119
///   rather than filled with a syntactic guess.
///
/// Declared-vs-declared comparison needs no unit: both claims are read in
/// the same declared-cost language whatever `time` finally measures. The
/// unit question (D-01) blocks declared-vs-body checking, which is a
/// different, still-open pass.
///
/// An impl declaring nothing on a dimension the trait bounds is accepted in
/// the open profile — the status quo, and how every derived impl is written
/// (the generator synthesises its costs per §12.2 instead of declaring
/// them). Under `[quality] providers = "strict"` the omission is refused for
/// hand-written impls: strict is where a declaration must match the contract
/// it signs (the trait side is enforced there too — `effects::check_provides`
/// for provider traits). A contradiction between two declarations is wrong
/// in any profile, so the widening refusal is unconditional; the omission
/// refusal is strict-only, because omission is the corpus-wide norm.
fn impl_cost_fits_trait(
    items: &[Item],
    types: &TypeTable,
    strict: bool,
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
        let is_derived = derived.contains(&(owner.clone(), trait_name.to_string()));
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
                match impl_bound {
                    Some(ib) => {
                        if let Some((clause, counterexample)) =
                            bound_witness(ib, tb, &decl.params, &tsig.params, dim_name)
                        {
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
                    None if strict && !is_derived => {
                        let mut diagnostic = Diagnostic::new(
                            ErrorCode::Cost,
                            decl.name.span,
                            format!(
                                "`{owner}::{}` declares no `{dim_name}` bound, but                                  `{trait_name}::{}` promises `{dim_name} {trait_op}                                  {trait_text}`: under `[quality] providers = \"strict\"`                                  an impl must declare every bound its trait declares, so                                  the contract callers budget against is the one the impl                                  signed (§4.7)",
                                decl.name.name, decl.name.name
                            ),
                        )
                        .with_subcode("IMPL_COST_MISSING");
                        diagnostic.goal = Some(format!(
                            "`{owner}::{}` must declare a `{dim_name}` bound fitting the trait",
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
