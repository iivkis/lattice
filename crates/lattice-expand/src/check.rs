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
use lattice_ast::span::Span;
use lattice_ast::surface::{FnDecl, ImplItem, Item, ItemKind, TraitItem};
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
    /// `[quality] type_budget`: the token budget of §8 `E7014/TYPE_BLOAT`
    /// (`docs/TYPES.md` §3 B). A budget, not a heuristic: it is declared in the
    /// manifest, printed in the message, and the patch the message carries is
    /// what brings the type under it.
    pub type_budget: usize,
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
    #[cfg(test)]
    fn all_diagnostics(&mut self) -> Vec<Diagnostic> {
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

/// The sys-handler keys a landed body needs (`docs/TESTABILITY.md` §2, D-119):
/// a method called on a `&Cap[k]` parameter (or on `self` in an `impl` for
/// `Cap[k]`) whose kind this expansion did not elaborate to a provider must
/// resolve to the sealed handler in `std::sys::<k>` — an `impl` for `Cap[k]`
/// over the kind's binds. No path in the calling body names that module, so
/// no ordinary consultation records its key; this scan synthesises it
/// (`std::sys::<k>::Cap::<method>`) for every such call the landed items do
/// not already resolve, and the splice lands the impl whole — or reports the
/// key missing, which is the honest answer for a kind `std::sys` does not
/// serve. In a provider instantiation the receiver elaborates to the
/// provider type and resolution is the provider's own impl, landed through
/// its constructor: nothing is synthesised, and no bind of an elaborated
/// kind is linked into the expansion that elaborated it away.
fn handler_keys(items: &[Item], types: &TypeTable) -> std::collections::BTreeSet<String> {
    use lattice_ast::surface::{ExprKind, ParamKind, Type, TypeArg, TypeKind};
    fn cap_kind(ty: &Type) -> Option<String> {
        let t = ty.strip_mode();
        let TypeKind::Path { path, args } = &t.kind else {
            return None;
        };
        if path.segments.last().map(|s| s.name.as_str()) != Some("Cap") {
            return None;
        }
        args.first().and_then(|a| match a {
            TypeArg::Type(inner) => Some(crate::types::head_name(inner)),
            _ => None,
        })
    }
    fn scan(
        f: &FnDecl,
        module: &[String],
        self_ty: Option<&Type>,
        types: &TypeTable,
        out: &mut std::collections::BTreeSet<String>,
    ) {
        let mut receivers: BTreeMap<String, (String, Type)> = BTreeMap::new();
        if let Some(st) = self_ty {
            if let Some(k) = cap_kind(st) {
                receivers.insert("self".to_string(), (k, st.clone()));
            }
        }
        for p in &f.params {
            if let ParamKind::Named { name, ty, .. } = &p.kind {
                if let Some(k) = cap_kind(ty) {
                    receivers.insert(name.name.clone(), (k, ty.clone()));
                }
            }
        }
        if receivers.is_empty() {
            return;
        }
        crate::walk::visit_block(&f.body, &mut |e| {
            let ExprKind::MethodCall { recv, name, .. } = &e.kind else {
                return;
            };
            let ExprKind::Path { path, .. } = &recv.kind else {
                return;
            };
            if path.segments.len() != 1 {
                return;
            }
            let Some((kind, ty)) = receivers.get(&path.segments[0].name) else {
                return;
            };
            if types.cap_elaboration.contains_key(kind) {
                return;
            }
            if types.method(module, ty, &name.name).is_some() {
                return;
            }
            out.insert(format!("std::sys::{kind}::Cap::{}", name.name));
        });
    }
    fn walk_items(
        items: &[Item],
        module: &mut Vec<String>,
        types: &TypeTable,
        out: &mut std::collections::BTreeSet<String>,
    ) {
        for item in items {
            match &item.kind {
                ItemKind::Mod(m) => {
                    module.push(m.name.name.clone());
                    if let Some(inner) = &m.items {
                        walk_items(inner, module, types, out);
                    }
                    module.pop();
                }
                ItemKind::Fn(f) => scan(f, module, None, types, out),
                ItemKind::Impl(im) => {
                    for it in &im.items {
                        if let ImplItem::Fn(f) = it {
                            scan(f, module, Some(&im.self_ty), types, out);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    let mut out = std::collections::BTreeSet::new();
    walk_items(items, &mut Vec::new(), types, &mut out);
    out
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
        let mut wanted: std::collections::BTreeSet<String> = ex
            .types
            .resolved_standard
            .borrow()
            .difference(&linked)
            .cloned()
            .collect();
        wanted.extend(handler_keys(&items, &ex.types).difference(&linked).cloned());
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
    let mut types = TypeTable::build(&expanded);
    // `Cap[k]` elaboration (`docs/TESTABILITY.md` §2, SPEC §4.4): the
    // roots' `provides` clauses decide, for this expansion, which concrete
    // type each `Cap[k]` *is*. Computed here, before any signature, effect
    // or lowering consults the table, so checker, lowering and the content
    // hash all see the same instantiation.
    let (elaborations, elaboration_diags) = effects::cap_elaborations(&expanded);
    types.cap_elaboration = elaborations;
    ex.diagnostics.extend(elaboration_diags);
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
    // §7.1: `unsafe` on a function. The parser accepts the keyword and the
    // checker used to ignore it, so the function was checked exactly like a
    // safe one while claiming the oracle's trust. Refuse until §7.1 has
    // semantics (D-87, DIRECTION §10.5). `is_unsafe` was previously unread.
    // The same hole existed on methods — an `unsafe` impl method (inherent
    // or trait) and an `unsafe` trait declaration both dispatched as safe
    // code — so all four sites refuse the same way now.
    fn unsafe_diag(span: Span, site: &str) -> Diagnostic {
        Diagnostic::new(
            ErrorCode::RawEscape,
            span,
            format!(
                "`unsafe` on {site} is §7.1 surface and this build has no \
                 semantics for it (D-87): the body would be checked as ordinary safe \
                 code, so the guarantee the keyword names would be claimed and not \
                 proved. Remove the keyword; safe code needs no oracle"
            ),
        )
        .with_subcode("RAW_ESCAPE")
    }
    for item in &flat_items {
        match &item.kind {
            ItemKind::Fn(f) if f.is_unsafe => {
                ex.diagnostics.push(unsafe_diag(f.span, "a function"));
            }
            ItemKind::Impl(imp) => {
                for impl_item in &imp.items {
                    if let ImplItem::Fn(f) = impl_item {
                        if f.is_unsafe {
                            ex.diagnostics.push(unsafe_diag(f.span, "an impl method"));
                        }
                    }
                }
            }
            ItemKind::Trait(t) => {
                for trait_item in &t.items {
                    if let TraitItem::Fn(sig) = trait_item {
                        if sig.is_unsafe {
                            ex.diagnostics.push(unsafe_diag(sig.span, "a trait method"));
                        }
                    }
                }
            }
            _ => {}
        }
    }

    // §4.6.3: the language has no async model — no futures, no executor, no
    // `.await`. The `async` prefix used to be parsed and silently dropped in
    // trait position (`FnSig` had no field for it), and free `async fn`s were
    // accepted as future constructors nobody could poll (D-104/D-121). Every
    // site now refuses the prefix by name instead of claiming semantics the
    // language does not have.
    fn async_trait_diag(span: Span, declaration: bool) -> Diagnostic {
        let site = if declaration {
            "a trait method"
        } else {
            "a trait impl method"
        };
        Diagnostic::new(
            ErrorCode::Name,
            span,
            format!(
                "`async` on {site} names a future type this language does \
                 not have (SPEC §4.6.3): there is no executor and no per-impl \
                 future. Declare the method sync"
            ),
        )
        .with_subcode("ASYNC_TRAIT_UNSUPPORTED")
    }
    fn async_decl_diag(span: Span) -> Diagnostic {
        Diagnostic::new(
            ErrorCode::Name,
            span,
            "`async fn` is not part of this language (SPEC §4.6.3): there \
             are no futures and no executor to poll them. Write a plain \
             `fn` — blocking I/O forms are §12.2, threads are §4.6.2",
        )
        .with_subcode("ASYNC_DECL_UNSUPPORTED")
    }
    for item in &flat_items {
        match &item.kind {
            ItemKind::Trait(t) => {
                for trait_item in &t.items {
                    if let TraitItem::Fn(sig) = trait_item {
                        if sig.is_async {
                            ex.diagnostics.push(async_trait_diag(sig.span, true));
                        }
                    }
                }
            }
            ItemKind::Impl(imp) if imp.trait_ref.is_some() => {
                for impl_item in &imp.items {
                    if let ImplItem::Fn(f) = impl_item {
                        if f.is_async {
                            ex.diagnostics.push(async_trait_diag(f.span, false));
                        }
                    }
                }
            }
            ItemKind::Fn(f) if f.is_async => {
                ex.diagnostics.push(async_decl_diag(f.span));
            }
            ItemKind::Impl(imp) if imp.trait_ref.is_none() => {
                for impl_item in &imp.items {
                    if let ImplItem::Fn(f) = impl_item {
                        if f.is_async {
                            ex.diagnostics.push(async_decl_diag(f.span));
                        }
                    }
                }
            }
            _ => {}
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
        // `provides` selects the *type* of `Cap[k]` for this expansion
        // (`docs/TESTABILITY.md` §2): the kinds a root provides count as
        // reachable for that function, because the provider value the root
        // builds and passes *is* the elaborated `&Cap[k]` — no token is
        // lifted and nothing is policed after the fact. Binds are refused
        // separately, at their call sites, by `check_bind_elaboration`.
        let mut reachable = effects::reachable_caps(decl);
        let provided = item.has_attr("test") || item.has_attr("export") || decl.name.name == "main";
        reachable.caps.extend(effects::provided_kinds(decl).caps);
        effects::check_provides(
            decl,
            &effects::ProvideContext {
                is_root: provided,
                types: &types,
            },
            &mut ex.diagnostics,
        );
        // §7.2: a bind primitive needs the sys-elaborated token; in a
        // provider instantiation of its kind there is none to reach.
        effects::check_bind_elaboration(
            decl,
            &types.cap_elaboration,
            &bind_effs,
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
    // Closure bodies lowered inside this function are functions of the same
    // program (D-93): they join the function list here, where every consumer
    // (obligations, monomorphisation, erasure, both executors) already looks.
    out.funcs.extend(lowerer.take_closures());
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
