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
use crate::field_expand;
use crate::gates::{self, CrateShape};
use crate::lower::{self, Lowered};
use crate::macros::MacroTable;
use crate::name::{self, ModuleTree};
use crate::types::TypeTable;
use crate::visibility;
use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::manifest::QualityProfile;
use lattice_ast::span::Span;
use lattice_ast::surface::{ExprKind, FnDecl, ImplItem, Item, ItemKind, TraitItem};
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
    /// Force the `Cap[k]` elaboration of every `expand_once` round instead
    /// of collecting it from the roots' `provides` clauses. `expand_module`
    /// uses this twice: with the empty map for the stdlib-linking probe
    /// rounds (sys elaboration splices a superset of the handler bodies and
    /// emits no elaboration-conflict findings to discard), and with one
    /// root-selected map per instantiation when roots disagree (per-root
    /// elaboration, SPEC §4.4). `None` is the whole-expansion collector,
    /// [`effects::cap_elaborations`].
    pub elaboration_override:
        Option<std::collections::BTreeMap<String, lattice_ast::surface::Type>>,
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
            elaboration_override: None,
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
        if receivers.is_empty() && !types.cap_elaboration.contains_key("stdio") {
            return;
        }
        crate::walk::visit_block(&f.body, &mut |e| {
            // A `print!`/`println!` write lowers to the reachable
            // elaborated provider's `Stdio::write_to` (see
            // `lower::fmt_stdio_cap`); in the sys instantiation it stays
            // the builtin write, which needs no handler body. The
            // provider impl is demanded here because no method-call node
            // names it — the macro is the only call site.
            if let ExprKind::MacroCall { name, .. } = &e.kind {
                if matches!(
                    name.name.as_str(),
                    "print" | "println" | "eprint" | "eprintln"
                ) {
                    if let Some(provider) = types.cap_elaboration.get("stdio") {
                        let head = crate::types::head_name(provider);
                        if let Some(sig) = types.impl_methods.get(&format!("{head}::write_to")) {
                            out.insert(sig.symbol.clone());
                        }
                    }
                }
                return;
            }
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
///
/// The roots' `provides` clauses are read per root
/// (`effects::root_elaborations`) *before* any linking: one distinct map
/// (or a within-root conflict, which has no map of its own) is the
/// historical single instantiation, linking rounds and all. Genuinely
/// different maps mean the expansion is instantiated once per map — each
/// instantiation filters the items to its roots and runs its own linking
/// loop under its own elaboration (`instantiate_per_root`). Linking cannot
/// be shared across instantiations: handler-key synthesis deliberately
/// skips the sys handler bodies of elaborated kinds, and splicing them in
/// anyway (a sys-elaboration probe) changes what this instantiation's
/// bare-name bind table and name resolution see.
pub fn expand_module(items: &[Item], config: &ExpandConfig) -> Expansion {
    let (roots, conflicts) = effects::root_elaborations(items);
    let mut maps: Vec<std::collections::BTreeMap<String, lattice_ast::surface::Type>> = Vec::new();
    for root in &roots {
        if !maps
            .iter()
            .any(|m| effects::elaboration_key(m) == effects::elaboration_key(&root.map))
        {
            maps.push(root.map.clone());
        }
    }
    // Deterministic instantiation order: the sys (empty) map first, then by
    // rendered key. Instantiation 0 keeps its symbols unprefixed.
    maps.sort_by(|a, b| {
        let (ka, kb) = (effects::elaboration_key(a), effects::elaboration_key(b));
        kb.is_empty().cmp(&ka.is_empty()).then_with(|| ka.cmp(&kb))
    });
    if !conflicts.is_empty() || maps.len() <= 1 {
        return expand_linked(items.to_vec(), config);
    }
    instantiate_per_root(items, config, roots, maps)
}

/// The linking fixed point over one elaboration: expand, splice the bodies
/// the round consulted, repeat. A key with no body to link is reported once
/// (`STDLIB_UNLINKED`, beside the findings of the round that consulted it)
/// and linking stops there.
/// The demanded keys not yet linked. A trait symbol and the base key the
/// handler synthesis lands (`std::sys::clock::Cap::wall` vs
/// `...::wall@Clock`) name the same impl item — `splice` strips the
/// `@Trait` suffix when matching — so either form in `linked` satisfies
/// the other without a second splice of a body that is already there.
fn unlinked(
    wanted: &std::collections::BTreeSet<String>,
    linked: &std::collections::BTreeSet<String>,
) -> std::collections::BTreeSet<String> {
    fn base(key: &str) -> &str {
        key.split('@').next().unwrap_or(key)
    }
    let bases: std::collections::BTreeSet<&str> = linked.iter().map(|k| base(k)).collect();
    wanted
        .iter()
        .filter(|k| !bases.contains(base(k)))
        .cloned()
        .collect()
}

fn expand_linked(mut items: Vec<Item>, config: &ExpandConfig) -> Expansion {
    let mut linked: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    // Demand rounds: grow `items` to the linking fixpoint by lowering only
    // the bodies each splice adds. Demands are recorded against signatures,
    // which the type table has in full from the first round, so a body
    // lowered once names everything it will ever name — re-lowering the
    // whole program per round (the old fixed point) repeated that work for
    // every round the demand graph is deep. The validating expansion in
    // the outer loop is the old loop's round unchanged; if it still names
    // an unlinked body, its splice feeds the next demand phase, which
    // lowers only the newcomers.
    let mut missing: Vec<String> = Vec::new();
    let mut lowered_names: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    loop {
        if missing.is_empty() {
            let mut demand_cfg = config.clone();
            demand_cfg.policy = false;
            loop {
                let ex = expand_once(&items, &demand_cfg, Some(&lowered_names));
                lowered_names.extend(ex.lowered.funcs.iter().map(|f| f.name.clone()));
                let mut wanted = unlinked(&ex.types.resolved_standard.borrow(), &linked);
                wanted.extend(unlinked(&handler_keys(&items, &ex.types), &linked));
                if wanted.is_empty() {
                    break;
                }
                // Marked before the splice: a key with no body to link is
                // reported once and never retried, `splice` says which ones
                // those are.
                linked.extend(wanted.iter().cloned());
                missing = crate::stdlib_link::splice(&mut items, &wanted);
                if !missing.is_empty() {
                    break;
                }
            }
        }
        let mut ex = expand_once(&items, config, None);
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
        let mut wanted = unlinked(&ex.types.resolved_standard.borrow(), &linked);
        wanted.extend(unlinked(&handler_keys(&items, &ex.types), &linked));
        if wanted.is_empty() {
            return ex;
        }
        // Marked before the splice: a key with no body to link is reported
        // once and never retried, `splice` says which ones those are.
        linked.extend(wanted.iter().cloned());
        missing = crate::stdlib_link::splice(&mut items, &wanted);
    }
}

/// Per-root instantiation (SPEC §4.4, `docs/TESTABILITY.md` §2 rule 4):
/// `Cap[k]` is resolved per root, so two roots elaborating one kind to
/// different providers are two instantiations of one expansion, not a
/// conflict. Each distinct root map gets its own filtering + linking loop
/// over the as-written items: filtering sees only its own roots and the
/// free functions reachable from them (a helper that constructs a provider
/// value type-checks only under the map that elaborates its call), and the
/// Core programs are merged with the later instantiations' non-root
/// symbols prefixed so monomorphisation and erasure see distinct names
/// while entry lookup by root name is unchanged.
fn instantiate_per_root(
    items: &[Item],
    config: &ExpandConfig,
    roots: Vec<effects::RootElaboration>,
    maps: Vec<std::collections::BTreeMap<String, lattice_ast::surface::Type>>,
) -> Expansion {
    let all_roots: std::collections::BTreeSet<String> =
        roots.iter().map(|r| r.root.clone()).collect();
    let mut insts: Vec<(Expansion, Vec<String>)> = Vec::new();
    for map in &maps {
        let key = effects::elaboration_key(map);
        let inst_roots: Vec<String> = roots
            .iter()
            .filter(|r| effects::elaboration_key(&r.map) == key)
            .map(|r| r.root.clone())
            .collect();
        let elaborated_kinds: std::collections::BTreeSet<String> = map.keys().cloned().collect();
        let filtered = filter_for_instantiation(items, &inst_roots, &all_roots, &elaborated_kinds);
        let mut cfg = config.clone();
        cfg.elaboration_override = Some(map.clone());
        let ex = expand_linked(filtered, &cfg);
        insts.push((ex, inst_roots));
    }
    merge_instantiations(insts, config)
}

/// The items one instantiation is checked and lowered under: its own roots,
/// every non-function item (types and impls are the resolution tables, kept
/// whole), and the free functions reachable from the roots through the
/// approximate call graph. Reachability is over-approximate in the safe
/// direction (a method call edges to every same-named method); where the
/// graph cannot see a call — a macro invocation body, a trait default body
/// — pruning is abandoned and only the other roots are removed, which is
/// the part that must hold for the elaboration to be meaningful at all. A
/// root of another instantiation called as an ordinary function is removed
/// with its map and resolves to nothing here: roots calling roots across
/// instantiations is not a shape the per-root model admits.
/// Whether `imp` is the sys handler impl on the token (`impl Trait for
/// Cap[k]`) for a kind this instantiation elaborates to a provider: there
/// the sys borrowing of the kind does not exist, the handler's bodies are
/// written against the sealed substrate beside them, and keeping the impl
/// would re-check that substrate under the provider's map (bind calls
/// becoming `CAP_MISSING`, substrate calls becoming unknown names).
fn is_cap_impl_for(
    imp: &lattice_ast::surface::ImplDecl,
    kinds: &std::collections::BTreeSet<String>,
) -> bool {
    use lattice_ast::surface::{TypeArg, TypeKind};
    let ty = match &imp.self_ty.kind {
        TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } => inner,
        _ => &imp.self_ty,
    };
    if let TypeKind::Path { path, args } = &ty.kind {
        if path.segments.last().map(|s| s.name.as_str()) == Some("Cap") {
            if let Some(TypeArg::Type(arg)) = args.first() {
                return kinds.contains(&crate::types::head_name(arg));
            }
        }
    }
    false
}

fn filter_for_instantiation(
    items: &[Item],
    inst_roots: &[String],
    all_roots: &std::collections::BTreeSet<String>,
    elaborated_kinds: &std::collections::BTreeSet<String>,
) -> Vec<Item> {
    let graph = build_call_graph(items, elaborated_kinds);
    let keep: std::collections::BTreeSet<String> = if graph.saw_macro {
        all_roots
            .iter()
            .filter(|r| !inst_roots.contains(r))
            .cloned()
            .collect()
    } else {
        let mut reach = std::collections::BTreeSet::new();
        let mut stack: Vec<usize> = inst_roots
            .iter()
            .filter_map(|r| graph.free.get(r).copied())
            .chain(graph.seeds.iter().copied())
            .collect();
        while let Some(node) = stack.pop() {
            if reach.insert(node) {
                stack.extend(graph.edges[node].iter().copied());
            }
        }
        reach
            .iter()
            .filter_map(|&n| graph.symbols.get(n).cloned().flatten())
            .collect()
    };
    fn qualified(module: &[String], name: &str) -> String {
        if module.is_empty() {
            name.to_string()
        } else {
            format!("{}::{name}", module.join("::"))
        }
    }
    struct InstFilter<'a> {
        /// Free functions to drop when `keep_all_but` (the other roots).
        drop: &'a std::collections::BTreeSet<String>,
        keep_all_but: bool,
        /// Free functions to keep when not `keep_all_but` (the reachable set).
        keep: &'a std::collections::BTreeSet<String>,
        elaborated_kinds: &'a std::collections::BTreeSet<String>,
    }
    fn rebuild(items: &[Item], module: &mut Vec<String>, filter: &InstFilter) -> Vec<Item> {
        let mut out = Vec::new();
        for item in items {
            match &item.kind {
                ItemKind::Fn(decl) => {
                    let q = qualified(module, &decl.name.name);
                    let keep_it = if filter.keep_all_but {
                        !filter.drop.contains(&q)
                    } else {
                        filter.keep.contains(&q)
                    };
                    if keep_it {
                        out.push(item.clone());
                    }
                }
                ItemKind::Impl(imp) => {
                    if !is_cap_impl_for(imp, filter.elaborated_kinds) {
                        out.push(item.clone());
                    }
                }
                ItemKind::Mod(m) => {
                    let mut it = item.clone();
                    if let (Some(inner), ItemKind::Mod(mm)) = (&m.items, &mut it.kind) {
                        module.push(m.name.name.clone());
                        let inner = rebuild(inner, module, filter);
                        module.pop();
                        mm.items = Some(inner);
                    }
                    out.push(it);
                }
                _ => out.push(item.clone()),
            }
        }
        out
    }
    if graph.saw_macro {
        rebuild(
            items,
            &mut Vec::new(),
            &InstFilter {
                drop: &keep,
                keep_all_but: true,
                keep: &keep,
                elaborated_kinds,
            },
        )
    } else {
        rebuild(
            items,
            &mut Vec::new(),
            &InstFilter {
                drop: &std::collections::BTreeSet::new(),
                keep_all_but: false,
                keep: &keep,
                elaborated_kinds,
            },
        )
    }
}

struct CallGraph {
    edges: Vec<std::collections::BTreeSet<usize>>,
    /// Qualified free-function symbol per node (`None` for impl methods).
    symbols: Vec<Option<String>>,
    /// Qualified free-function symbol → node.
    free: BTreeMap<String, usize>,
    /// Nodes a `const` initializer names — always reachable.
    seeds: Vec<usize>,
    /// A call shape the graph cannot see (macro body, trait default body):
    /// the caller keeps every function but the other roots.
    saw_macro: bool,
}

/// The approximate call graph of an item list: free functions and impl
/// methods are nodes; a path expression edges to the free function it names
/// (qualified, module-relative, or bare in its own module) and to same-named
/// `Owner::method` impl methods; a method call edges to every impl method
/// of that name. Over-approximation only ever keeps a function longer.
fn build_call_graph(
    items: &[Item],
    elaborated_kinds: &std::collections::BTreeSet<String>,
) -> CallGraph {
    // (module, body) per node, in collection order.
    struct GraphBuilder {
        bodies: Vec<(Vec<String>, lattice_ast::surface::Block)>,
        symbols: Vec<Option<String>>,
        free: BTreeMap<String, usize>,
        free_bare: BTreeMap<(Vec<String>, String), usize>,
        methods: Vec<(String, String, usize)>,
        const_exprs: Vec<(Vec<String>, lattice_ast::surface::Expr)>,
        saw_macro: bool,
        elaborated_kinds: std::collections::BTreeSet<String>,
    }
    impl GraphBuilder {
        fn walk(&mut self, items: &[Item], module: &mut Vec<String>) {
            for item in items {
                match &item.kind {
                    ItemKind::Fn(decl) => {
                        let q = if module.is_empty() {
                            decl.name.name.clone()
                        } else {
                            format!("{}::{}", module.join("::"), decl.name.name)
                        };
                        let node = self.bodies.len();
                        self.free.insert(q.clone(), node);
                        self.free_bare
                            .insert((module.clone(), decl.name.name.clone()), node);
                        self.symbols.push(Some(q));
                        self.bodies.push((module.clone(), decl.body.clone()));
                    }
                    ItemKind::Impl(imp) => {
                        if is_cap_impl_for(imp, &self.elaborated_kinds) {
                            continue;
                        }
                        let owner = lattice_expand_head(&imp.self_ty);
                        for it in &imp.items {
                            if let ImplItem::Fn(decl) = it {
                                let node = self.bodies.len();
                                self.methods
                                    .push((owner.clone(), decl.name.name.clone(), node));
                                self.symbols.push(None);
                                self.bodies.push((module.clone(), decl.body.clone()));
                            }
                        }
                    }
                    ItemKind::Trait(t) => {
                        for it in &t.items {
                            if let TraitItem::Fn(sig) = it {
                                if sig.body.is_some() {
                                    self.saw_macro = true;
                                }
                            }
                        }
                    }
                    ItemKind::Const(c) => {
                        self.const_exprs.push((module.clone(), c.value.clone()));
                    }
                    ItemKind::Macro(_) | ItemKind::Syntax(_) => {
                        self.saw_macro = true;
                    }
                    ItemKind::Mod(m) => {
                        if let Some(inner) = &m.items {
                            module.push(m.name.name.clone());
                            self.walk(inner, module);
                            module.pop();
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    let mut builder = GraphBuilder {
        bodies: Vec::new(),
        symbols: Vec::new(),
        free: BTreeMap::new(),
        free_bare: BTreeMap::new(),
        methods: Vec::new(),
        const_exprs: Vec::new(),
        saw_macro: false,
        elaborated_kinds: elaborated_kinds.clone(),
    };
    builder.walk(items, &mut Vec::new());
    let GraphBuilder {
        bodies,
        symbols,
        free,
        free_bare,
        methods,
        const_exprs,
        mut saw_macro,
        ..
    } = builder;

    fn resolve_into(
        segs: &[String],
        module: &[String],
        free: &BTreeMap<String, usize>,
        free_bare: &BTreeMap<(Vec<String>, String), usize>,
        methods: &[(String, String, usize)],
        out: &mut Vec<usize>,
    ) {
        if segs.is_empty() {
            return;
        }
        if let Some(n) = free.get(&segs.join("::")) {
            out.push(*n);
        }
        if !module.is_empty() {
            let mut cand = module.to_vec();
            cand.extend(segs.iter().cloned());
            if let Some(n) = free.get(&cand.join("::")) {
                out.push(*n);
            }
        }
        if segs.len() == 1 {
            if let Some(n) = free_bare.get(&(module.to_vec(), segs[0].clone())) {
                out.push(*n);
            }
        }
        if segs.len() >= 2 {
            let owner = &segs[segs.len() - 2];
            let method = &segs[segs.len() - 1];
            for (o, m, n) in methods {
                if o == owner && m == method {
                    out.push(*n);
                }
            }
        }
    }

    let mut edges: Vec<std::collections::BTreeSet<usize>> =
        vec![std::collections::BTreeSet::new(); bodies.len()];
    let mut scan =
        |module: &[String], block: &lattice_ast::surface::Block, out: &mut Vec<usize>| {
            crate::walk::visit_block(block, &mut |expr| match &expr.kind {
                ExprKind::Path { path, .. } => {
                    let segs: Vec<String> = path.segments.iter().map(|s| s.name.clone()).collect();
                    resolve_into(&segs, module, &free, &free_bare, &methods, out);
                }
                ExprKind::MethodCall { name, .. } => {
                    for (_, m, n) in &methods {
                        if m == &name.name {
                            out.push(*n);
                        }
                    }
                }
                ExprKind::MacroCall { .. } => {
                    saw_macro = true;
                }
                _ => {}
            });
        };
    for (node, (module, body)) in bodies.iter().enumerate() {
        let mut targets = Vec::new();
        scan(module, body, &mut targets);
        edges[node].extend(targets);
    }
    // Every kept impl block is lowered whole, so its methods' callees are
    // reachable by construction — seeding them keeps a kept impl's bodies
    // from calling into pruned functions. (The dropped `Cap[k]` handler
    // impls never became nodes.)
    let mut seeds: Vec<usize> = methods.iter().map(|m| m.2).collect();
    for (module, expr) in &const_exprs {
        crate::walk::visit_expr(expr, &mut |e| {
            if let ExprKind::Path { path, .. } = &e.kind {
                let segs: Vec<String> = path.segments.iter().map(|s| s.name.clone()).collect();
                resolve_into(&segs, module, &free, &free_bare, &methods, &mut seeds);
            }
        });
    }
    CallGraph {
        edges,
        symbols,
        free,
        seeds,
        saw_macro,
    }
}

/// Merge per-instantiation expansions into one. Instantiation 0 keeps its
/// symbols; later instantiations have every non-root function prefixed
/// (`inst{n}$name`) — direct-call and closure targets rewritten to match,
/// signature aliases registered under the prefixed names so
/// monomorphisation finds them. (Hash call targets, where they occur, still
/// match the stored pre-rename hash, which differs exactly where the
/// elaborated signature does.) Diagnostics from the rounds are concatenated
/// and exact duplicates dropped — the same finding in shared items is
/// reported once, an elaboration-specific finding once per instantiation
/// that produces it.
fn merge_instantiations(insts: Vec<(Expansion, Vec<String>)>, config: &ExpandConfig) -> Expansion {
    use lattice_ast::core::Op;
    let item_lists: Vec<Vec<Item>> = insts.iter().map(|(ex, _)| ex.items.clone()).collect();
    let mut iter = insts.into_iter();
    let (mut base, _) = iter.next().expect("at least two instantiations");
    for (idx, (ex, roots)) in iter.enumerate() {
        let prefix = format!("inst{}$", idx + 1);
        let root_set: std::collections::BTreeSet<&str> = roots.iter().map(|s| s.as_str()).collect();
        let mut rename: BTreeMap<String, String> = BTreeMap::new();
        for f in &ex.lowered.funcs {
            if !root_set.contains(f.name.as_str()) {
                rename.insert(f.name.clone(), format!("{prefix}{}", f.name));
            }
        }
        let mut funcs = ex.lowered.funcs;
        for f in &mut funcs {
            if let Some(n) = rename.get(&f.name) {
                f.name = n.clone();
            }
            for region in &mut f.regions {
                for instr in &mut region.instrs {
                    // Direct calls travel by name (`Builtin`), closure builds
                    // by target name; both must follow the prefix or they
                    // name a function this instantiation renamed away (the
                    // VM's `no such function`). Hash targets, where they
                    // occur, still match the stored pre-rename hash.
                    match &mut instr.op {
                        Op::MakeClosure { target } => {
                            if let Some(n) = rename.get(target.as_str()) {
                                *target = n.clone();
                            }
                        }
                        Op::Call {
                            target: lattice_ast::core::CallTarget::Builtin(name),
                            ..
                        } => {
                            if let Some(n) = rename.get(name.as_str()) {
                                *name = n.clone();
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        base.lowered.funcs.extend(funcs);
        for (name, sig) in &ex.types.functions {
            match rename.get(name) {
                Some(new) => {
                    let mut s = sig.clone();
                    s.symbol = new.clone();
                    base.types.functions.insert(new.clone(), s);
                }
                None => {
                    base.types
                        .functions
                        .entry(name.clone())
                        .or_insert_with(|| sig.clone());
                }
            }
        }
        for mut req in ex.lowered.reqs {
            if let Some(n) = rename.get(&req.function) {
                req.function = n.clone();
            }
            base.lowered.reqs.push(req);
        }
        for (name, cert) in ex.lowered.captures {
            let n = rename.get(&name).cloned().unwrap_or(name);
            base.lowered.captures.push((n, cert));
        }
        for (name, skip) in ex.lowered.contract_skips {
            let n = rename.get(&name).cloned().unwrap_or(name);
            base.lowered.contract_skips.push((n, skip));
        }
        base.lowered.par_discards.extend(ex.lowered.par_discards);
        for (name, eff) in ex.effects {
            base.effects.insert(name, eff);
        }
        base.effect_certs.extend(ex.effect_certs);
        for (kind, provider) in ex.types.cap_elaboration {
            base.types.cap_elaboration.entry(kind).or_insert(provider);
        }
        base.diagnostics.extend(ex.diagnostics);
        base.policy.extend(ex.policy);
    }
    // The merged item list is the union of the instantiations' (modules
    // merged recursively, other items deduplicated by kind/name/span), and
    // the name tree is rebuilt from it: consumers that walk items for roots
    // (`lat test` case discovery) must see every instantiation's roots. The
    // macro table stays instantiation 0's — macro definitions are kept by
    // every instantiation's filter.
    let merged_items = merge_item_lists(item_lists);
    let mut tree_diags = Vec::new();
    base.tree = name::collect(&merged_items, &[], &mut tree_diags);
    base.items = merged_items;
    dedup_diagnostics(&mut base.diagnostics);
    // Policy gates run once, here, over the merged program: their
    // reachability roots are all roots of all instantiations (a per-
    // instantiation run flags what only another instantiation's root
    // reaches). The per-instantiation type-form and `par` findings were
    // concatenated above and survive deduplication.
    if config.policy {
        let found = gates::run(&base.items, &base.tree, &base.types, &config.shape);
        base.policy.extend(found);
    }
    dedup_diagnostics(&mut base.policy);
    base.policy.sort_by(|a, b| {
        a.code
            .precedence()
            .cmp(&b.code.precedence())
            .then(a.span.start.cmp(&b.span.start))
            .then(a.message.cmp(&b.message))
    });
    base
}

fn merge_item_lists(lists: Vec<Vec<Item>>) -> Vec<Item> {
    fn key(item: &Item) -> String {
        format!(
            "{:?}|{}|{}|{}",
            std::mem::discriminant(&item.kind),
            item.name().unwrap_or_default(),
            item.span.start,
            item.span.end
        )
    }
    fn merge_into(out: &mut Vec<Item>, items: Vec<Item>) {
        for item in items {
            if let ItemKind::Mod(m) = &item.kind {
                let existing = out
                    .iter_mut()
                    .find(|e| matches!(&e.kind, ItemKind::Mod(mm) if mm.name.name == m.name.name));
                if let Some(existing) = existing {
                    if let (Some(inner), ItemKind::Mod(mm)) = (&m.items, &mut existing.kind) {
                        let mut children = mm.items.take().unwrap_or_default();
                        merge_into(&mut children, inner.clone());
                        mm.items = Some(children);
                    }
                    continue;
                }
                out.push(item);
                continue;
            }
            let k = key(&item);
            if !out.iter().any(|e| key(e) == k) {
                out.push(item);
            }
        }
    }
    let mut out = Vec::new();
    for list in lists {
        merge_into(&mut out, list);
    }
    out
}

fn dedup_diagnostics(diags: &mut Vec<Diagnostic>) {
    let mut seen = std::collections::BTreeSet::new();
    diags.retain(|d| {
        seen.insert(format!(
            "{:?}|{:?}|{}|{}|{}|{}|{}",
            d.code,
            d.subcode,
            d.file,
            d.span.start,
            d.span.end,
            d.message,
            d.goal.as_deref().unwrap_or("")
        ))
    });
}

fn expand_once(
    items: &[Item],
    config: &ExpandConfig,
    // `Some(names)` is a demand round (`expand_linked`): lower only the
    // functions whose symbol is not in `names`, and skip the bind-certificates
    // stage — the round exists to discover what the newly spliced bodies
    // name, and its diagnostics are discarded. `None` is the full expansion.
    demand: Option<&std::collections::BTreeSet<String>>,
) -> Expansion {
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

    // 1c. `field` expansion (`docs/SIMULATION.md` §4.1): a field becomes a
    // struct of `Arr[T, N]` columns; its edge policy and radius are kept
    // aside for the `step` lowering and attached to the type table below.
    let mut field_infos: Vec<(String, crate::types::FieldInfo)> = Vec::new();
    let kept = field_expand::expand_fields(
        &kept,
        &mut Vec::new(),
        &mut ex.diagnostics,
        &mut field_infos,
    );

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
    for (name, info) in field_infos {
        types.field_infos.insert(name, info);
    }
    // `Cap[k]` elaboration (`docs/TESTABILITY.md` §2, SPEC §4.4): the
    // roots' `provides` clauses decide, for this expansion, which concrete
    // type each `Cap[k]` *is*. Computed here, before any signature, effect
    // or lowering consults the table, so checker, lowering and the content
    // hash all see the same instantiation.
    let (elaborations, elaboration_diags) = match &config.elaboration_override {
        Some(map) => (map.clone(), Vec::new()),
        None => effects::cap_elaborations(&expanded),
    };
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
        let answer = if demand.is_none()
            && config.preflight
            && block.header.as_deref() != Some("none")
        {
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
    // `profile = strict` for test roots (TESTABILITY §2 rule 6): a `#[test]`
    // root that reaches a kind it does not provide is refused with the
    // elaboration's own `E3005/UNPROVIDED`, here, over this instantiation's
    // own reachability — a sys test under strict is not representable. Under
    // `standard` the sys instantiation stays the announced integration-test
    // choice and nothing is added.
    if config.shape.profile == QualityProfile::Strict {
        let edges = effects::call_edges(&flat_items);
        let strict_diags = effects::strict_test_diagnostics(&flat, &ex.effects, &edges);
        ex.diagnostics.extend(strict_diags);
    }
    let macros_rc = std::rc::Rc::new(macro_table.clone());
    // Injected drop glue (`__lat_drop_*`, stage 3b) is set aside here and
    // lowered after the program's own functions — only if that lowering
    // emitted a call to it (below). An uncalled helper is pruned anyway;
    // lowering its generic body on every expansion, and linking the
    // container bodies it names, is pure cost.
    let mut glue_decls: Vec<&FnDecl> = Vec::new();
    for (module, item) in &flat {
        match &item.kind {
            ItemKind::Fn(decl) => {
                if decl.name.name.starts_with("__lat_drop_") {
                    glue_decls.push(decl);
                    continue;
                }
                let name = if module.is_empty() {
                    decl.name.name.clone()
                } else {
                    format!("{}::{}", module.join("::"), decl.name.name)
                };
                if demand.is_some_and(|done| done.contains(&name)) {
                    continue;
                }
                lower_one(
                    decl,
                    &name,
                    None,
                    None,
                    module,
                    &types,
                    &macros_rc,
                    &mut lowered,
                );
            }
            ItemKind::Impl(imp) => {
                // A method is called as `Type::name` (`lower_method`), so it is
                // lowered under that qualified name (D-45).
                let owner = lattice_expand_head(&imp.self_ty);
                // `impl Trait[Arg] for T` may repeat a method name per `Arg`
                // (`From[E]`), so the symbol carries the argument head; a
                // non-generic trait has no argument, so the trait name
                // itself is the suffix (types.rs keeps the same rule) —
                // otherwise a trait method and an inherent method of the
                // same name lower to one symbol and collide.
                let arg = imp.trait_ref.as_ref().and_then(|(path, args, _)| {
                    args.first()
                        .and_then(|a| match a {
                            lattice_ast::surface::TypeArg::Type(t) => Some(lattice_expand_head(t)),
                            _ => None,
                        })
                        .or_else(|| path.segments.last().map(|s| s.name.clone()))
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
                        if demand.is_some_and(|done| done.contains(&qualified)) {
                            continue;
                        }
                        lower_one(
                            decl,
                            &qualified,
                            Some(&imp.self_ty),
                            Some(&imp.generics),
                            module,
                            &types,
                            &macros_rc,
                            &mut lowered,
                        );
                    }
                }
            }
            _ => {}
        }
    }
    // Lower the drop glue the program's lowering actually called (the
    // fixed point covers a helper whose own lowering drops a container
    // of its element type).
    {
        use lattice_ast::core::{CallTarget, Op};
        let mut glue_done: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
        loop {
            let called: std::collections::BTreeSet<String> = lowered
                .funcs
                .iter()
                .flat_map(|f| f.regions.iter())
                .flat_map(|r| r.instrs.iter())
                .filter_map(|ins| match &ins.op {
                    Op::Call {
                        target: CallTarget::Builtin(name),
                        ..
                    } if name.starts_with("__lat_drop_") && !glue_done.contains(name) => {
                        Some(name.clone())
                    }
                    _ => None,
                })
                .collect();
            if called.is_empty() {
                break;
            }
            for decl in glue_decls.iter().filter(|d| called.contains(&d.name.name)) {
                lower_one(
                    decl,
                    &decl.name.name.clone(),
                    None,
                    None,
                    &[],
                    &types,
                    &macros_rc,
                    &mut lowered,
                );
                glue_done.insert(decl.name.name.clone());
            }
        }
    }
    ex.diagnostics.append(&mut lowered.diags);

    // 9. Policy.
    if config.policy {
        // Under a forced elaboration this run is one instantiation of a
        // per-root program: the gates' reachability roots are *all* roots,
        // so `gates::run` here would flag items only another instantiation's
        // roots reach. The merge runs it once over the merged program; the
        // type-form and `par` findings below are per-instantiation-local and
        // stay. (A forced elaboration only ever comes from
        // `instantiate_per_root`.)
        if config.elaboration_override.is_none() {
            ex.policy = gates::run(&expanded, &tree, &types, &config.shape);
        }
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

#[allow(clippy::too_many_arguments)]
fn lower_one(
    decl: &FnDecl,
    name: &str,
    self_ty: Option<&lattice_ast::surface::Type>,
    impl_generics: Option<&lattice_ast::surface::Generics>,
    module: &[String],
    types: &TypeTable,
    macros: &std::rc::Rc<crate::macros::MacroTable>,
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
    lowerer.set_macros(macros.clone());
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
