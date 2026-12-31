//! Type table, predicates (`PredicateCert`, §4.1), linearity and C layout.
//!
//! Predicate derivation itself lives in the TCB (`lattice_core::derive_predicate`);
//! this module only builds the environment and reports `E2005`/`E2006` etc.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{
    Attr, AttrArg, BinOp, Clauses, Expr, ExprKind, GenericParam, Generics, Ident, ImplItem, Item,
    ItemKind, Lit, Param, ParamKind, Path, RetTy, TraitItem, Type, TypeArg, TypeKind, UnOp,
    UseDecl, Vis,
};
use lattice_core::{check_predicate, derive_predicate, PredicateCert, Shape, TypeDefEnv};
use std::collections::{BTreeMap, BTreeSet};

/// Parameter types of the functions (free, method, trait, extern) called
/// `name`. A slot's type is known only if *every* declaration with that name
/// gives the same type there, so a clash never produces a false error.
#[derive(Clone, Debug, Default)]
pub struct UnsignedSig {
    /// The declaration takes `self` (its first slot is the receiver).
    pub has_self: bool,
    /// One entry per declared parameter, `self` included (`None`: unknown or
    /// the receiver).
    pub tys: Vec<Option<Type>>,
}

impl UnsignedSig {
    fn of(params: &[lattice_ast::surface::Param]) -> UnsignedSig {
        let has_self = params
            .iter()
            .any(|p| matches!(p.kind, ParamKind::SelfValue | ParamKind::SelfRef { .. }));
        let tys = params
            .iter()
            .filter_map(|p| match &p.kind {
                ParamKind::SelfValue | ParamKind::SelfRef { .. } => Some(None),
                ParamKind::Named { ty, .. } => Some(Some(ty.clone())),
                ParamKind::AttrOnly(_) => None,
            })
            .collect();
        UnsignedSig { has_self, tys }
    }

    /// Combine two declarations of one name: a slot keeps its type only if
    /// both agree; differing receiver shapes disable the check.
    fn merge(&mut self, other: UnsignedSig) {
        if self.has_self != other.has_self {
            self.tys.clear();
            return;
        }
        let n = self.tys.len().min(other.tys.len());
        self.tys.truncate(n);
        for (i, slot) in self.tys.iter_mut().enumerate() {
            let same = match (&*slot, &other.tys[i]) {
                (Some(a), Some(b)) => type_key(a) == type_key(b),
                _ => false,
            };
            if !same {
                *slot = None;
            }
        }
    }

    /// The declared type of slot `i`, if known.
    pub fn ty(&self, i: usize) -> Option<&Type> {
        self.tys.get(i).and_then(|t| t.as_ref())
    }
}

/// Record a return type by name; a second, different type makes the name ambiguous.
fn put_sig(t: &mut TypeTable, name: &str, ret: Type) {
    if let Some(old) = t.sigs.get(name) {
        if type_key(old) != type_key(&ret) {
            t.ambiguous_sigs.insert(name.to_string());
        }
    }
    t.sigs.insert(name.to_string(), ret);
}

/// Record how a method takes its receiver (§4.3). A name is a borrowing
/// method only if every declaration borrows; any `self` declaration makes it
/// consuming.
fn record_receiver(t: &mut TypeTable, name: &str, params: &[lattice_ast::surface::Param]) {
    match params.first().map(|p| &p.kind) {
        Some(ParamKind::SelfRef { .. }) => {
            t.ref_methods.insert(name.to_string());
        }
        Some(ParamKind::SelfValue) => {
            t.own_methods.insert(name.to_string());
        }
        _ => {}
    }
}

fn record_unsigned(t: &mut TypeTable, name: &str, params: &[lattice_ast::surface::Param]) {
    let sig = UnsignedSig::of(params);
    match t.unsigned_params.get_mut(name) {
        Some(existing) => existing.merge(sig),
        None => {
            t.unsigned_params.insert(name.to_string(), sig);
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct StructInfo {
    pub name: String,
    pub fields: Vec<(String, Type)>,
    pub repr_c: bool,
    pub is_opaque: bool,
    pub generic_arities: Vec<String>,
}

#[derive(Clone, Debug, Default)]
pub struct EnumInfo {
    pub name: String,
    pub variants: Vec<(String, Vec<Type>)>,
    pub repr_c: bool,
    /// Generic parameter names, in declaration order (`Result[T, E]` → `T`, `E`).
    pub generics: Vec<String>,
    /// Named struct payloads, keyed by variant name. Tuple and unit variants
    /// have no entry; their flattened positional types remain in `variants`.
    pub variant_fields: BTreeMap<String, Vec<(String, Type)>>,
}

/// A resolved declaration, including the generic and receiver information
/// that cannot be recovered from a bare return type (D-26/D-47).
#[derive(Clone, Debug)]
pub struct FnSignature {
    pub generics: Vec<GenericParam>,
    pub params: Vec<Param>,
    pub ret: Type,
    pub return_names: Vec<Option<String>>,
    pub owner: Option<String>,
    pub symbol: String,
    /// Contract clauses are part of the resolved signature.  Keeping them here
    /// lets a caller prove a callee's preconditions and instantiate its
    /// postconditions instead of silently dropping the contract at a call.
    pub clauses: Clauses,
    /// `stream fn`: the callee is a state machine. A direct *call* is
    /// refused where the name is (D-104) — its body runs only to the
    /// first `yield` — but the nursery pump (`stream::pump`, phase 3
    /// stream driver) drives it poll by poll, so the flag is part of
    /// the signature for both the refusal and the pump check. The
    /// declaration itself stays legal, because that is what the
    /// capability and effect measurements of §14.9 and
    /// `cap_in_stream_state` read.
    pub suspends: bool,
}

/// Collect the implicit const-generic names of one signature type (D-30):
/// a bare lowercase name in a const argument position — `TypeArg::Const` of
/// any nominal head, or the parser's `Type(Path(name))` spelling of an
/// `Arr` length — that no `[...]` declared. `Fin`/`Nat` are excluded: their
/// argument is a value occurrence (§11.1), so `Fin[n]` over a parameter `n`
/// must not turn `n` into a type parameter. Compound const expressions
/// (`Arr[u32, n + 1]`) are not collected and stay unclosed, as before.
fn collect_implicit_const_generics(
    ty: &Type,
    declared: &BTreeSet<String>,
    out: &mut Vec<(String, lattice_ast::Span)>,
) {
    match &ty.kind {
        TypeKind::Path { path, args } => {
            let head = path
                .segments
                .last()
                .map(|segment| segment.name.as_str())
                .unwrap_or_default();
            let value_dependent = matches!(head, "Fin" | "Nat");
            for (index, arg) in args.iter().enumerate() {
                let bare = match arg {
                    TypeArg::Const(expr) => bare_const_name(expr),
                    // The surface parser spells a const generic in type
                    // position as `Type(Path(n))` (see `infer_types`); for
                    // `Arr` every argument after the element is a length.
                    TypeArg::Type(inner) if head == "Arr" && index > 0 => match &inner.kind {
                        TypeKind::Path {
                            path,
                            args: inner_args,
                        } if inner_args.is_empty() && path.segments.len() == 1 => {
                            let segment = &path.segments[0];
                            Some((segment.name.clone(), segment.span))
                        }
                        _ => None,
                    },
                    _ => None,
                };
                if let Some((name, span)) = bare {
                    if !value_dependent
                        && name.chars().next().is_some_and(|c| c.is_ascii_lowercase())
                        && !declared.contains(&name)
                        && !out.iter().any(|(known, _)| known == &name)
                    {
                        out.push((name, span));
                    }
                }
                if let TypeArg::Type(inner) = arg {
                    collect_implicit_const_generics(inner, declared, out);
                }
            }
        }
        TypeKind::Own(inner) | TypeKind::Slice(inner) => {
            collect_implicit_const_generics(inner, declared, out)
        }
        TypeKind::Borrow { inner, .. } => collect_implicit_const_generics(inner, declared, out),
        TypeKind::Tuple(types) => {
            for inner in types {
                collect_implicit_const_generics(inner, declared, out);
            }
        }
        _ => {}
    }
}

/// The name of a const argument that is a bare single-segment path, with
/// its span — the only implicit-const-generic shape collected (D-30).
fn bare_const_name(expr: &Expr) -> Option<(String, lattice_ast::Span)> {
    match &expr.kind {
        ExprKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
            let segment = &path.segments[0];
            Some((segment.name.clone(), segment.span))
        }
        _ => None,
    }
}

impl FnSignature {
    fn new_with_clauses(
        generics: &Generics,
        params: &[Param],
        ret: &Option<RetTy>,
        clauses: &Clauses,
        owner: Option<String>,
        symbol: String,
    ) -> Self {
        let return_names = ret
            .as_ref()
            .map(|ret| {
                ret.components
                    .iter()
                    .map(|component| {
                        component
                            .name
                            .as_ref()
                            .map(|name| name.name.clone())
                            .or_else(|| (ret.components.len() == 1).then(|| "ret".to_string()))
                    })
                    .collect()
            })
            .unwrap_or_default();
        let ret_ty = ret_type_of(ret);
        // D-30: a bare lowercase name in a const argument position that no
        // `[...]` declares (`Arr[u32, n]`, the standard library's own
        // spelling) is an implicit const generic. Declaring it here, in the
        // one constructor every signature funnels through, lets call-site
        // inference (`infer_types`) bind it from the actual argument and
        // monomorphisation close it — instead of comparing `Arr[u32, 4]`
        // against the raw `Arr[u32, n]` and refusing the call. `Fin`/`Nat`
        // lengths are value-dependent occurrences (§11.1), not parameters,
        // and an uppercase name is a module constant's spelling, never
        // collected.
        let mut generic_params = generics.params.clone();
        {
            let declared: BTreeSet<String> = generic_params.iter().map(|g| g.name()).collect();
            let mut implicit: Vec<(String, lattice_ast::Span)> = Vec::new();
            for param in params {
                if let Some(ty) = param.ty() {
                    collect_implicit_const_generics(ty, &declared, &mut implicit);
                }
            }
            collect_implicit_const_generics(&ret_ty, &declared, &mut implicit);
            for (name, span) in implicit {
                generic_params.push(GenericParam::Const(
                    Ident::new(name, span),
                    Type::path(Path::single(Ident::new("usize", span))),
                ));
            }
        }
        Self {
            generics: generic_params,
            params: params.to_vec(),
            ret: ret_ty,
            return_names,
            owner,
            symbol,
            clauses: clauses.clone(),
            suspends: false,
        }
    }

    pub fn has_self(&self) -> bool {
        self.params.first().is_some_and(|p| match &p.kind {
            ParamKind::SelfValue | ParamKind::SelfRef { .. } => true,
            ParamKind::Named { name, .. } => name.name == "self",
            _ => false,
        })
    }

    pub fn borrows_self(&self) -> bool {
        self.params.first().is_some_and(|p| match &p.kind {
            ParamKind::SelfRef { .. } => true,
            ParamKind::Named { name, ty, .. } => {
                name.name == "self" && matches!(ty.kind, TypeKind::Borrow { .. })
            }
            _ => false,
        })
    }

    pub fn param(&self, slot: usize) -> Option<&Type> {
        self.params.get(slot).and_then(Param::ty)
    }
}

#[derive(Clone, Debug, Default)]
pub struct TypeTable {
    pub functions: BTreeMap<String, FnSignature>,
    pub trait_methods: BTreeMap<String, BTreeMap<String, FnSignature>>,
    /// `impl` methods by `Type::method`, without the module the impl was
    /// written in.
    ///
    /// A method call names a receiver, not a module: `c.now_nanos()` must find
    /// `impl Clock for Fixed` whether that impl sits next to the caller or inside
    /// the library module that declares the type. `functions` keys an impl by the
    /// module path it was written in (`std::sim::clock::Fixed::now_nanos`), which
    /// is correct for *emission* — that symbol is the one body — and wrong for
    /// *resolution*. Coherence in §3.3 is by type, so resolution is by type too.
    pub impl_methods: BTreeMap<String, FnSignature>,
    pub uses: BTreeMap<Vec<String>, Vec<UseDecl>>,
    pub constants: BTreeMap<String, Type>,
    /// Initialisers of the module-level `const` items, by qualified name.
    ///
    /// A contract that names a constant must see its *value*, not a symbol that
    /// happens to have the same name in the goal and in the body: otherwise
    /// `requires x <= M` with `const M: u8 = 255u8` proves nothing about 255.
    /// The expression is kept (not the value) so a constant may be defined in
    /// terms of another one and still be evaluated at use, without depending on
    /// declaration order.
    pub const_exprs: BTreeMap<String, Expr>,
    pub generics: BTreeSet<String>,
    /// Bounds of program-unique hidden `some` parameters (`__someN`,
    /// D-118): name → bounds, collected from every signature that
    /// declares one. A value of a `some` type resolves its methods
    /// through these bounds in any function, including ones that
    /// never mention the parameter in their own generics.
    pub some_bounds: BTreeMap<String, Vec<lattice_ast::surface::Bound>>,
    /// Closed-existential lowering (D-118 §3A): each distinct `any T`
    /// bound in a signature maps to its synthetic enum name and the
    /// ordered set of concrete types implementing `T` in this program.
    pub any_sets: BTreeMap<String, Vec<String>>,
    /// Method names declared with `&self`/`&mut self` (a borrow of the
    /// receiver), and those declared with `self` (a move of it). A call of a
    /// name in `ref_methods` but not in `own_methods` does not consume its
    /// receiver (§4.3): `s.clone()` leaves `s` live.
    pub ref_methods: BTreeSet<String>,
    pub own_methods: BTreeSet<String>,
    pub structs: BTreeMap<String, StructInfo>,
    pub enums: BTreeMap<String, EnumInfo>,
    /// Declared structs/enums by qualified name (`inner::Mem`,
    /// `std::sim::fs::Mem`, `Mem` at the root) — D-119. The bare maps above
    /// keep only root declarations and bare standard fallbacks, so two types
    /// that merely share a spelling are never one entry.
    pub qualified_structs: BTreeMap<String, StructInfo>,
    pub qualified_enums: BTreeMap<String, EnumInfo>,
    pub aliases: BTreeMap<String, Type>,
    /// `#[foreign(...)]` predicates for opaque handles: (thread_safe, c_type)
    pub foreign: BTreeMap<String, ForeignInfo>,
    /// `opaque type` with no foreign attribute
    pub opaque: BTreeMap<String, String>,
    pub opaque_types: BTreeMap<String, Type>,
    /// Declared return types of functions and trait methods, by name (§3.1).
    /// A call's result is typed by its signature, never by the callee's name.
    pub sigs: BTreeMap<String, Type>,
    /// Validated traversal schemas for derived implementations. These are
    /// metadata for typed runtime calls, not a reflection or unsafe TCB.
    pub derive_schemas: BTreeMap<String, lattice_ast::derive::DeriveSchema>,
    /// Source declarations used to specialize a schema for a closed generic
    /// instantiation. Keeping the declarations here lets monomorphisation
    /// rebuild the same bounded schema instead of guessing at runtime.
    pub derive_declarations: Vec<Item>,
    /// Associated type definitions, keyed by `Trait::Self::Name`.
    /// Keeping these declarations is necessary for generic methods such as
    /// `serialize[F: Serializer](...) -> Result[(), F::Error]`; a call cannot
    /// be typed until the instantiated `F` supplies its associated error.
    pub associated_types: BTreeMap<String, Type>,
    /// Trait implementations by `(trait, implementing type)`.  Derived impls
    /// enter this table as ordinary impl items, which lets the derive validator
    /// check field bounds without maintaining a second generator-specific list.
    pub trait_impls: std::collections::BTreeSet<(String, String)>,
    /// `#[provider(k)]` traits, by capability kind (`docs/design/TESTABILITY.md` §2a).
    ///
    /// The trait of a kind is *declared*, not inferred from the kind's spelling:
    /// the library already names them apart (`rand` is served by `Draw`), and a
    /// naming rule would be a second convention to remember.
    pub provider_traits: BTreeMap<String, String>,
    /// Every `#[provider(k)]` claim, in declaration order: a kind with more than
    /// one entry has no single provider (`E3005/PROVIDER_AMBIGUOUS`).
    pub provider_claims: BTreeMap<String, Vec<String>>,
    /// Traits requested on source declarations, used to distinguish a derived
    /// structural impl from a manual impl during instantiation checks.
    pub derived_impls: BTreeSet<(String, String)>,
    /// `impl From[Src] for Dst` (§3.3): the pairs `(Dst, Src)` that `?` may
    /// convert through `From::from`.
    pub from_impls: std::collections::BTreeSet<(String, String)>,
    /// Parameter types by function or method name (D-44 and literal argument
    /// checks). Several declarations can share a name; see [`UnsignedSig::merge`].
    pub unsigned_params: BTreeMap<String, UnsignedSig>,
    /// Function names declared more than once with different return types.
    /// A call to one of these has no trusted result type (D-47).
    pub ambiguous_sigs: std::collections::BTreeSet<String>,
    /// Closed monoid laws declared by `#[diff(...)]` attributes.  The key is
    /// the qualified item name; the vector is the declared clause order used
    /// by `AxiomApp` certificates.
    pub diff_laws: BTreeMap<String, Vec<lattice_core::MonoidProp>>,
    /// Every `core`/`std` signature this pass *consulted*, by key
    /// (`core::numeric::is_even`).
    ///
    /// A standard declaration is a signature without a body: the call type
    /// checks and then names a function that no executor has. Saying so is the
    /// linking pass's job (`stdlib_link`), so the resolution itself has to be
    /// visible. Recording the key rather than the module keeps the decision
    /// exact — a program links the functions it names, not the library it
    /// touched — and it is a `RefCell` because resolution happens behind `&self`
    /// in lowering, where the callee's type is already in hand.
    pub resolved_standard: std::cell::RefCell<BTreeSet<String>>,
}

#[derive(Clone, Debug, Default)]
pub struct ForeignInfo {
    pub c_type: String,
    pub null: String,
    pub drop: Option<String>,
    pub thread_safe: bool,
}

/// Declared result type of a signature: the single component's type, a tuple
/// for several components (`-> (a: A, b: B)`), or `()` when there is none.
/// The primitive a scalar type name denotes after C-alias normalisation
/// (`c_int` is `i32` on the supported 64-bit targets, §7.2), or `None` for
/// anything that is not a scalar primitive.
pub fn scalar_primitive(ty: &Type) -> Option<String> {
    if !matches!(ty.kind, TypeKind::Path { .. }) {
        return None;
    }
    let name = match head_name(ty).as_str() {
        "c_int" => "i32".to_string(),
        "c_uint" => "u32".to_string(),
        "c_long" | "c_ssize_t" | "isize" => "i64".to_string(),
        "c_ulong" | "c_size_t" | "usize" => "u64".to_string(),
        other => other.to_string(),
    };
    let scalar = is_integer_name(&name)
        || matches!(
            name.as_str(),
            "f16" | "bf16" | "f32" | "f64" | "bool" | "char"
        );
    scalar.then_some(name)
}

/// `true` for any integer primitive (signed, unsigned, C aliases).
pub fn is_integer_name(name: &str) -> bool {
    matches!(
        name,
        "u8" | "u16"
            | "usize"
            | "isize"
            | "u32"
            | "u64"
            | "i8"
            | "i16"
            | "i32"
            | "i64"
            | "c_int"
            | "c_uint"
            | "c_long"
            | "c_ulong"
            | "c_size_t"
            | "c_ssize_t"
    )
}

/// `true` for an unsigned integer type (`u8`..`u64`, `c_uint`, `c_size_t`).
pub fn unsigned_int_name(ty: &Type) -> bool {
    matches!(
        head_name(ty).as_str(),
        "u8" | "u16" | "u32" | "u64" | "usize" | "c_uint" | "c_size_t"
    )
}

fn ret_type_of(ret: &Option<RetTy>) -> Type {
    match ret {
        None => Type::unit(lattice_ast::span::Span::dummy()),
        Some(r) => match r.components.as_slice() {
            [one] => one.ty.clone(),
            many => Type {
                kind: TypeKind::Tuple(many.iter().map(|c| c.ty.clone()).collect()),
                span: r.span,
            },
        },
    }
}

impl TypeTable {
    /// Collect every declared struct/enum with the module it was declared in
    /// (D-119): the qualified maps key by that module, and the bare-name maps
    /// keep only root declarations, so a nested `Mem` and `std::sim::fs::Mem`
    /// are different types instead of one first-wins entry. Derived-trait
    /// registration uses the same qualified key.
    fn collect_declared_types(&mut self, items: &[Item], module: &[String]) {
        for item in items {
            match &item.kind {
                ItemKind::Struct(s) => {
                    let key = qualified(module, &s.name.name);
                    let info = StructInfo {
                        name: s.name.name.clone(),
                        fields: s
                            .fields
                            .iter()
                            .map(|f| (f.name.name.clone(), f.ty.clone()))
                            .collect(),
                        repr_c: has_repr_c(&item.attrs),
                        is_opaque: false,
                        generic_arities: s.generics.params.iter().map(|p| p.name()).collect(),
                    };
                    self.qualified_structs
                        .entry(key.clone())
                        .or_insert_with(|| info.clone());
                    if module.is_empty() {
                        self.structs.entry(key.clone()).or_insert(info);
                    }
                    for trait_name in crate::derive::derived_trait_names(item) {
                        self.derived_impls.insert((trait_name, key.clone()));
                    }
                }
                ItemKind::Enum(e) => {
                    let key = qualified(module, &e.name.name);
                    let info = EnumInfo {
                        name: e.name.name.clone(),
                        variants: e
                            .variants
                            .iter()
                            .map(|v| (v.name.name.clone(), v.payload_types()))
                            .collect(),
                        repr_c: has_repr_c(&item.attrs),
                        generics: e.generics.params.iter().map(|p| p.name()).collect(),
                        variant_fields: e
                            .variants
                            .iter()
                            .filter(|v| v.named)
                            .map(|v| {
                                (
                                    v.name.name.clone(),
                                    v.fields
                                        .iter()
                                        .map(|f| (f.name.name.clone(), f.ty.clone()))
                                        .collect(),
                                )
                            })
                            .collect(),
                    };
                    self.qualified_enums
                        .entry(key.clone())
                        .or_insert_with(|| info.clone());
                    if module.is_empty() {
                        self.enums.entry(key.clone()).or_insert(info);
                    }
                    for trait_name in crate::derive::derived_trait_names(item) {
                        self.derived_impls.insert((trait_name, key.clone()));
                    }
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        let mut child = module.to_vec();
                        child.push(m.name.name.clone());
                        self.collect_declared_types(inner, &child);
                    }
                }
                _ => {}
            }
        }
    }

    /// Builds the table from already-resolved items. Duplicate definitions are
    /// reported by name resolution (`E1004/DUPLICATE_ITEM`) before this runs, so
    /// the first definition wins here and nothing is diagnosed a second time.
    pub fn build(items: &[Item]) -> TypeTable {
        let mut t = TypeTable::default();
        t.collect_functions(items, &[]);
        t.collect_diff_laws(items, &[]);
        t.collect_declared_types(items, &[]);
        // Hidden `some` parameters (D-118): record their bounds by
        // their program-unique names so method resolution through a
        // `some`-typed receiver works in any function.
        for sig in t.functions.values() {
            for g in &sig.generics {
                if let lattice_ast::surface::GenericParam::Type(n, bounds) = g {
                    if n.name.starts_with("__some") {
                        t.some_bounds
                            .entry(n.name.clone())
                            .or_insert_with(|| bounds.clone());
                    }
                }
            }
        }
        // Closed existentials (D-118 step 4): every `any T` in a
        // signature names the program's whole implementation set of
        // `T`. The existential is lowered to a synthetic enum whose
        // variants are the concrete types, tagged by their names.
        {
            // `someany::desugar` rewrites a whole-parameter `any T` to
            // the synthetic enum head `__AnyT` before the table is
            // built; collect those heads (and any residual `Any` in
            // refused positions) over the recorded signatures.
            fn collect_any_heads(
                ty: &lattice_ast::Type,
                out: &mut BTreeMap<String, lattice_ast::Span>,
            ) {
                match &ty.kind {
                    lattice_ast::surface::TypeKind::Any(b) => {
                        let name = b
                            .path
                            .segments
                            .last()
                            .map(|seg| seg.name.clone())
                            .unwrap_or_default();
                        out.entry(name).or_insert(ty.span);
                    }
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
                                collect_any_heads(t, out);
                            }
                        }
                    }
                    lattice_ast::surface::TypeKind::Borrow { inner, .. }
                    | lattice_ast::surface::TypeKind::Own(inner)
                    | lattice_ast::surface::TypeKind::Slice(inner) => {
                        collect_any_heads(inner, out);
                    }
                    lattice_ast::surface::TypeKind::Some(b) => {
                        for a in &b.args {
                            if let TypeArg::Type(t) = a {
                                collect_any_heads(t, out);
                            }
                        }
                        if let Some(fs) = &b.fn_sugar {
                            for t in &fs.0 {
                                collect_any_heads(t, out);
                            }
                            if let Some(r) = &fs.1 {
                                collect_any_heads(r, out);
                            }
                        }
                    }
                    lattice_ast::surface::TypeKind::Tuple(ts) => {
                        for t in ts {
                            collect_any_heads(t, out);
                        }
                    }
                    _ => {}
                }
            }
            let mut traits: BTreeMap<String, lattice_ast::Span> = BTreeMap::new();
            for sig in t.functions.values() {
                let mut tys: Vec<lattice_ast::Type> = sig
                    .params
                    .iter()
                    .filter_map(|p| match &p.kind {
                        ParamKind::Named { ty, .. } => Some(ty.clone()),
                        ParamKind::SelfRef { .. }
                        | ParamKind::SelfValue
                        | ParamKind::AttrOnly(_) => None,
                    })
                    .collect();
                tys.push(sig.ret.clone());
                for ty in &tys {
                    collect_any_heads(ty, &mut traits);
                }
            }
            for (trait_name, span) in &traits {
                let mut members: Vec<String> = t
                    .trait_impls
                    .iter()
                    .filter(|(tr, _)| tr == trait_name)
                    .map(|(_, owner)| owner.clone())
                    .collect();
                members.sort();
                members.dedup();
                let enum_name = any_enum_name(trait_name);
                t.any_sets.insert(trait_name.clone(), members.clone());
                if !t.enums.contains_key(&enum_name) {
                    let info = EnumInfo {
                        name: enum_name.clone(),
                        variants: members
                            .iter()
                            .map(|m| {
                                (
                                    m.clone(),
                                    vec![Type::path(Path::single(Ident::new(m, *span)))],
                                )
                            })
                            .collect(),
                        repr_c: false,
                        generics: vec![],
                        variant_fields: BTreeMap::new(),
                    };
                    t.qualified_enums
                        .entry(enum_name.clone())
                        .or_insert_with(|| info.clone());
                    t.enums.insert(enum_name, info);
                }
            }
        }
        for item in items {
            if matches!(item.kind, ItemKind::Struct(_) | ItemKind::Enum(_)) {
                let name = match &item.kind {
                    ItemKind::Struct(s) => s.name.name.clone(),
                    ItemKind::Enum(e) => e.name.name.clone(),
                    _ => unreachable!(),
                };
                for trait_name in crate::derive::derived_trait_names(item) {
                    t.derived_impls.insert((trait_name, name.clone()));
                }
            }
            match &item.kind {
                ItemKind::Struct(s) => {
                    if t.structs.contains_key(&s.name.name) {
                        continue;
                    }
                    t.structs.insert(
                        s.name.name.clone(),
                        StructInfo {
                            name: s.name.name.clone(),
                            fields: s
                                .fields
                                .iter()
                                .map(|f| (f.name.name.clone(), f.ty.clone()))
                                .collect(),
                            repr_c: has_repr_c(&item.attrs),
                            is_opaque: false,
                            generic_arities: s.generics.params.iter().map(|p| p.name()).collect(),
                        },
                    );
                }
                ItemKind::Enum(e) => {
                    if t.enums.contains_key(&e.name.name) {
                        continue;
                    }
                    t.enums.insert(
                        e.name.name.clone(),
                        EnumInfo {
                            name: e.name.name.clone(),
                            variants: e
                                .variants
                                .iter()
                                .map(|v| (v.name.name.clone(), v.payload_types()))
                                .collect(),
                            repr_c: has_repr_c(&item.attrs),
                            generics: e.generics.params.iter().map(|p| p.name()).collect(),
                            variant_fields: e
                                .variants
                                .iter()
                                .filter(|v| v.named)
                                .map(|v| {
                                    (
                                        v.name.name.clone(),
                                        v.fields
                                            .iter()
                                            .map(|f| (f.name.name.clone(), f.ty.clone()))
                                            .collect(),
                                    )
                                })
                                .collect(),
                        },
                    );
                }
                ItemKind::Opaque(o) => {
                    let foreign = item.attrs.iter().find(|a| a.name() == "foreign");
                    match foreign {
                        Some(a) => {
                            let mut thread_safe = false;
                            if let lattice_ast::surface::Attr::Plain { args, .. } = a {
                                thread_safe = args.iter().any(|arg| {
                                    matches!(arg, lattice_ast::surface::AttrArg::Flag(id) if id.name == "thread_safe")
                                });
                            }
                            let info = ForeignInfo {
                                c_type: a.string_arg("c_type").unwrap_or("void*").to_string(),
                                null: a.string_arg("null").unwrap_or("null").to_string(),
                                drop: a.string_arg("drop").map(|s| s.to_string()),
                                thread_safe,
                            };
                            t.foreign.insert(o.name.name.clone(), info);
                        }
                        None => {
                            let repr = o.repr.as_ref().map(type_key).unwrap_or_default();
                            t.opaque.insert(o.name.name.clone(), repr);
                            if let Some(repr) = &o.repr {
                                t.opaque_types.insert(o.name.name.clone(), repr.clone());
                            }
                        }
                    }
                }
                ItemKind::TypeAlias(a) => {
                    t.aliases.insert(a.name.name.clone(), a.ty.clone());
                }
                ItemKind::Fn(f) => {
                    put_sig(&mut t, &f.name.name, ret_type_of(&f.ret));
                    record_unsigned(&mut t, &f.name.name, &f.params);
                }
                ItemKind::Extern(blk) => {
                    // A `bind` block declares ordinary signatures (§7.2): its
                    // results are typed like any other call's, not by the C
                    // symbol's name.
                    for f in &blk.items {
                        put_sig(&mut t, &f.name.name, ret_type_of(&f.ret));
                        record_unsigned(&mut t, &f.name.name, &f.params);
                    }
                }
                ItemKind::Trait(tr) => {
                    for item in &tr.items {
                        if let TraitItem::Fn(f) = item {
                            put_sig(&mut t, &f.name.name, ret_type_of(&f.ret));
                            record_unsigned(&mut t, &f.name.name, &f.params);
                            record_receiver(&mut t, &f.name.name, &f.params);
                        }
                    }
                }
                ItemKind::Impl(imp) => {
                    if let Some((p, args, _)) = &imp.trait_ref {
                        if p.segments.last().map(|i| i.name.as_str()) == Some("From") {
                            if let Some(lattice_ast::surface::TypeArg::Type(src)) = args.first() {
                                t.from_impls
                                    .insert((head_name(&imp.self_ty), head_name(src)));
                            }
                        }
                    }
                    for item in &imp.items {
                        if let ImplItem::Fn(f) = item {
                            put_sig(&mut t, &f.name.name, ret_type_of(&f.ret));
                            record_unsigned(&mut t, &f.name.name, &f.params);
                            record_receiver(&mut t, &f.name.name, &f.params);
                        }
                    }
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        let sub = TypeTable::build(inner);
                        // Struct/enum declarations were already collected with
                        // their modules by `collect_declared_types`; merging the
                        // subtable's bare-name maps would flatten `inner::Mem`
                        // and the standard fallback into one `Mem` (D-119).
                        for (k, v) in sub.aliases {
                            t.aliases.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.foreign {
                            t.foreign.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.opaque {
                            t.opaque.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.opaque_types {
                            t.opaque_types.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.sigs {
                            t.sigs.entry(k).or_insert(v);
                        }
                    }
                }
                _ => {}
            }
        }
        // §3.3 / §12.1: `Option` and `Result` are in the prelude; a program
        // that declares its own of either name keeps it.
        t.generics
            .extend(["T", "E", "L", "R"].into_iter().map(String::from));
        for (name, generics, variants) in [
            (
                "Option",
                vec!["T"],
                vec![("None", vec![]), ("Some", vec!["T"])],
            ),
            (
                "Result",
                vec!["T", "E"],
                vec![("Ok", vec!["T"]), ("Err", vec!["E"])],
            ),
            (
                "Either",
                vec!["L", "R"],
                vec![("Left", vec!["L"]), ("Right", vec!["R"])],
            ),
            (
                "Ordering",
                vec![],
                vec![("Less", vec![]), ("Equal", vec![]), ("Greater", vec![])],
            ),
            // §4.6.4 channel failure kinds (D-104 phase 2): the value a
            // failed `send` hands back travels with this tag.
            (
                "ChanErr",
                vec![],
                vec![("Closed", vec![]), ("Full", vec![])],
            ),
            // §5 nursery join outcome (D-104 phase 3): the suspending
            // `scope.join` polls with this tag pair, exactly like a
            // blocking receive polls `Option` with `Pending` added.
            (
                "JoinOutcome",
                vec!["T"],
                vec![("Pending", vec![]), ("Ready", vec!["T"])],
            ),
        ] {
            if t.enums.contains_key(name) {
                continue;
            }
            let ty = |n: &str| {
                Type::path(lattice_ast::surface::Path::single(
                    lattice_ast::surface::Ident::new(n, lattice_ast::Span::dummy()),
                ))
            };
            let info = EnumInfo {
                name: name.to_string(),
                variants: variants
                    .into_iter()
                    .map(|(v, ps)| (v.to_string(), ps.into_iter().map(ty).collect()))
                    .collect(),
                repr_c: false,
                generics: generics.into_iter().map(String::from).collect(),
                variant_fields: BTreeMap::new(),
            };
            t.qualified_enums
                .entry(name.to_string())
                .or_insert_with(|| info.clone());
            t.enums.insert(name.to_string(), info);
        }
        let mut schema_builder = crate::derive_schema::SchemaBuilder::new(items);
        for item in items {
            let requested = item.attrs.iter().any(|attr| {
                let Attr::Plain { name, args, .. } = attr else {
                    return false;
                };
                name.name == "derive"
                    && args.iter().any(|arg| {
                        matches!(arg, AttrArg::Flag(id) if matches!(id.name.as_str(), "Debug" | "Hash" | "Serialize" | "Deserialize"))
                    })
            });
            if requested {
                if let Some(schema) = schema_builder.for_item(item) {
                    let name = match &item.kind {
                        ItemKind::Struct(s) => s.name.name.clone(),
                        ItemKind::Enum(e) => e.name.name.clone(),
                        _ => continue,
                    };
                    t.derive_schemas.insert(name, schema);
                }
            }
        }
        t.derive_declarations = items.to_vec();
        t.register_standard_types();
        t
    }

    /// Standard sink/error types participate in layout even when the user
    /// program only mentions them through a standard function signature.
    /// They register under their real module (`std::sim::fs::Mem`), and under
    /// the bare name only when the program declares no type of that name in
    /// any module: the bare fallback must never become a user type that
    /// merely shares the spelling, nor shadow one (D-119).
    fn register_standard_types(&mut self) {
        // Linked standard items are part of `items` when the program is
        // lowered whole; their declarations are not user names and must not
        // suppress the bare fallback for themselves.
        let is_user_key = |k: &String| {
            !(k == "std" || k == "core" || k.starts_with("std::") || k.starts_with("core::"))
        };
        let user_struct_names: BTreeSet<String> = self
            .qualified_structs
            .keys()
            .filter(|k| is_user_key(k))
            .map(|k| k.rsplit("::").next().unwrap_or(k).to_string())
            .collect();
        let user_enum_names: BTreeSet<String> = self
            .qualified_enums
            .keys()
            .filter(|k| is_user_key(k))
            .map(|k| k.rsplit("::").next().unwrap_or(k).to_string())
            .collect();
        for (module, item) in standard_type_items() {
            match item.kind {
                ItemKind::Enum(e) => {
                    let info = EnumInfo {
                        name: e.name.name.clone(),
                        variants: e
                            .variants
                            .iter()
                            .map(|v| (v.name.name.clone(), v.payload_types()))
                            .collect(),
                        repr_c: false,
                        generics: e.generics.params.iter().map(|p| p.name()).collect(),
                        variant_fields: e
                            .variants
                            .iter()
                            .filter(|v| v.named)
                            .map(|v| {
                                (
                                    v.name.name.clone(),
                                    v.fields
                                        .iter()
                                        .map(|f| (f.name.name.clone(), f.ty.clone()))
                                        .collect(),
                                )
                            })
                            .collect(),
                    };
                    let bare = e.name.name.clone();
                    self.qualified_enums
                        .entry(qualified(&module, &bare))
                        .or_insert_with(|| info.clone());
                    if !user_enum_names.contains(&bare) {
                        self.enums.entry(bare).or_insert(info);
                    }
                }
                ItemKind::Struct(s) => {
                    let info = StructInfo {
                        name: s.name.name.clone(),
                        fields: s
                            .fields
                            .iter()
                            .map(|f| (f.name.name.clone(), f.ty.clone()))
                            .collect(),
                        repr_c: false,
                        is_opaque: false,
                        generic_arities: s.generics.params.iter().map(|p| p.name()).collect(),
                    };
                    let bare = s.name.name.clone();
                    self.qualified_structs
                        .entry(qualified(&module, &bare))
                        .or_insert_with(|| info.clone());
                    if !user_struct_names.contains(&bare) {
                        self.structs.entry(bare).or_insert(info);
                    }
                }
                _ => {}
            }
        }
    }

    fn collect_diff_laws(&mut self, items: &[Item], module: &[String]) {
        use lattice_ast::surface::{AttrArg, AttrValue};
        for item in items {
            if let ItemKind::Mod(m) = &item.kind {
                if let Some(inner) = &m.items {
                    let mut child = module.to_vec();
                    child.push(m.name.name.clone());
                    self.collect_diff_laws(inner, &child);
                }
                continue;
            }
            let name = match &item.kind {
                ItemKind::Fn(f) => Some(f.name.name.clone()),
                ItemKind::Lemma(l) => Some(l.name.name.clone()),
                _ => None,
            };
            let Some(name) = name else {
                continue;
            };
            let key = qualified(module, &name);
            for attr in &item.attrs {
                if attr.name() != "diff" {
                    continue;
                }
                let lattice_ast::surface::Attr::Plain { args, .. } = attr else {
                    continue;
                };
                for arg in args {
                    let (kind, payload) = match arg {
                        AttrArg::NameValue(id, AttrValue::Str(value)) => {
                            (id.name.as_str(), value.as_str())
                        }
                        AttrArg::Lit(AttrValue::Str(value)) => {
                            let Some((kind, payload)) = value.split_once(':') else {
                                continue;
                            };
                            (kind, payload)
                        }
                        _ => continue,
                    };
                    let law = match kind {
                        "associative" => Some(lattice_core::MonoidProp::associative(payload)),
                        "commutative" => Some(lattice_core::MonoidProp::commutative(payload)),
                        "identity" => payload
                            .split_once(':')
                            .map(|(op, identity)| lattice_core::MonoidProp::identity(op, identity)),
                        _ => None,
                    };
                    if let Some(law) = law {
                        self.diff_laws.entry(key.clone()).or_default().push(law);
                    }
                }
            }
        }
    }

    fn collect_functions(&mut self, items: &[Item], module: &[String]) {
        for item in items {
            match &item.kind {
                ItemKind::Fn(f) => {
                    self.generics
                        .extend(f.generics.params.iter().map(|g| g.name()));
                    let symbol = qualified(module, &f.name.name);
                    let mut signature = FnSignature::new_with_clauses(
                        &f.generics,
                        &f.params,
                        &f.ret,
                        &f.clauses,
                        None,
                        symbol.clone(),
                    );
                    signature.suspends = f.is_stream;
                    self.functions.insert(symbol, signature);
                }
                ItemKind::Extern(b) => {
                    for f in &b.items {
                        let symbol = qualified(module, &f.name.name);
                        self.functions.insert(
                            symbol.clone(),
                            FnSignature::new_with_clauses(
                                &f.generics,
                                &f.params,
                                &f.ret,
                                &f.clauses,
                                None,
                                symbol,
                            ),
                        );
                    }
                }
                ItemKind::Trait(tr) => {
                    self.generics
                        .extend(tr.generics.params.iter().map(|g| g.name()));
                    let name = tr.name.name.clone();
                    for attr in item.attrs.iter().filter(|a| a.name() == "provider") {
                        for kind in provider_kinds(attr) {
                            let claims = self.provider_claims.entry(kind.clone()).or_default();
                            claims.push(name.clone());
                            if claims.len() == 1 {
                                self.provider_traits.insert(kind, name.clone());
                            }
                        }
                    }
                    for item in &tr.items {
                        if let TraitItem::Fn(f) = item {
                            let mut generics = tr.generics.clone();
                            for g in &f.generics.params {
                                if !generics.params.iter().any(|x| x.name() == g.name()) {
                                    generics.params.push(g.clone());
                                }
                            }
                            let symbol = qualified(module, &format!("{name}::{}", f.name.name));
                            let trait_sig = FnSignature::new_with_clauses(
                                &generics,
                                &f.params,
                                &f.ret,
                                &f.clauses,
                                Some(name.clone()),
                                symbol,
                            );
                            self.trait_methods
                                .entry(name.clone())
                                .or_default()
                                .insert(f.name.name.clone(), trait_sig);
                        }
                    }
                }
                ItemKind::Impl(imp) => {
                    self.generics
                        .extend(imp.generics.params.iter().map(|g| g.name()));
                    let owner = head_name(&imp.self_ty);
                    if let Some((path, _, _)) = &imp.trait_ref {
                        let trait_name = path
                            .segments
                            .last()
                            .map(|id| id.name.as_str())
                            .unwrap_or("");
                        self.trait_impls
                            .insert((trait_name.to_string(), owner.clone()));
                        for item in &imp.items {
                            if let ImplItem::AssocTypeDef { name, ty, .. } = item {
                                self.associated_types.insert(
                                    format!("{trait_name}::{owner}::{}", name.name),
                                    ty.clone(),
                                );
                            }
                        }
                    }
                    let arg = imp
                        .trait_ref
                        .as_ref()
                        .and_then(|(_, args, _)| args.first())
                        .and_then(|a| match a {
                            TypeArg::Type(t) => Some(head_name(t)),
                            _ => None,
                        });
                    for item in &imp.items {
                        if let ImplItem::Fn(f) = item {
                            let mut generics = imp.generics.clone();
                            for g in &f.generics.params {
                                if !generics.params.iter().any(|x| x.name() == g.name()) {
                                    generics.params.push(g.clone());
                                }
                            }
                            let name = match &arg {
                                Some(a) => format!("{owner}::{}@{a}", f.name.name),
                                None => format!("{owner}::{}", f.name.name),
                            };
                            let symbol = qualified(module, &name);
                            let impl_sig = FnSignature::new_with_clauses(
                                &generics,
                                &f.params,
                                &f.ret,
                                &f.clauses,
                                Some(owner.clone()),
                                symbol.clone(),
                            );
                            self.functions.insert(symbol.clone(), impl_sig.clone());
                            self.impl_methods
                                .entry(format!("{owner}::{}", f.name.name))
                                .or_insert(impl_sig.clone());
                            if arg.is_some() {
                                // The unspecialised key is useful for receiver/type
                                // resolution; runtime selection still uses the full key.
                                let key = qualified(module, &format!("{owner}::{}", f.name.name));
                                self.functions.entry(key).or_insert(impl_sig);
                            }
                        }
                    }
                }
                ItemKind::Use(u) => {
                    self.uses
                        .entry(module.to_vec())
                        .or_default()
                        .push(u.clone());
                }
                ItemKind::Struct(s) => {
                    self.generics
                        .extend(s.generics.params.iter().map(|g| g.name()));
                }
                ItemKind::Enum(e) => {
                    self.generics
                        .extend(e.generics.params.iter().map(|g| g.name()));
                }
                ItemKind::Const(c) => {
                    let name = qualified(module, &c.name.name);
                    self.constants.insert(name.clone(), c.ty.clone());
                    self.const_exprs.insert(name, c.value.clone());
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        let mut child = module.to_vec();
                        child.push(m.name.name.clone());
                        self.collect_functions(inner, &child);
                    }
                }
                _ => {}
            }
        }
    }

    /// Resolve a function in lexical module scope, including explicit imports.
    /// `None` means there is no declaration; it is never a type named after
    /// the call. An imported external module is represented separately.
    pub fn function(&self, module: &[String], path: &Path) -> Option<&FnSignature> {
        let segs: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
        if segs.is_empty() {
            return None;
        }
        if segs.len() == 1 {
            let name = &segs[0];
            if let Some(f) = self.functions.get(&qualified(module, name)) {
                return Some(f);
            }
            if let Some(f) = self.functions.get(name) {
                return Some(f);
            }
            for u in self.uses.get(module).into_iter().flatten() {
                if let Some(p) = &u.path {
                    let last = p.segments.last().map(|i| i.name.as_str()).unwrap_or("");
                    let alias = u.alias.as_ref().map(|i| i.name.as_str()).unwrap_or(last);
                    if alias == name && u.hash.is_none() {
                        let q = p.text();
                        if let Some(f) = self.functions.get(&q) {
                            return Some(f);
                        }
                    }
                }
                if u.group.iter().any(|i| &i.name == name) {
                    if let Some(p) = &u.path {
                        let q = format!("{}::{name}", p.text());
                        if let Some(f) = self.functions.get(&q) {
                            return Some(f);
                        }
                    }
                }
            }
        } else {
            let q = segs.join("::");
            if let Some(f) = self.functions.get(&q) {
                return Some(f);
            }
            let local = qualified(module, &q);
            if let Some(f) = self.functions.get(&local) {
                return Some(f);
            }
            if let Some(first) = segs.first() {
                for u in self.uses.get(module).into_iter().flatten() {
                    if let Some(p) = &u.path {
                        let alias = u
                            .alias
                            .as_ref()
                            .map(|i| &i.name)
                            .or_else(|| p.segments.last().map(|i| &i.name));
                        if alias == Some(first) && u.hash.is_none() {
                            let mut parts = p
                                .segments
                                .iter()
                                .map(|i| i.name.clone())
                                .collect::<Vec<_>>();
                            parts.extend(segs.iter().skip(1).cloned());
                            if let Some(f) = self.functions.get(&parts.join("::")) {
                                return Some(f);
                            }
                        }
                    }
                }
            }
        }
        None
    }

    pub fn external(&self, module: &[String], path: &Path) -> bool {
        let segs: Vec<&str> = path.segments.iter().map(|i| i.name.as_str()).collect();
        let Some(first) = segs.first() else {
            return false;
        };
        for u in self
            .uses
            .get(module)
            .into_iter()
            .flatten()
            .chain(self.uses.get(&Vec::new()).into_iter().flatten())
        {
            if let Some(alias) = &u.alias {
                if alias.name == *first && (segs.len() > 1 || u.hash.is_some()) {
                    return true;
                }
            }
            if let Some(p) = &u.path {
                let parts: Vec<&str> = p.segments.iter().map(|i| i.name.as_str()).collect();
                if segs.len() > 1
                    && parts.len() <= segs.len()
                    && parts.iter().zip(&segs).all(|(a, b)| a == b)
                {
                    return true;
                }
                if segs.len() == 1
                    && (u.group.iter().any(|i| i.name == *first) || parts.last() == Some(first))
                {
                    return true;
                }
                if segs.len() > 1
                    && parts.len() + 1 == segs.len()
                    && parts.iter().zip(&segs).all(|(a, b)| a == b)
                    && u.group
                        .iter()
                        .any(|i| Some(i.name.as_str()) == segs.last().copied())
                {
                    return true;
                }
            }
        }
        false
    }

    pub fn method(&self, module: &[String], recv: &Type, name: &str) -> Option<&FnSignature> {
        let owner = head_name(recv);
        let key = format!("{owner}::{name}");
        self.functions
            .get(&qualified(module, &key))
            .or_else(|| self.functions.get(&key))
            .or_else(|| self.impl_methods.get(&key))
    }

    pub fn trait_method(&self, trait_name: &str, name: &str) -> Option<&FnSignature> {
        self.trait_methods.get(trait_name).and_then(|m| m.get(name))
    }

    /// The integer value of a module-level `const`, if it has one.
    ///
    /// Evaluation is by use, with a depth limit instead of a visited set: a
    /// constant defined in terms of another is resolved in place, and a cycle
    /// simply stops resolving (`None`), which is the same answer as "not an
    /// integer constant" and keeps the contract opaque rather than wrong.
    pub fn const_value(&self, module: &[String], path: &Path) -> Option<i128> {
        if let Some(expr) = self
            .const_exprs
            .get(&qualified(module, &path.text()))
            .or_else(|| self.const_exprs.get(&path.text()))
        {
            return self.eval_const(expr, module, 32);
        }
        // A `pub const` of the standard library, named by import or full
        // path, is its value exactly like a program's own constant (D-115).
        self.standard_constant_in(module, path)
            .and_then(|c| c.int_value)
    }

    fn eval_const(&self, expr: &Expr, module: &[String], depth: usize) -> Option<i128> {
        if depth == 0 {
            return None;
        }
        match &expr.kind {
            ExprKind::Lit(Lit::Int { value, .. }) => Some(*value),
            ExprKind::Unary {
                op: UnOp::Neg,
                expr,
            } => self.eval_const(expr, module, depth - 1)?.checked_neg(),
            ExprKind::Binary { op, lhs, rhs } => {
                let a = self.eval_const(lhs, module, depth - 1)?;
                let b = self.eval_const(rhs, module, depth - 1)?;
                match op {
                    BinOp::Add => a.checked_add(b),
                    BinOp::Sub => a.checked_sub(b),
                    BinOp::Mul => a.checked_mul(b),
                    BinOp::Div => a.checked_div(b),
                    BinOp::Rem => a.checked_rem(b),
                    _ => None,
                }
            }
            ExprKind::Cast { expr, .. } => self.eval_const(expr, module, depth - 1),
            ExprKind::Path { path, args } => {
                if let Some((_, value)) = crate::lower::primitive_bound(path, args) {
                    return Some(value);
                }
                if !args.is_empty() || path.segments.len() != 1 {
                    return None;
                }
                let expr = self
                    .const_exprs
                    .get(&qualified(module, &path.text()))
                    .or_else(|| self.const_exprs.get(&path.text()))?
                    .clone();
                self.eval_const(&expr, module, depth - 1)
            }
            _ => None,
        }
    }

    pub fn constant(&self, module: &[String], path: &Path) -> Option<&Type> {
        self.constants
            .get(&qualified(module, &path.text()))
            .or_else(|| self.constants.get(&path.text()))
            .or_else(|| self.standard_constant_in(module, path).map(|c| &c.ty))
    }

    /// Resolve a standard-library constant the way `standard_in` resolves
    /// a standard function: by its full path, or through a `use` of this
    /// module (bare name, group member, or alias), with the `core::*`
    /// bare-name alias for `pub` constants. A private constant resolves
    /// only in its defining module's own context (a spliced body naming a
    /// sibling); from a program it stays `E1004` (D-115).
    fn standard_constant_in(
        &self,
        module: &[String],
        path: &Path,
    ) -> Option<&'static StandardConst> {
        let table = standard_constants();
        if path.segments.len() == 1 {
            let name = &path.segments[0].name;
            // The defining module's own context (a spliced standard body
            // lowers under its module): a sibling constant resolves here
            // whatever its visibility.
            if let Some(c) = table.get(&qualified(module, name)) {
                return Some(c);
            }
            // The bare `core::*` alias, inserted for `pub` constants only.
            if let Some(c) = table.get(name) {
                return Some(c);
            }
        } else if let Some(c) = table.get(&path.text()).filter(|c| c.public) {
            return Some(c);
        }
        let segs: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
        let first = segs.first()?;
        for u in self
            .uses
            .get(module)
            .into_iter()
            .flatten()
            .chain(self.uses.get(&Vec::new()).into_iter().flatten())
        {
            let Some(p) = &u.path else {
                continue;
            };
            let last = p.segments.last().map(|i| i.name.as_str()).unwrap_or("");
            let alias = u.alias.as_ref().map(|i| i.name.as_str()).unwrap_or(last);
            if segs.len() == 1 && u.group.iter().any(|i| &i.name == first) {
                if let Some(c) = table
                    .get(&format!("{}::{first}", p.text()))
                    .filter(|c| c.public)
                {
                    return Some(c);
                }
            }
            if alias == first && u.hash.is_none() {
                let mut parts = p
                    .segments
                    .iter()
                    .map(|i| i.name.clone())
                    .collect::<Vec<_>>();
                parts.extend(segs.iter().skip(1).cloned());
                if let Some(c) = table.get(&parts.join("::")).filter(|c| c.public) {
                    return Some(c);
                }
            }
        }
        None
    }

    /// Resolve core/std signatures from the actual library files, rather than
    /// guessing a callee's type or maintaining an exception list in lowering.
    pub fn standard(&self, path: &Path) -> Option<&'static FnSignature> {
        self.standard_key(path.text())
    }

    /// A standard signature lookup that also records what was resolved: the
    /// caller's program needs that function's *body* to run (`stdlib_link`).
    ///
    /// The recorded name is the signature's *symbol*, not the key that was
    /// looked up. `core::*` functions are reachable under a bare name as well
    /// (`is_even`), and a bare name says nothing about which file holds the
    /// body; the symbol always names the whole path.
    fn standard_key(&self, key: String) -> Option<&'static FnSignature> {
        let sig = standard_signatures().get(&key)?;
        self.resolved_standard
            .borrow_mut()
            .insert(sig.symbol.clone());
        Some(sig)
    }

    /// A standard signature by tail segment (`serve_http` for
    /// `std::net::serve_http`), for the positions that name a task by
    /// its last segment only: `scope.spawn` / `pump_stream` targets.
    /// A spawn argument is a *transfer*, not an ordinary call, so the
    /// checker never resolves it through `standard()` and the body
    /// would never be linked — without this, no library worker could
    /// be spawned at all (R4). Records the symbol exactly like
    /// `standard_key`, so the link loop splices the body before the
    /// lowering that needs it runs again. Map order (sorted keys)
    /// decides between two modules exporting the same tail.
    pub fn standard_by_tail(&self, tail: &str) -> Option<&'static FnSignature> {
        let sig = standard_signatures()
            .values()
            .find(|sig| sig.symbol.rsplit("::").next() == Some(tail))?;
        self.resolved_standard
            .borrow_mut()
            .insert(sig.symbol.clone());
        Some(sig)
    }

    pub fn standard_in(&self, module: &[String], path: &Path) -> Option<&'static FnSignature> {
        if let Some(sig) = self.standard(path) {
            return Some(sig);
        }
        let segs: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
        let first = segs.first()?;
        for u in self
            .uses
            .get(module)
            .into_iter()
            .flatten()
            .chain(self.uses.get(&Vec::new()).into_iter().flatten())
        {
            let Some(p) = &u.path else {
                continue;
            };
            let last = p.segments.last().map(|i| i.name.as_str()).unwrap_or("");
            let alias = u.alias.as_ref().map(|i| i.name.as_str()).unwrap_or(last);
            if segs.len() == 1 && u.group.iter().any(|i| &i.name == first) {
                if let Some(sig) = self.standard_key(format!("{}::{first}", p.text())) {
                    return Some(sig);
                }
            }
            if alias == first && u.hash.is_none() {
                let mut parts = p
                    .segments
                    .iter()
                    .map(|i| i.name.clone())
                    .collect::<Vec<_>>();
                parts.extend(segs.iter().skip(1).cloned());
                if let Some(sig) = self.standard_key(parts.join("::")) {
                    return Some(sig);
                }
            }
        }
        None
    }

    pub fn standard_trait(&self, owner: &str, name: &str) -> Option<&'static FnSignature> {
        // A trait method is a declaration the impl supplies, not a linked body.
        // Pure lookup. Recording the trait's key here would land the
        // declaration for every *probe* (bound discharges, derived-impl
        // closing), and a landed declaration activates bound checking
        // for impls the compiler synthesizes without items — `i64:
        // Default` has no `impl` item to show, so the check would answer
        // `TRAIT_IMPL_MISSING` for a satisfied bound. The key is recorded
        // where a call on a compiler-owned receiver actually resolves
        // through the trait (`record_trait_key`, from the call sites in
        // `method_signature`): that call needs the impl body linked.
        standard_signatures().get(&format!("{owner}::{name}"))
    }

    /// Record the declaration key behind a trait-method symbol
    /// (`core::hash::Hash` for `core::hash::Hash::hash`) so the linking
    /// round lands the trait and the impls beside it. Called only where
    /// a call on a compiler-owned receiver resolved through the trait
    /// declaration — see `standard_trait` for why probes must not.
    pub fn record_trait_key(&self, symbol: &str) {
        if let Some((head, _)) = symbol.rsplit_once("::") {
            self.resolved_standard.borrow_mut().insert(head.to_string());
        }
    }

    /// The keys of every standard declaration available to a program, in key
    /// order. Linking is checked against this list rather than against a
    /// second hand-maintained one.
    pub fn standard_keys() -> Vec<String> {
        standard_signatures().keys().cloned().collect()
    }

    /// Resolve a nominal type or alias for a constructor call.
    pub fn constructor(&self, path: &Path) -> Option<Type> {
        let name = path.segments.last()?.name.as_str();
        let segs: Vec<String> = path.segments.iter().map(|i| i.name.clone()).collect();
        if self.struct_for_segments(&segs, &[]).is_some()
            || self.enum_for_segments(&segs, &[]).is_some()
            || self.structs.contains_key(name)
            || self.opaque.contains_key(name)
            || self.foreign.contains_key(name)
            || self.aliases.contains_key(name)
        {
            return Some(Type::path(path.clone()));
        }
        // A `core`/`std` declaration the program may *name* without writing it
        // (`std::fmt::Pair`, `std::sim::clock::Fixed`). It is linked like a body:
        // the key is recorded, the nominal type is answered, and the linking pass
        // splices the declaration (`stdlib_link::nominal`), so the next expansion
        // round finds a struct it can lay out and check fields against. Before
        // this, a program could call `core::numeric::is_even` but not name a
        // library *type*: the function path was linked and the type path was not,
        // which is why every library type had to be written in the program that
        // used it.
        if let Some(key) = crate::stdlib_link::nominal(&path.text()) {
            self.resolved_standard.borrow_mut().insert(key);
            return Some(Type::path(path.clone()));
        }
        None
    }

    /// The qualified path a bare name was imported as in `module`
    /// (`use std::sim::fs::Mem`, `use std::sim::fs::Mem as M`,
    /// `use std::sim::fs::{Mem}`), if any. Hash-pinned imports do not
    /// participate, matching function resolution.
    fn use_path_for(&self, module: &[String], name: &str) -> Option<String> {
        for u in self.uses.get(module)? {
            if u.hash.is_some() {
                continue;
            }
            if u.group.iter().any(|i| i.name == name) {
                if let Some(p) = &u.path {
                    return Some(format!("{}::{name}", p.text()));
                }
                continue;
            }
            if let Some(p) = &u.path {
                let alias = u
                    .alias
                    .as_ref()
                    .map(|i| i.name.as_str())
                    .or_else(|| p.segments.last().map(|i| i.name.as_str()));
                if alias == Some(name) {
                    return Some(p.text());
                }
            }
        }
        None
    }

    /// The map key a type path resolves to as seen from `module` (D-119):
    /// full qualified spelling; relative to the enclosing module; a `use`
    /// import (whole path, or the first segment of one); the bare root /
    /// standard fallback map; and, for a bare name only, the single qualified
    /// declaration of that name when there is exactly one (the linked
    /// standard type). Two declarations sharing a spelling are ambiguous —
    /// never first-wins: that flattening is the mine this replaces.
    fn resolve_type_key<T>(
        &self,
        segs: &[String],
        module: &[String],
        qualified: &BTreeMap<String, T>,
        bare: &BTreeMap<String, T>,
    ) -> Option<String> {
        if segs.len() > 1 {
            let full = segs.join("::");
            if qualified.contains_key(&full) {
                return Some(full);
            }
            if !module.is_empty() {
                let key = format!("{}::{full}", module.join("::"));
                if qualified.contains_key(&key) {
                    return Some(key);
                }
            }
            if let Some(base) = self.use_path_for(module, &segs[0]) {
                let key = format!("{base}::{}", segs[1..].join("::"));
                if qualified.contains_key(&key) {
                    return Some(key);
                }
            }
            return None;
        }
        let last = segs.first()?;
        if !module.is_empty() {
            let key = format!("{}::{last}", module.join("::"));
            if qualified.contains_key(&key) {
                return Some(key);
            }
        }
        if let Some(target) = self.use_path_for(module, last) {
            if qualified.contains_key(&target) {
                return Some(target);
            }
        }
        if qualified.contains_key(last) {
            return Some(last.clone());
        }
        if bare.contains_key(last) {
            // A bare-map entry beyond the exact qualified key is a standard
            // fallback: report the standard type's qualified key so identity
            // agrees with qualified spellings of the same declaration
            // (`JsonError` and `std::ser::json::JsonError` are one type).
            let mut std_found: Option<String> = None;
            for key in qualified.keys() {
                if (key.starts_with("std::") || key.starts_with("core::"))
                    && key.rsplit("::").next() == Some(last.as_str())
                {
                    if std_found.is_some() {
                        return Some(last.clone());
                    }
                    std_found = Some(key.clone());
                }
            }
            return std_found.or_else(|| Some(last.clone()));
        }
        // Ambiguous by spelling alone when several modules declare the
        // name. A bare name in a standard signature still denotes the
        // standard type it was written inside (`Mem` in `std::sim::fs`), so
        // a unique standard candidate wins; user spellings in scope
        // resolve earlier (module prefix, `use`), never here.
        let mut total = 0usize;
        let mut found: Option<String> = None;
        let mut standard: Option<String> = None;
        for key in qualified.keys() {
            if key.rsplit("::").next() == Some(last.as_str()) {
                total += 1;
                found = Some(key.clone());
                if key.starts_with("std::") || key.starts_with("core::") {
                    if standard.is_some() {
                        return None;
                    }
                    standard = Some(key.clone());
                }
            }
        }
        if total == 1 {
            found
        } else {
            standard
        }
    }

    /// The declared struct a type path refers to, as seen from `module`:
    /// a qualified path (`inner::Mem`) by its full spelling, a bare name by
    /// the enclosing module first (`Mem` inside `mod inner`), then the
    /// bare-name fallback (root declarations and standard types). Bare
    /// first-wins across modules is exactly the D-119 mine, so resolution
    /// order lives here and nowhere else.
    pub fn struct_for(&self, ty: &Type, module: &[String]) -> Option<&StructInfo> {
        let ty = ty.strip_mode();
        let TypeKind::Path { path, .. } = &ty.kind else {
            return None;
        };
        let segs: Vec<String> = path.segments.iter().map(|s| s.name.clone()).collect();
        self.struct_for_segments(&segs, module)
    }

    pub fn struct_for_segments(&self, segs: &[String], module: &[String]) -> Option<&StructInfo> {
        let key = self.resolve_type_key(segs, module, &self.qualified_structs, &self.structs)?;
        self.qualified_structs
            .get(&key)
            .or_else(|| self.structs.get(&key))
    }

    pub fn struct_for_name(&self, name: &str, module: &[String]) -> Option<&StructInfo> {
        let segs = vec![name.to_string()];
        self.struct_for_segments(&segs, module)
    }

    pub fn enum_for(&self, ty: &Type, module: &[String]) -> Option<&EnumInfo> {
        let ty = ty.strip_mode();
        let TypeKind::Path { path, .. } = &ty.kind else {
            return None;
        };
        let segs: Vec<String> = path.segments.iter().map(|s| s.name.clone()).collect();
        self.enum_for_segments(&segs, module)
    }

    pub fn enum_for_segments(&self, segs: &[String], module: &[String]) -> Option<&EnumInfo> {
        let key = self.resolve_type_key(segs, module, &self.qualified_enums, &self.enums)?;
        self.qualified_enums
            .get(&key)
            .or_else(|| self.enums.get(&key))
    }

    pub fn enum_for_name(&self, name: &str, module: &[String]) -> Option<&EnumInfo> {
        let segs = vec![name.to_string()];
        self.enum_for_segments(&segs, module)
    }

    /// The synthetic enum head for a closed existential (`any T` surface
    /// type or its desugared `__AnyT` path), when the trait's
    /// implementation set was collected. Two spellings of one existential
    /// share a head, which is what type equality compares.
    pub fn any_enum_name_of(&self, ty: &Type) -> Option<String> {
        match &ty.strip_mode().kind {
            TypeKind::Any(bound) => {
                let trait_name = bound
                    .path
                    .segments
                    .last()
                    .map(|seg| seg.name.clone())
                    .unwrap_or_default();
                Some(any_enum_name(&trait_name))
            }
            TypeKind::Path { .. } => {
                let head = head_name(ty);
                if let Some(trait_name) = head.strip_prefix("__Any") {
                    return if self.any_sets.contains_key(trait_name) {
                        Some(head)
                    } else {
                        None
                    };
                }
                // An alias *to* an existential (`type AnyReader = any
                // Reader;`) denotes the same closed set. Alias
                // expansion rewrites signatures, but a `let`
                // annotation keeps the alias name.
                match self.aliases.get(&head) {
                    Some(target) => self.any_enum_name_of(target),
                    None => None,
                }
            }
            _ => None,
        }
    }

    /// The qualified declaration key a nominal type resolves to as seen
    /// from `module` — its identity for type equality (D-119). Two
    /// spellings of one declaration share a key; two declarations that
    /// merely share a spelling never do.
    pub fn nominal_key(&self, ty: &Type, module: &[String]) -> Option<String> {
        let ty = ty.strip_mode();
        let TypeKind::Path { path, .. } = &ty.kind else {
            return None;
        };
        let segs: Vec<String> = path.segments.iter().map(|s| s.name.clone()).collect();
        self.resolve_type_key(&segs, module, &self.qualified_structs, &self.structs)
            .or_else(|| self.resolve_type_key(&segs, module, &self.qualified_enums, &self.enums))
    }

    /// Whether `trait_name` is derived for the type `ty` as seen from
    /// `module`: qualified spelling, enclosing-module spelling, root key.
    pub fn has_derived_impl(&self, trait_name: &str, ty: &Type, module: &[String]) -> bool {
        let ty = ty.strip_mode();
        let TypeKind::Path { path, .. } = &ty.kind else {
            return false;
        };
        let segs: Vec<String> = path.segments.iter().map(|s| s.name.clone()).collect();
        let Some(last) = segs.last() else {
            return false;
        };
        let mut candidates: Vec<String> = Vec::new();
        if segs.len() > 1 {
            candidates.push(segs.join("::"));
        }
        if !module.is_empty() {
            candidates.push(format!("{}::{last}", module.join("::")));
        }
        candidates.push(last.clone());
        candidates.iter().any(|c| {
            self.derived_impls
                .contains(&(trait_name.to_string(), c.clone()))
        })
    }

    /// Legacy bare-name derived check for schema walks, whose type names are
    /// schema strings without module context: the bare key, or any qualified
    /// key ending in that name (nested declarations register qualified, D-119).
    pub fn has_derived_impl_named(&self, trait_name: &str, name: &str) -> bool {
        self.derived_impls
            .contains(&(trait_name.to_string(), name.to_string()))
            || self
                .derived_impls
                .iter()
                .any(|(t, n)| t == trait_name && n.rsplit("::").next() == Some(name))
    }

    /// A known type can be linear without an explicit `own` (e.g. a struct
    /// containing an owned field); unknown names are never ownership evidence.
    pub fn owns(&self, ty: &Type) -> bool {
        match &ty.kind {
            TypeKind::Own(_) => true,
            TypeKind::Borrow { .. } | TypeKind::Unit | TypeKind::Never => false,
            TypeKind::Tuple(ts) => ts.iter().any(|t| self.owns(t)),
            TypeKind::Path { path, args } => {
                let head = head_name(ty);
                if head == "?" {
                    return false;
                }
                if matches!(
                    head.as_str(),
                    "Cap" | "LockLevel" | "Region" | "CellTicket" | "Escrow" | "Ptr" | "Mmio"
                ) {
                    return true;
                }
                if let Some(a) = self.aliases.get(&head) {
                    return self.owns(a);
                }
                if let Some(s) = self.struct_for(ty, &[]) {
                    return s.fields.iter().any(|(_, f)| self.owns(f));
                }
                if let Some(e) = self.enum_for(ty, &[]) {
                    return e
                        .variants
                        .iter()
                        .any(|(_, ps)| ps.iter().any(|f| self.owns(f)));
                }
                if self.opaque.contains_key(&head) || self.foreign.contains_key(&head) {
                    return true;
                }
                if path.segments.len() > 1 && args.is_empty() {
                    return false;
                }
                args.iter()
                    .any(|a| matches!(a, TypeArg::Type(t) if self.owns(t)))
            }
            TypeKind::Slice(t) => self.owns(t),
            _ => false,
        }
    }
}

fn qualified(module: &[String], name: &str) -> String {
    if module.is_empty() {
        name.to_string()
    } else {
        format!("{}::{name}", module.join("::"))
    }
}

/// The library files the standard tables are built from: `module::path`
/// keys over the same sources for signatures and constants alike.
fn standard_sources() -> [(&'static str, &'static str); 14] {
    [
        (
            "core::numeric",
            include_str!("../../../stdlib/core/numeric.lat"),
        ),
        (
            "core::option",
            include_str!("../../../stdlib/core/option.lat"),
        ),
        (
            "core::traits",
            include_str!("../../../stdlib/core/traits.lat"),
        ),
        ("core::fmt", include_str!("../../../stdlib/core/fmt.lat")),
        ("core::hash", include_str!("../../../stdlib/core/hash.lat")),
        ("core::ser", include_str!("../../../stdlib/core/ser.lat")),
        ("std::fmt", include_str!("../../../stdlib/std/fmt.lat")),
        ("std::http", include_str!("../../../stdlib/std/http.lat")),
        ("std::net", include_str!("../../../stdlib/std/net.lat")),
        ("std::ser", include_str!("../../../stdlib/std/ser.lat")),
        (
            "std::numeric",
            include_str!("../../../stdlib/std/numeric.lat"),
        ),
        (
            "std::search",
            include_str!("../../../stdlib/std/search.lat"),
        ),
        ("std::sim", include_str!("../../../stdlib/std/sim.lat")),
        ("std::sort", include_str!("../../../stdlib/std/sort.lat")),
    ]
}

fn standard_signatures() -> &'static BTreeMap<String, FnSignature> {
    static STANDARD: std::sync::OnceLock<BTreeMap<String, FnSignature>> =
        std::sync::OnceLock::new();
    STANDARD.get_or_init(|| {
        let mut out = BTreeMap::new();
        // Declarations again: signatures and constants are items, and the
        // statements inside the functions that carry them are not read here.
        for (module, src) in standard_sources() {
            let parsed = lattice_parser::parse_program_declarations(0, src);
            collect_standard_items(module, &parsed.program.items, &mut out);
        }
        out
    })
}

/// A `pub const` of the standard library, under its full `module::NAME`
/// key: its type everywhere, and its integer value where it has one
/// (computed at collection, in the defining module's own context, so a
/// constant defined from a sibling resolves without the program's table).
#[derive(Clone)]
pub struct StandardConst {
    pub ty: Type,
    pub int_value: Option<i128>,
    /// A `pub` constant is the interface: it resolves by import, by full
    /// path, and (for `core::*`) by bare name. A private one is in the
    /// table only so a spliced body can name its own module's constants —
    /// from a program it stays `E1004`.
    pub public: bool,
}

fn standard_constants() -> &'static BTreeMap<String, StandardConst> {
    static STANDARD: std::sync::OnceLock<BTreeMap<String, StandardConst>> =
        std::sync::OnceLock::new();
    STANDARD.get_or_init(|| {
        let mut out = BTreeMap::new();
        // A `const` initialiser is an expression in the item, not a statement in
        // a body, so the declaration-only parse carries it (`docs/perf/BENCH.md`
        // §2.31: this table is read on every process, and its bodies are not).
        for (module, src) in standard_sources() {
            let parsed = lattice_parser::parse_program_declarations(0, src);
            let mut file_consts: BTreeMap<String, Expr> = BTreeMap::new();
            collect_file_const_exprs(module, &parsed.program.items, &mut file_consts);
            collect_standard_consts(module, &parsed.program.items, &file_consts, &mut out);
        }
        out
    })
}

/// Every `const` of one library file (any visibility), by qualified and by
/// bare name — the map a sibling reference inside the file evaluates over.
fn collect_file_const_exprs(module: &str, items: &[Item], out: &mut BTreeMap<String, Expr>) {
    for item in items {
        match &item.kind {
            ItemKind::Const(c) => {
                let name = c.name.name.clone();
                out.entry(format!("{module}::{name}"))
                    .or_insert_with(|| c.value.clone());
                out.entry(name).or_insert_with(|| c.value.clone());
            }
            ItemKind::Mod(m) => {
                if let Some(inner) = &m.items {
                    collect_file_const_exprs(&format!("{module}::{}", m.name.name), inner, out);
                }
            }
            _ => {}
        }
    }
}

fn collect_standard_consts(
    module: &str,
    items: &[Item],
    file_consts: &BTreeMap<String, Expr>,
    out: &mut BTreeMap<String, StandardConst>,
) {
    for item in items {
        match &item.kind {
            ItemKind::Const(c) => {
                let name = c.name.name.clone();
                let int_value = eval_standard_const(&c.value, module, file_consts, 32);
                let entry = StandardConst {
                    ty: c.ty.clone(),
                    int_value,
                    public: item.vis == Vis::Pub,
                };
                if entry.public && module.starts_with("core::") && module.matches("::").count() == 1
                {
                    // The bare-name reach `core::*` functions have
                    // (`collect_standard_items`): spliced bodies name their
                    // own module's constants bare, and a program may too.
                    out.entry(name.clone()).or_insert_with(|| entry.clone());
                }
                out.insert(format!("{module}::{name}"), entry);
            }
            ItemKind::Mod(m) => {
                if let Some(inner) = &m.items {
                    collect_standard_consts(
                        &format!("{module}::{}", m.name.name),
                        inner,
                        file_consts,
                        out,
                    );
                }
            }
            _ => {}
        }
    }
}

/// `eval_const` over one library file's own constants: the same fragment,
/// the same depth limit, sibling names resolved inside the file.
fn eval_standard_const(
    expr: &Expr,
    module: &str,
    consts: &BTreeMap<String, Expr>,
    depth: usize,
) -> Option<i128> {
    if depth == 0 {
        return None;
    }
    match &expr.kind {
        ExprKind::Lit(Lit::Int { value, .. }) => Some(*value),
        ExprKind::Unary {
            op: UnOp::Neg,
            expr,
        } => eval_standard_const(expr, module, consts, depth - 1)?.checked_neg(),
        ExprKind::Binary { op, lhs, rhs } => {
            let a = eval_standard_const(lhs, module, consts, depth - 1)?;
            let b = eval_standard_const(rhs, module, consts, depth - 1)?;
            match op {
                BinOp::Add => a.checked_add(b),
                BinOp::Sub => a.checked_sub(b),
                BinOp::Mul => a.checked_mul(b),
                BinOp::Div => a.checked_div(b),
                BinOp::Rem => a.checked_rem(b),
                _ => None,
            }
        }
        ExprKind::Cast { expr, .. } => eval_standard_const(expr, module, consts, depth - 1),
        ExprKind::Path { path, args } => {
            if let Some((_, value)) = crate::lower::primitive_bound(path, args) {
                return Some(value);
            }
            if !args.is_empty() {
                return None;
            }
            let text = path.text();
            let sibling = consts
                .get(&text)
                .or_else(|| consts.get(&format!("{module}::{text}")))?;
            eval_standard_const(sibling, module, consts, depth - 1)
        }
        _ => None,
    }
}

/// Parse the standard declarations needed by layout and trait signatures.
/// This is intentionally shared with the source-based signature index.
fn standard_type_items() -> Vec<(Vec<String>, Item)> {
    let mut out = Vec::new();
    for (module, src) in [
        (
            vec!["core".to_string(), "fmt".to_string()],
            include_str!("../../../stdlib/core/fmt.lat"),
        ),
        (
            vec!["core".to_string(), "hash".to_string()],
            include_str!("../../../stdlib/core/hash.lat"),
        ),
        (
            vec!["core".to_string(), "ser".to_string()],
            include_str!("../../../stdlib/core/ser.lat"),
        ),
        (
            vec!["std".to_string(), "fmt".to_string()],
            include_str!("../../../stdlib/std/fmt.lat"),
        ),
        (
            vec!["std".to_string(), "ser".to_string()],
            include_str!("../../../stdlib/std/ser.lat"),
        ),
        (
            vec!["std".to_string(), "sim".to_string()],
            include_str!("../../../stdlib/std/sim.lat"),
        ),
    ] {
        // Declarations only: this runs on every `lat` invocation, and the
        // statements in these files are not its business — 16 ms of the 28 ms a
        // `lat check` cost went into parsing bodies nobody here reads
        // (`lattice_parser::parse_program_declarations`, measured 2026-12-31).
        let parsed = lattice_parser::parse_program_declarations(0, src);
        collect_standard_type_items(&parsed.program.items, &module, &mut out);
    }
    out
}

fn collect_standard_type_items(
    items: &[Item],
    module: &[String],
    out: &mut Vec<(Vec<String>, Item)>,
) {
    for item in items {
        match &item.kind {
            ItemKind::Mod(m) => {
                if let Some(inner) = &m.items {
                    let mut child = module.to_vec();
                    child.push(m.name.name.clone());
                    collect_standard_type_items(inner, &child, out);
                }
            }
            ItemKind::Struct(_) | ItemKind::Enum(_) => out.push((module.to_vec(), item.clone())),
            _ => {}
        }
    }
}

/// Collect signatures from a standard module, including inline nested modules
/// such as `std::ser::json`.  Signatures come from the actual source files;
/// no second hand-maintained API list is introduced.
fn collect_standard_items(module: &str, items: &[Item], out: &mut BTreeMap<String, FnSignature>) {
    for item in items {
        match &item.kind {
            ItemKind::Fn(f) => {
                let name = f.name.name.clone();
                let symbol = format!("{module}::{name}");
                let sig = FnSignature::new_with_clauses(
                    &f.generics,
                    &f.params,
                    &f.ret,
                    &f.clauses,
                    None,
                    symbol.clone(),
                );
                out.insert(symbol, sig.clone());
                if module.starts_with("core::") && module.matches("::").count() == 1 {
                    out.entry(name).or_insert(sig);
                }
            }
            ItemKind::Trait(tr) => {
                let owner = tr.name.name.clone();
                for item in &tr.items {
                    if let TraitItem::Fn(f) = item {
                        let name = f.name.name.clone();
                        let symbol = format!("{module}::{owner}::{name}");
                        let sig = FnSignature::new_with_clauses(
                            &f.generics,
                            &f.params,
                            &f.ret,
                            &f.clauses,
                            Some(owner.clone()),
                            symbol.clone(),
                        );
                        out.insert(symbol, sig.clone());
                        out.entry(format!("{owner}::{name}")).or_insert(sig);
                    }
                }
            }
            ItemKind::Impl(im) => {
                // An inherent method (`Fnv1a64::new`, `HashMap::insert`) is a
                // callable library symbol like any free function: without a
                // signature here, `Type::method()` in a program is
                // `E1004/UNKNOWN_NAME` even though the body sits in the
                // library file. Trait impls register nothing — their methods
                // are already keyed by the trait declaration above, and the
                // implementing type supplies the body once linked.
                if im.trait_ref.is_none() {
                    // The impl's generics belong to every method signature:
                    // `impl[K, V] PairMap` makes `new` generic in K and V.
                    let owner = match &im.self_ty.kind {
                        TypeKind::Own(inner) => head_name(inner),
                        TypeKind::Borrow { inner, .. } => head_name(inner),
                        _ => head_name(&im.self_ty),
                    };
                    for item in &im.items {
                        if let ImplItem::Fn(f) = item {
                            let name = f.name.name.clone();
                            let symbol = format!("{module}::{owner}::{name}");
                            let mut generics = im.generics.params.clone();
                            generics.extend(f.generics.params.iter().cloned());
                            let generics = Generics {
                                params: generics,
                                span: f.generics.span,
                            };
                            let sig = FnSignature::new_with_clauses(
                                &generics,
                                &f.params,
                                &f.ret,
                                &f.clauses,
                                Some(owner.clone()),
                                symbol.clone(),
                            );
                            out.entry(symbol).or_insert(sig.clone());
                            out.entry(format!("{owner}::{name}")).or_insert(sig);
                        }
                    }
                }
            }
            ItemKind::Mod(m) => {
                if let Some(inner) = &m.items {
                    collect_standard_items(&format!("{module}::{}", m.name.name), inner, out);
                }
            }
            _ => {}
        }
    }
}

/// Rewrite the const-expression fragment used by type arguments. Unsupported
/// expression forms are retained verbatim; a later closed-layout check must
/// reject them rather than guessing a value.
pub fn substitute_const_expr(
    expr: &lattice_ast::surface::Expr,
    map: &BTreeMap<String, TypeArg>,
) -> lattice_ast::surface::Expr {
    match &expr.kind {
        ExprKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
            if let Some(TypeArg::Const(replacement)) = map.get(&path.segments[0].name) {
                replacement.clone()
            } else {
                expr.clone()
            }
        }
        ExprKind::Unary { op, expr: inner } => lattice_ast::surface::Expr::new(
            ExprKind::Unary {
                op: op.clone(),
                expr: Box::new(substitute_const_expr(inner, map)),
            },
            expr.span,
        ),
        ExprKind::Binary { op, lhs, rhs } => lattice_ast::surface::Expr::new(
            ExprKind::Binary {
                op: op.clone(),
                lhs: Box::new(substitute_const_expr(lhs, map)),
                rhs: Box::new(substitute_const_expr(rhs, map)),
            },
            expr.span,
        ),
        ExprKind::Cast { expr: inner, ty } => lattice_ast::surface::Expr::new(
            ExprKind::Cast {
                expr: Box::new(substitute_const_expr(inner, map)),
                ty: substitute(ty, map),
            },
            expr.span,
        ),
        ExprKind::Tuple(items) => lattice_ast::surface::Expr::new(
            ExprKind::Tuple(
                items
                    .iter()
                    .map(|item| substitute_const_expr(item, map))
                    .collect(),
            ),
            expr.span,
        ),
        _ => expr.clone(),
    }
}

/// Substitute function or type parameters recursively; const parameters can
/// appear in type positions in the surface parser, so they are handled too.
fn substitute_bound(
    bound: &lattice_ast::surface::Bound,
    map: &BTreeMap<String, TypeArg>,
) -> lattice_ast::surface::Bound {
    let args = bound
        .args
        .iter()
        .map(|a| match a {
            TypeArg::Type(t) => TypeArg::Type(substitute(t, map)),
            other => other.clone(),
        })
        .collect();
    let fn_sugar = bound.fn_sugar.as_ref().map(|(params, ret)| {
        (
            params.iter().map(|t| substitute(t, map)).collect(),
            ret.as_ref().map(|t| Box::new(substitute(t, map))),
        )
    });
    lattice_ast::surface::Bound {
        path: bound.path.clone(),
        args,
        fn_sugar,
    }
}

pub fn substitute(ty: &Type, map: &BTreeMap<String, TypeArg>) -> Type {
    // Associated paths are kept as ordinary surface paths until their
    // generic owner has been instantiated.  The map contains only explicit
    // `Owner::Assoc` entries, so qualified module paths are never rewritten
    // accidentally.
    if let TypeKind::Path { path, args } = &ty.kind {
        if args.is_empty() && path.segments.len() > 1 {
            if let Some(TypeArg::Type(replacement)) = map.get(&path.text()) {
                return replacement.clone();
            }
        }
    }
    match &ty.kind {
        TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
            match map.get(&path.segments[0].name) {
                Some(TypeArg::Type(t)) => t.clone(),
                _ => ty.clone(),
            }
        }
        TypeKind::Path { path, args } => Type::new(
            TypeKind::Path {
                path: path.clone(),
                args: args
                    .iter()
                    .map(|a| match a {
                        TypeArg::Type(t) => {
                            if let TypeKind::Path { path, args } = &t.kind {
                                if args.is_empty() && path.segments.len() == 1 {
                                    if let Some(a) = map.get(&path.segments[0].name) {
                                        return a.clone();
                                    }
                                }
                            }
                            TypeArg::Type(substitute(t, map))
                        }
                        TypeArg::Const(expr) => TypeArg::Const(substitute_const_expr(expr, map)),
                        TypeArg::Range(lo, hi) => TypeArg::Range(
                            substitute_const_expr(lo, map),
                            hi.as_ref().map(|expr| substitute_const_expr(expr, map)),
                        ),
                        _ => a.clone(),
                    })
                    .collect(),
            },
            ty.span,
        ),
        TypeKind::Own(t) => Type::new(TypeKind::Own(Box::new(substitute(t, map))), ty.span),
        TypeKind::Borrow {
            lifetime,
            mutable,
            inner,
        } => Type::new(
            TypeKind::Borrow {
                lifetime: lifetime.clone(),
                mutable: *mutable,
                inner: Box::new(substitute(inner, map)),
            },
            ty.span,
        ),
        TypeKind::Tuple(ts) => Type::new(
            TypeKind::Tuple(ts.iter().map(|t| substitute(t, map)).collect()),
            ty.span,
        ),
        TypeKind::Slice(t) => Type::new(TypeKind::Slice(Box::new(substitute(t, map))), ty.span),
        TypeKind::Some(bound) => Type::new(TypeKind::Some(substitute_bound(bound, map)), ty.span),
        TypeKind::Any(bound) => Type::new(TypeKind::Any(substitute_bound(bound, map)), ty.span),
        _ => ty.clone(),
    }
}

pub fn infer_types(
    formal: &Type,
    actual: &Type,
    names: &[String],
    out: &mut BTreeMap<String, TypeArg>,
) {
    // Ownership and borrows are checked at the call, not used to infer: an
    // `own T` result against a `T` expectation still names `T`. Comparing the
    // modes here would leave `from_json[T](..) -> Result[own T, E]` in a
    // `Result[Outer, E]` binding unsolved, and the unresolved template would
    // then be validated as an opaque `T`.
    let formal = formal.strip_mode();
    let actual = actual.strip_mode();
    if let TypeKind::Path { path, args } = &formal.kind {
        if args.is_empty() && path.segments.len() == 1 && names.contains(&path.segments[0].name) {
            if !matches!(actual.kind, TypeKind::Path { ref path, .. } if path.segments.len() == 1 && path.segments[0].name == "?")
            {
                out.entry(path.segments[0].name.clone())
                    .or_insert_with(|| TypeArg::Type(actual.clone()));
            }
            return;
        }
    }
    match (&formal.kind, &actual.kind) {
        (TypeKind::Own(a), TypeKind::Own(b)) | (TypeKind::Slice(a), TypeKind::Slice(b)) => {
            infer_types(a, b, names, out)
        }
        (TypeKind::Borrow { inner: a, .. }, TypeKind::Borrow { inner: b, .. }) => {
            infer_types(a, b, names, out)
        }
        (TypeKind::Tuple(a), TypeKind::Tuple(b)) => {
            for (x, y) in a.iter().zip(b) {
                infer_types(x, y, names, out);
            }
        }
        (TypeKind::Path { args: a, .. }, TypeKind::Path { args: b, .. }) => {
            for (x, y) in a.iter().zip(b) {
                match (x, y) {
                    (TypeArg::Type(x), TypeArg::Type(y)) => {
                        infer_types(x, y, names, out);
                    }
                    (TypeArg::Type(x), TypeArg::Const(constant))
                    | (TypeArg::Const(constant), TypeArg::Type(x)) => {
                        // The surface parser represents a const generic used in
                        // a type position as `TypeArg::Type(Path(n))`, while a
                        // literal length is `TypeArg::Const`. Infer that form
                        // too: `Arr[u8, n]` with `Arr[u8, 15]` must determine
                        // `n = 15`, not remain an opaque symbolic length.
                        if let TypeKind::Path { path, args } = &x.kind {
                            if args.is_empty()
                                && path.segments.len() == 1
                                && names.contains(&path.segments[0].name)
                            {
                                out.entry(path.segments[0].name.clone())
                                    .or_insert_with(|| TypeArg::Const(constant.clone()));
                            }
                        }
                    }
                    (TypeArg::Const(x), TypeArg::Const(y)) => {
                        if let ExprKind::Path { path, args } = &x.kind {
                            if args.is_empty()
                                && path.segments.len() == 1
                                && names.contains(&path.segments[0].name)
                            {
                                out.entry(path.segments[0].name.clone())
                                    .or_insert_with(|| TypeArg::Const(y.clone()));
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        _ => {}
    }
}

pub fn named_type(name: &str, args: Vec<TypeArg>, span: lattice_ast::Span) -> Type {
    Type::new(
        TypeKind::Path {
            path: Path::single(Ident::new(name, span)),
            args,
        },
        span,
    )
}

impl TypeTable {
    /// Environment consumed by the TCB's predicate derivation.
    pub fn def_env(&self) -> TypeDefEnv {
        let mut env = TypeDefEnv::default();
        // Keyed by qualified name first (D-119): predicate derivation looks a
        // type up by its rendered path (`inner::Mem`), so the environment must
        // carry declarations under the names their spellings render to. The
        // bare root/standard fallbacks follow for bare spellings.
        for (name, s) in &self.qualified_structs {
            env.structs.insert(
                name.clone(),
                lattice_core::cert_check::StructDef {
                    name: name.clone(),
                    fields: s.fields.clone(),
                    repr_c: s.repr_c,
                },
            );
        }
        for (name, s) in &self.structs {
            env.structs.entry(name.clone()).or_insert_with(|| {
                lattice_core::cert_check::StructDef {
                    name: name.clone(),
                    fields: s.fields.clone(),
                    repr_c: s.repr_c,
                }
            });
        }
        for (name, e) in &self.qualified_enums {
            env.enums.insert(
                name.clone(),
                lattice_core::cert_check::EnumDef {
                    name: name.clone(),
                    variants: e.variants.clone(),
                    repr_c: e.repr_c,
                },
            );
        }
        for (name, e) in &self.enums {
            env.enums
                .entry(name.clone())
                .or_insert_with(|| lattice_core::cert_check::EnumDef {
                    name: name.clone(),
                    variants: e.variants.clone(),
                    repr_c: e.repr_c,
                });
        }
        // Bare spellings of standard types resolve to the standard
        // declaration even when a user type of the same name suppressed the
        // bare fallback map entry (D-119): predicate derivation keys on the
        // rendered head, and a bare `Mem` in a standard signature is the
        // standard `Mem`.
        for (name, s) in &self.qualified_structs {
            if name.starts_with("std::") || name.starts_with("core::") {
                let bare = name.rsplit("::").next().unwrap_or(name);
                env.structs.entry(bare.to_string()).or_insert_with(|| {
                    lattice_core::cert_check::StructDef {
                        name: bare.to_string(),
                        fields: s.fields.clone(),
                        repr_c: s.repr_c,
                    }
                });
            }
        }
        for (name, e) in &self.qualified_enums {
            if name.starts_with("std::") || name.starts_with("core::") {
                let bare = name.rsplit("::").next().unwrap_or(name);
                env.enums.entry(bare.to_string()).or_insert_with(|| {
                    lattice_core::cert_check::EnumDef {
                        name: bare.to_string(),
                        variants: e.variants.clone(),
                        repr_c: e.repr_c,
                    }
                });
            }
        }
        for (name, f) in &self.foreign {
            let mut facts = vec!["Pod".to_string(), "Copy".to_string()];
            if f.thread_safe {
                facts.push("thread_safe".into());
                facts.push("Send".into());
                facts.push("Sync".into());
            }
            env.opaque_facts.insert(name.clone(), facts);
        }
        env
    }

    /// Derive and re-check a predicate, returning the certificate.
    pub fn predicate(
        &self,
        ty: &Type,
        pred: &str,
        span: lattice_ast::Span,
    ) -> Result<PredicateCert, Diagnostic> {
        let env = self.def_env();
        match derive_predicate(&env, ty, pred) {
            Some(cert) => {
                check_predicate(&env, ty, pred, &cert).map_err(|e| {
                    Diagnostic::new(
                        ErrorCode::NotPodCabi,
                        span,
                        format!("{pred} derivation failed for `{}`: {e}", type_key(ty)),
                    )
                    .with_subcode("PREDICATE")
                })?;
                Ok(cert)
            }
            None => {
                let (code, sub) = match pred {
                    "Send" => (ErrorCode::NotSend, "NOT_SEND"),
                    "Sync" => (ErrorCode::NotSync, "NOT_SYNC"),
                    "Copy" => (ErrorCode::NotCopy, "NOT_COPY"),
                    _ => (ErrorCode::NotPodCabi, "PREDICATE"),
                };
                Err(Diagnostic::new(
                    code,
                    span,
                    format!("`{}` does not satisfy `{pred}`", type_key(ty)),
                )
                .with_subcode(sub))
            }
        }
    }

    pub fn holds(&self, ty: &Type, pred: &str) -> bool {
        derive_predicate(&self.def_env(), ty, pred).is_some()
    }

    /// Derived linearity (§4.2): linear unless the type is `Copy`. Tokens
    /// (`Cap`, `LockLevel`, `Region`, `CellTicket`, `Escrow`) are always linear.
    pub fn is_linear(&self, ty: &Type) -> bool {
        // `own T` is a linear capability regardless of what `T` is (§4.2).
        if matches!(ty.kind, TypeKind::Own(_)) {
            return true;
        }
        // `Fin[n]`, `Nat[..]` and `Int` are integer scalars: Copy, never linear.
        // Missing this made a `Fin[n]` parameter look like an owned capability,
        // so a second use of `i` in a body was reported as a double consume.
        if let TypeKind::Path { path, .. } = &ty.kind {
            if let Some(last) = path.segments.last() {
                if matches!(last.name.as_str(), "Fin" | "Nat" | "Int") {
                    return false;
                }
            }
        }
        let head = type_key(ty);
        let simple = head.trim_start_matches("own ").to_string();
        if matches!(
            simple.as_str(),
            "Cap" | "LockLevel" | "Region" | "CellTicket" | "Escrow" | "Ptr" | "Mmio"
        ) {
            return true;
        }
        if let TypeKind::Path { path, .. } = &ty.kind {
            if let Some(last) = path.segments.last() {
                if matches!(
                    last.name.as_str(),
                    "Cap" | "LockLevel" | "Region" | "CellTicket" | "Escrow"
                ) {
                    return true;
                }
            }
        }
        !self.holds(ty, "Copy")
    }

    /// C11 layout of a type when it is layout-bearing, for `sizeof`/`align_of`
    /// and for `#[repr("C")]` static assertions.
    pub fn shape(&self, ty: &Type) -> Option<Shape> {
        match &ty.kind {
            TypeKind::Unit => Some(Shape::Unit),
            TypeKind::Tuple(ts) => Some(Shape::Tuple(
                ts.iter()
                    .map(|t| self.shape(t))
                    .collect::<Option<Vec<_>>>()?,
            )),
            TypeKind::Borrow { .. } => Some(Shape::Ptr),
            TypeKind::Slice(_) => None,
            TypeKind::Path { path, args } => {
                let name = path.segments.last()?.name.clone();
                let segs: Vec<String> = path.segments.iter().map(|s| s.name.clone()).collect();
                match name.as_str() {
                    "bool" => Some(Shape::Bool),
                    "char" => Some(Shape::Char),
                    "u8" | "i8" => Some(Shape::Int {
                        bits: 8,
                        signed: name.starts_with('i'),
                    }),
                    "u16" | "i16" => Some(Shape::Int {
                        bits: 16,
                        signed: name.starts_with('i'),
                    }),
                    "u32" | "i32" | "c_int" | "c_uint" => Some(Shape::Int {
                        bits: 32,
                        signed: name.starts_with('i') || name == "c_int",
                    }),
                    "u64" | "i64" | "c_long" | "c_ulong" | "c_size_t" | "c_ssize_t" | "Fin"
                    | "Int" | "Nat" => Some(Shape::Int {
                        bits: 64,
                        signed: name == "i64" || name == "c_ssize_t",
                    }),
                    "f16" | "bf16" => Some(Shape::Float { bits: 16 }),
                    "f32" => Some(Shape::Float { bits: 32 }),
                    "f64" => Some(Shape::Float { bits: 64 }),
                    "Arr" => {
                        let elem = match args.first()? {
                            TypeArg::Type(t) => t,
                            _ => return None,
                        };
                        let n = match args.get(1)? {
                            TypeArg::Const(e) => const_int(e)? as u64,
                            _ => 1,
                        };
                        Some(Shape::Array(Box::new(self.shape(elem)?), n))
                    }
                    other => {
                        if let Some(s) = self.struct_for_segments(&segs, &[]) {
                            let fields = s
                                .fields
                                .iter()
                                .map(|(n, t)| Some((n.clone(), self.shape(t)?)))
                                .collect::<Option<Vec<_>>>()?;
                            Some(Shape::Struct {
                                name: other.to_string(),
                                fields,
                                repr_c: s.repr_c,
                            })
                        } else if let Some(e) = self.enum_for_segments(&segs, &[]) {
                            Some(Shape::Enum {
                                name: other.to_string(),
                                variants: e.variants.len(),
                                payload_max: None,
                                repr_c: e.repr_c,
                            })
                        } else {
                            Some(Shape::Opaque {
                                name: other.to_string(),
                                size: 8,
                                align: 8,
                            })
                        }
                    }
                }
            }
            _ => None,
        }
    }
}

fn has_repr_c(attrs: &[lattice_ast::surface::Attr]) -> bool {
    attrs.iter().any(|a| match a {
        lattice_ast::surface::Attr::Plain { name, args, .. } => {
            name.name == "repr" && args.iter().any(arg_matches_c)
        }
        _ => false,
    })
}

fn arg_matches_c(arg: &lattice_ast::surface::AttrArg) -> bool {
    match arg {
        lattice_ast::surface::AttrArg::Lit(lattice_ast::surface::AttrValue::Str(s)) => s == "C",
        lattice_ast::surface::AttrArg::NameValue(_, lattice_ast::surface::AttrValue::Str(s)) => {
            s == "C"
        }
        lattice_ast::surface::AttrArg::Flag(id) => id.name == "C",
        _ => false,
    }
}

pub fn const_int(e: &lattice_ast::surface::Expr) -> Option<i128> {
    match &e.kind {
        lattice_ast::surface::ExprKind::Lit(lattice_ast::surface::Lit::Int { value, .. }) => {
            Some(*value)
        }
        lattice_ast::surface::ExprKind::Path { path, .. } => path
            .segments
            .last()
            .and_then(|i| i.name.parse::<i128>().ok()),
        lattice_ast::surface::ExprKind::Unary {
            op: lattice_ast::surface::UnOp::Neg,
            expr,
        } => const_int(expr).map(|v| -v),
        lattice_ast::surface::ExprKind::Binary {
            op: lattice_ast::surface::BinOp::Add,
            lhs,
            rhs,
        } => Some(const_int(lhs)? + const_int(rhs)?),
        lattice_ast::surface::ExprKind::Binary {
            op: lattice_ast::surface::BinOp::Sub,
            lhs,
            rhs,
        } => Some(const_int(lhs)? - const_int(rhs)?),
        lattice_ast::surface::ExprKind::Binary {
            op: lattice_ast::surface::BinOp::Mul,
            lhs,
            rhs,
        } => Some(const_int(lhs)? * const_int(rhs)?),
        _ => None,
    }
}

/// The synthetic enum name for the closed existential over `trait_name`
/// (D-118 step 4). One name per trait: the implementation set is computed
/// over the whole program, so every `any T` occurrence agrees.
pub fn any_enum_name(trait_name: &str) -> String {
    format!("__Any{trait_name}")
}

/// The synthetic enum type for `any <bound>` (wrapped head `__Any...`).
pub fn any_type_of(bound: &lattice_ast::surface::Bound, span: lattice_ast::Span) -> Type {
    let trait_name = bound
        .path
        .segments
        .last()
        .map(|seg| seg.name.clone())
        .unwrap_or_default();
    Type::path(Path::single(Ident::new(any_enum_name(&trait_name), span)))
}

/// Canonical spelling of one bound (`Reader`, `Iterator[u64]`,
/// `Fn(u64) -> bool`): the trait path, its arguments, its sugar.
pub fn bound_key(bound: &lattice_ast::surface::Bound) -> String {
    let mut out = bound.path.text();
    if !bound.args.is_empty() {
        let args = bound
            .args
            .iter()
            .map(|a| match a {
                TypeArg::Type(t) => type_key(t),
                TypeArg::Const(e) => const_int(e)
                    .map(|v| v.to_string())
                    .unwrap_or_else(|| crate::lower::expr_text(e)),
                TypeArg::Lifetime(l) => format!("'{l}"),
                TypeArg::Range(a, b) => format!(
                    "{}..{}",
                    const_int(a)
                        .map(|v| v.to_string())
                        .unwrap_or_else(|| "?".into()),
                    b.as_ref()
                        .and_then(const_int)
                        .map(|v| v.to_string())
                        .unwrap_or_default()
                ),
            })
            .collect::<Vec<_>>()
            .join(", ");
        out = format!("{out}[{args}]");
    }
    if let Some((args, ret)) = &bound.fn_sugar {
        let params = args.iter().map(type_key).collect::<Vec<_>>().join(", ");
        out = format!("{out}({params})");
        if let Some(ret) = ret {
            out = format!("{out} -> {}", type_key(ret));
        }
    }
    out
}

/// Canonical textual key of a type, used for monomorphisation and diagnostics.
pub fn type_key(ty: &Type) -> String {
    match &ty.kind {
        TypeKind::Own(inner) => format!("own {}", type_key(inner)),
        TypeKind::Borrow {
            lifetime,
            mutable,
            inner,
        } => {
            let lt = lifetime
                .as_ref()
                .map(|l| format!("'{l} "))
                .unwrap_or_default();
            format!(
                "&{lt}{}{}",
                if *mutable { "mut " } else { "" },
                type_key(inner)
            )
        }
        TypeKind::Path { path, args } => {
            let base = path
                .segments
                .iter()
                .map(|i| i.name.clone())
                .collect::<Vec<_>>()
                .join("::");
            if args.is_empty() {
                base
            } else {
                let a = args
                    .iter()
                    .map(|a| match a {
                        TypeArg::Type(t) => type_key(t),
                        TypeArg::Const(e) => const_int(e)
                            .map(|v| v.to_string())
                            .unwrap_or_else(|| crate::lower::expr_text(e)),
                        TypeArg::Lifetime(l) => format!("'{l}"),
                        TypeArg::Range(a, b) => format!(
                            "{}..{}",
                            const_int(a)
                                .map(|v| v.to_string())
                                .unwrap_or_else(|| "?".into()),
                            b.as_ref()
                                .and_then(const_int)
                                .map(|v| v.to_string())
                                .unwrap_or_default()
                        ),
                    })
                    .collect::<Vec<_>>()
                    .join(", ");
                format!("{base}[{a}]")
            }
        }
        TypeKind::Slice(t) => format!("[{}]", type_key(t)),
        TypeKind::Tuple(ts) => format!(
            "({})",
            ts.iter().map(type_key).collect::<Vec<_>>().join(", ")
        ),
        TypeKind::Unit => "()".into(),
        TypeKind::Never => "!".into(),
        TypeKind::Some(bound) => format!("some {}", bound_key(bound)),
        TypeKind::Any(bound) => format!("any {}", bound_key(bound)),
    }
}

/// Name of the type constructor, ignoring arguments (`own`/`&` stripped).
/// The kinds a `#[provider(k)]` attribute declares: one per flag or identifier
/// argument, so `#[provider(fs, net)]` marks the trait as the provider of both.
fn provider_kinds(attr: &lattice_ast::surface::Attr) -> Vec<String> {
    use lattice_ast::surface::{AttrArg, AttrValue};
    let lattice_ast::surface::Attr::Plain { args, .. } = attr else {
        return Vec::new();
    };
    args.iter()
        .filter_map(|a| match a {
            AttrArg::Flag(id) => Some(id.name.clone()),
            AttrArg::Lit(AttrValue::Ident(name)) => Some(name.clone()),
            AttrArg::Lit(AttrValue::Str(name)) => Some(name.clone()),
            AttrArg::Lit(AttrValue::Int(_))
            | AttrArg::Lit(AttrValue::Float(_))
            | AttrArg::NameValue(..) => None,
        })
        .collect()
}

pub fn head_name(ty: &Type) -> String {
    match &ty.kind {
        TypeKind::Own(inner) => head_name(inner),
        TypeKind::Borrow { inner, .. } => head_name(inner),
        TypeKind::Path { path, .. } => path
            .segments
            .last()
            .map(|i| i.name.clone())
            .unwrap_or_default(),
        TypeKind::Tuple(_) => "(tuple)".into(),
        TypeKind::Slice(_) => "[T]".into(),
        TypeKind::Unit => "()".into(),
        TypeKind::Never => "!".into(),
        _ => "?".into(),
    }
}

/// Generic arguments of a path type (`Fin[8]` → `8`).
pub fn type_args(ty: &Type) -> &[TypeArg] {
    match &ty.kind {
        TypeKind::Path { args, .. } => args,
        TypeKind::Own(inner) => type_args(inner),
        TypeKind::Borrow { inner, .. } => type_args(inner),
        _ => &[],
    }
}

/// A type argument written as a bare name (`Fin[n]`, `Arr[T, n]`) read as the
/// surface expression it stands for.
///
/// The parser produces `TypeArg::Type(Path { n })` for `Fin[n]` and only
/// `TypeArg::Const` for a literal, so matching `Const` alone silently dropped
/// every symbolic bound — which made `a[i]` with `i: Fin[n]` unprovable.
pub fn type_arg_expr(arg: &TypeArg) -> Option<lattice_ast::surface::Expr> {
    match arg {
        TypeArg::Const(e) => Some(e.clone()),
        TypeArg::Type(t) => match &t.kind {
            TypeKind::Path { path, args } if args.is_empty() && path.segments.len() == 1 => {
                Some(lattice_ast::surface::Expr::new(
                    lattice_ast::surface::ExprKind::Path {
                        path: path.clone(),
                        args: Vec::new(),
                    },
                    t.span,
                ))
            }
            _ => None,
        },
        _ => None,
    }
}

/// `Fin[n]` / `Nat[lo..hi]` bounds as surface expressions.
pub fn index_bound(ty: &Type) -> Option<IndexRange> {
    let head = head_name(ty);
    let args = type_args(ty);
    match head.as_str() {
        "Fin" => {
            let n = args.first().and_then(type_arg_expr);
            n.map(|n| IndexRange {
                lo: None,
                hi_exclusive: Some(n),
            })
        }
        "Nat" => {
            let arg = args.first()?;
            let (lo, hi) = match arg {
                TypeArg::Range(a, b) => (Some(a.clone()), b.clone()),
                _ => return None,
            };
            Some(IndexRange {
                lo,
                hi_exclusive: hi,
            })
        }
        _ => None,
    }
}

#[derive(Clone, Debug)]
pub struct IndexRange {
    pub lo: Option<lattice_ast::surface::Expr>,
    pub hi_exclusive: Option<lattice_ast::surface::Expr>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parse_file;

    fn table(src: &str) -> TypeTable {
        let file = parse_file(src);
        assert!(
            file.diagnostics.is_empty(),
            "{:?}",
            file.diagnostics
                .iter()
                .map(|d| d.message.clone())
                .collect::<Vec<_>>()
        );
        TypeTable::build(&file.items)
    }

    #[test]
    fn scalars_are_copy_and_pod() {
        let t = TypeTable::default();
        for src in ["u64", "i32", "bool", "char", "f64"] {
            let file = parse_file(&format!("fn f(x: {src}) {{}}"));
            let ty = match &file.items[0].kind {
                ItemKind::Fn(f) => f.params[0].ty().cloned().unwrap(),
                _ => unreachable!(),
            };
            assert!(t.holds(&ty, "Copy"), "{src} must be Copy");
            assert!(t.holds(&ty, "Pod"), "{src} must be Pod");
            assert!(!t.is_linear(&ty), "{src} must not be linear");
        }
    }

    #[test]
    fn repr_c_layout_matches_c11() {
        let t = table("#[repr(\"C\")] struct UartTxResult { status_raw: u32, sent: u8 }\n");
        let file = parse_file("fn f(r: UartTxResult) {}");
        let ty = match &file.items[0].kind {
            ItemKind::Fn(f) => f.params[0].ty().cloned().unwrap(),
            _ => unreachable!(),
        };
        let shape = t.shape(&ty).expect("layout");
        assert_eq!(shape.size().unwrap(), 8);
        assert_eq!(shape.offset_of("sent"), Some(4));
        assert!(t.holds(&ty, "Pod"));
        assert!(t.holds(&ty, "CAbi"));
    }

    #[test]
    fn foreign_handle_thread_safety() {
        let t = table(
            "#[foreign(c_type = \"sqlite3*\", null = \"null\", drop = \"sqlite3_close_v2\", thread_safe)] opaque type SqliteDb;\n",
        );
        assert!(t.foreign.contains_key("SqliteDb"));
        assert!(t.foreign["SqliteDb"].thread_safe);
        let file = parse_file("fn f(db: own SqliteDb) {}");
        let ty = match &file.items[0].kind {
            ItemKind::Fn(f) => f.params[0].ty().cloned().unwrap(),
            _ => unreachable!(),
        };
        assert!(t.holds(&ty, "Send"));
        assert!(t.is_linear(&ty), "an own handle is linear");
    }

    #[test]
    fn fin_bounds_are_extracted() {
        let file = parse_file("fn f(i: Fin[8]) {}");
        let ty = match &file.items[0].kind {
            ItemKind::Fn(f) => f.params[0].ty().cloned().unwrap(),
            _ => unreachable!(),
        };
        let r = index_bound(&ty).expect("Fin bound");
        assert!(r.hi_exclusive.is_some());
        assert_eq!(head_name(&ty), "Fin");
    }

    #[test]
    fn secret_types_are_not_public() {
        let t = TypeTable::default();
        let file = parse_file("fn f(s: Secret[u64]) {}");
        let ty = match &file.items[0].kind {
            ItemKind::Fn(f) => f.params[0].ty().cloned().unwrap(),
            _ => unreachable!(),
        };
        assert!(!t.holds(&ty, "Public"));
    }
}
