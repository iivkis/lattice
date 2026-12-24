//! Type table, predicates (`PredicateCert`, §4.1), linearity and C layout.
//!
//! Predicate derivation itself lives in the TCB (`lattice_core::derive_predicate`);
//! this module only builds the environment and reports `E2005`/`E2006` etc.

use lattice_ast::diag::{Diagnostic, ErrorCode};
use lattice_ast::surface::{ImplItem, Item, ItemKind, RetTy, TraitItem, Type, TypeArg, TypeKind};
use lattice_core::{check_predicate, derive_predicate, PredicateCert, Shape, TypeDefEnv};
use std::collections::BTreeMap;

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
}

#[derive(Clone, Debug, Default)]
pub struct TypeTable {
    pub structs: BTreeMap<String, StructInfo>,
    pub enums: BTreeMap<String, EnumInfo>,
    pub aliases: BTreeMap<String, Type>,
    /// `#[foreign(...)]` predicates for opaque handles: (thread_safe, c_type)
    pub foreign: BTreeMap<String, ForeignInfo>,
    /// `opaque type` with no foreign attribute
    pub opaque: BTreeMap<String, String>,
    /// Declared return types of functions and trait methods, by name (§3.1).
    /// A call's result is typed by its signature, never by the callee's name.
    pub sigs: BTreeMap<String, Type>,
    /// Declared return types of the free functions of this program, by name.
    /// A call's result is `Copy` only when such a declaration says so; an
    /// undeclared callee's result is typed by its name and therefore linear
    /// (D-21a).
    pub fns: BTreeMap<String, Type>,
    /// Methods this program declares — `impl` blocks and traits — by the type
    /// they are defined on and then by name (`Counter::total`). A method
    /// declared without `self: own Self` borrows its receiver (§4.3).
    pub methods: BTreeMap<String, BTreeMap<String, MethodSig>>,
    /// The type parameters of the function being lowered that carry a `Copy`
    /// bound (`safe_swap[T: Copy, …]`): a use of such a `T` is `Copy`.
    pub copy_params: Vec<String>,
}

/// A method this program declares (§3.1 `fn total(&self) -> u64;`).
#[derive(Clone, Debug, PartialEq)]
pub struct MethodSig {
    pub ret: Type,
    /// Declared `self: own Self`: the call takes the receiver by value (§4.2).
    pub by_value: bool,
    pub has_self: bool,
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
    pub fn build(items: &[Item], out: &mut Vec<Diagnostic>) -> TypeTable {
        let mut t = TypeTable::default();
        for item in items {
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
                                .map(|v| {
                                    (
                                        v.name.name.clone(),
                                        v.payload.iter().map(|p| p.clone()).collect(),
                                    )
                                })
                                .collect(),
                            repr_c: has_repr_c(&item.attrs),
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
                        }
                    }
                }
                ItemKind::TypeAlias(a) => {
                    t.aliases.insert(a.name.name.clone(), a.ty.clone());
                }
                ItemKind::Fn(f) => {
                    let ret = ret_type_of(&f.ret);
                    t.sigs.insert(f.name.name.clone(), ret.clone());
                    t.fns.insert(f.name.name.clone(), ret);
                }
                ItemKind::Extern(blk) => {
                    // A `bind` block declares ordinary signatures (§7.2): its
                    // results are typed like any other call's, not by the C
                    // symbol's name.
                    for f in &blk.items {
                        t.sigs.insert(f.name.name.clone(), ret_type_of(&f.ret));
                    }
                }
                ItemKind::Trait(tr) => {
                    for item in &tr.items {
                        if let TraitItem::Fn(f) = item {
                            t.sigs.insert(f.name.name.clone(), ret_type_of(&f.ret));
                            insert_method(&mut t.methods, &tr.name.name, &f.name.name, &f.params, &f.ret);
                        }
                    }
                }
                ItemKind::Impl(imp) => {
                    let target = head_name(&imp.self_ty);
                    for item in &imp.items {
                        if let ImplItem::Fn(f) = item {
                            t.sigs.insert(f.name.name.clone(), ret_type_of(&f.ret));
                            insert_method(&mut t.methods, &target, &f.name.name, &f.params, &f.ret);
                        }
                    }
                }
                ItemKind::Mod(m) => {
                    if let Some(inner) = &m.items {
                        let sub = TypeTable::build(inner, out);
                        for (k, v) in sub.structs {
                            t.structs.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.enums {
                            t.enums.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.aliases {
                            t.aliases.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.foreign {
                            t.foreign.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.opaque {
                            t.opaque.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.sigs {
                            t.sigs.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.fns {
                            t.fns.entry(k).or_insert(v);
                        }
                        for (k, v) in sub.methods {
                            let slot = t.methods.entry(k).or_default();
                            for (n, m) in v {
                                slot.entry(n).or_insert(m);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        t
    }

    /// Environment consumed by the TCB's predicate derivation.
    pub fn def_env(&self) -> TypeDefEnv {
        let mut env = TypeDefEnv::default();
        for (name, s) in &self.structs {
            env.structs.insert(
                name.clone(),
                lattice_core::cert_check::StructDef {
                    name: name.clone(),
                    fields: s.fields.clone(),
                    repr_c: s.repr_c,
                },
            );
        }
        for (name, e) in &self.enums {
            env.enums.insert(
                name.clone(),
                lattice_core::cert_check::EnumDef {
                    name: name.clone(),
                    variants: e.variants.clone(),
                    repr_c: e.repr_c,
                },
            );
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

    pub fn opaque_facts_of(&self, name: &str) -> Vec<String> {
        let mut facts = vec!["Pod".to_string(), "Copy".to_string()];
        if let Some(f) = self.foreign.get(name) {
            if f.thread_safe {
                facts.push("Send".into());
                facts.push("Sync".into());
            }
        }
        facts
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
        // A parameter without a mode is `Copy` exactly when its type is (§4.2):
        // a borrow, a slice, a tuple of `Copy` elements, an `Arr[T, n]` of `Copy`
        // elements (`safe_swap[T: Copy](arr: own Arr[T, n], …)`, whose elements
        // `let vi = arr[i];` copies), and a type parameter the declaration
        // bounds by `T: Copy` (D-33).
        if matches!(ty.kind, TypeKind::Borrow { .. } | TypeKind::Slice(_) | TypeKind::Tuple(_) | TypeKind::Unit) {
            return !self.holds(ty, "Copy");
        }
        if let TypeKind::Path { path, args } = &ty.kind {
            if let Some(last) = path.segments.last() {
                if last.name == "Arr" {
                    return match args.first() {
                        Some(TypeArg::Type(elem)) => self.is_linear(elem),
                        _ => false,
                    };
                }
                if !last.name.is_empty() && self.copy_params.iter().any(|c| c == &last.name) {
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
                        if let Some(s) = self.structs.get(other) {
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
                        } else if let Some(e) = self.enums.get(other) {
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

    pub fn shape_env(&self) -> BTreeMap<String, Shape> {
        let mut env = BTreeMap::new();
        for (name, s) in &self.structs {
            let fields = s
                .fields
                .iter()
                .map(|(n, t)| Some((n.clone(), self.shape(t)?)))
                .collect::<Option<Vec<_>>>();
            if let Some(fields) = fields {
                env.insert(
                    name.clone(),
                    Shape::Struct {
                        name: name.clone(),
                        fields,
                        repr_c: s.repr_c,
                    },
                );
            }
        }
        env
    }
}

fn insert_method(
    methods: &mut BTreeMap<String, BTreeMap<String, MethodSig>>,
    target: &str,
    name: &str,
    params: &[lattice_ast::surface::Param],
    ret: &Option<RetTy>,
) {
    use lattice_ast::surface::ParamKind;
    let self_param = params.iter().find_map(|p| match &p.kind {
        ParamKind::SelfValue => Some(true),
        ParamKind::SelfRef { .. } => Some(false),
        _ => None,
    });
    methods.entry(target.to_string()).or_default().insert(
        name.to_string(),
        MethodSig {
            ret: ret_type_of(ret),
            by_value: self_param == Some(true),
            has_self: self_param.is_some(),
        },
    );
}

fn has_repr_c(attrs: &[lattice_ast::surface::Attr]) -> bool {
    attrs.iter().any(|a| match a {
        lattice_ast::surface::Attr::Plain { name, args, .. } => {
            name.name == "repr" && args.iter().any(|arg| arg_matches_c(arg))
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

/// Canonical textual key of a type, used for monomorphisation and diagnostics.
pub fn type_key(ty: &Type) -> String {
    type_key_with(ty, &[])
}

/// `type_key`, with the type parameters that carry a `Copy` bound substituted
/// by a `Copy` scalar (§4.1): `T: Copy` in `safe_swap[T: Copy]` makes `T` a
/// `Copy` type, so a value of type `T` is copied, not moved (D-33).
pub fn type_key_with(ty: &Type, copy_params: &[String]) -> String {
    let k = |t: &Type| type_key_with(t, copy_params);
    if let TypeKind::Path { path, args } = &ty.kind {
        if args.is_empty() && path.segments.len() == 1 {
            if copy_params.iter().any(|c| c == &path.segments[0].name) {
                return "u64".to_string();
            }
        }
    }
    match &ty.kind {
        TypeKind::Own(inner) => format!("own {}", k(inner)),
        TypeKind::Borrow {
            lifetime,
            mutable,
            inner,
        } => {
            let lt = lifetime
                .as_ref()
                .map(|l| format!("'{l} "))
                .unwrap_or_default();
            format!("&{lt}{}{}", if *mutable { "mut " } else { "" }, k(inner))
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
                        TypeArg::Type(t) => k(t),
                        TypeArg::Const(e) => const_int(e)
                            .map(|v| v.to_string())
                            .unwrap_or_else(|| "?".into()),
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
        TypeKind::Slice(t) => format!("[{}]", k(t)),
        TypeKind::Tuple(ts) => format!("({})", ts.iter().map(k).collect::<Vec<_>>().join(", ")),
        TypeKind::Unit => "()".into(),
        TypeKind::Never => "!".into(),
        TypeKind::Impl(bounds) => format!(
            "impl {}",
            bounds
                .iter()
                .map(|b| b
                    .path
                    .segments
                    .last()
                    .map(|i| i.name.clone())
                    .unwrap_or_default())
                .collect::<Vec<_>>()
                .join(" + ")
        ),
        TypeKind::Exists { name, ty, body } => {
            format!("exists {}: {} in {}", name.name, k(ty), k(body))
        }
    }
}

/// Name of the type constructor, ignoring arguments (`own`/`&` stripped).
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
        let mut diags = Vec::new();
        TypeTable::build(&file.items, &mut diags)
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
