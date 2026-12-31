//! `#[repr("C")]` layout (SPEC §11.1, C11 rules of §4.1).
//!
//! Layout is computed from the surface types an `EraseOptions` supplies; erasure
//! needs it for frame slots, trampoline signatures and `_Static_assert`s. The
//! rules are C11's: fields in declaration order, each at its natural alignment,
//! the aggregate padded to its strictest member.

use lattice_ast::surface::{Type, TypeKind};
use std::collections::{BTreeMap, BTreeSet};

/// How a type may be laid out.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Repr {
    /// `#[repr("C")]`: C11 aggregate layout.
    C,
    /// Scalar or pointer: already a machine representation.
    Scalar,
    /// Not layout-bearing (erased, or a linear token).
    None,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Layout {
    pub size: u32,
    pub align: u32,
}

impl Layout {
    pub fn new(size: u32, align: u32) -> Layout {
        Layout {
            size,
            align: align.max(1),
        }
    }
    /// Pad `size` up to `align`.
    pub fn round_up(size: u32, align: u32) -> u32 {
        let a = align.max(1);
        size.div_ceil(a) * a
    }
    /// C aggregate layout from `(offset, layout)` field entries.
    pub fn aggregate(fields: &[(u32, Layout)]) -> Layout {
        let mut offset = 0u32;
        let mut align = 1u32;
        for (_, f) in fields {
            offset = Layout::round_up(offset, f.align);
            offset += f.size;
            align = align.max(f.align);
        }
        Layout::new(Layout::round_up(offset, align), align)
    }
    /// The offset of the field at `index`.
    pub fn field_offset(fields: &[Layout], index: usize) -> Option<u32> {
        let mut offset = 0u32;
        let mut align = 1u32;
        for (i, f) in fields.iter().enumerate() {
            offset = Layout::round_up(offset, f.align);
            if i == index {
                return Some(offset);
            }
            offset += f.size;
            align = align.max(f.align);
        }
        None
    }
}

/// The struct definitions erasure needs to lay out aggregates.
#[derive(Clone, Debug, Default, PartialEq)]
pub struct LayoutEnv {
    /// `struct name -> (repr, field types in declaration order)`
    pub structs: BTreeMap<String, (Repr, Vec<Type>)>,
    /// Source field names, when the environment came from parsed declarations.
    /// The older `structs` map remains the layout source for programmatic users.
    pub field_names: BTreeMap<String, Vec<String>>,
    /// Explicit layout overrides (`#[repr("C", size = 8)]`-style facts).
    pub fixed: BTreeMap<String, Layout>,
    /// Aggregates whose fields live in the value rather than in a layout
    /// (enums, and structs without `repr(C)`): carried as one opaque word
    /// when they cross a region (§4.1). `layout()` still reports them as
    /// having no layout.
    pub aggregates: BTreeSet<String>,
    /// Enum variant payloads in declaration order. This is separate from
    /// `aggregates`: the opaque region slot does not describe the payload
    /// layout needed by `VariantGet` (§11.1 L4).
    pub enum_variants: BTreeMap<String, Vec<(String, Vec<Type>)>>,
    /// Generic parameter names corresponding to each enum's type arguments.
    pub enum_generics: BTreeMap<String, Vec<String>>,
    /// Generic parameter names corresponding to each struct's type arguments.
    /// Struct layouts use the same closed-instantiation substitution as enums.
    pub struct_generics: BTreeMap<String, Vec<String>>,
    /// `#[foreign]` opaque handle types (§7.2). A handle has no fields and
    /// no layout table entry; erasure gives it the one machine word it is
    /// stored as (`stored_lir_ty`), which is also its C representation.
    pub foreign: BTreeSet<String>,
}

impl LayoutEnv {
    pub fn add_struct(&mut self, name: impl Into<String>, repr: Repr, fields: Vec<Type>) {
        let name = name.into();
        self.field_names.insert(
            name.clone(),
            (0..fields.len()).map(|i| format!("f{i}")).collect(),
        );
        self.structs.insert(name, (repr, fields));
    }

    /// Add a declaration while retaining its source-level C member names.
    pub fn add_named_struct(
        &mut self,
        name: impl Into<String>,
        repr: Repr,
        fields: Vec<(String, Type)>,
    ) {
        let name = name.into();
        self.field_names.insert(
            name.clone(),
            fields.iter().map(|(field, _)| field.clone()).collect(),
        );
        self.structs
            .insert(name, (repr, fields.into_iter().map(|(_, ty)| ty).collect()));
    }

    /// Record the source-level payload of every variant of an enum. The
    /// flattened types include named struct payloads, so `Project` can use the
    /// same declaration order as construction and pattern matching.
    pub fn add_enum(&mut self, name: impl Into<String>, variants: Vec<(String, Vec<Type>)>) {
        let name = name.into();
        self.aggregates.insert(name.clone());
        self.enum_variants.insert(name.clone(), variants);
        self.enum_generics.entry(name).or_default();
    }

    /// Record generic parameter names for concrete enum payload substitution.
    pub fn add_enum_generics(&mut self, name: impl Into<String>, generics: Vec<String>) {
        self.enum_generics.insert(name.into(), generics);
    }

    /// The layout of `ty`, or `None` when it has no machine representation.
    pub fn layout(&self, ty: &Type) -> Option<Layout> {
        match &ty.kind {
            TypeKind::Unit => Some(Layout::new(0, 1)),
            TypeKind::Never => Some(Layout::new(0, 1)),
            TypeKind::Path { path, .. } => {
                let name = path.segments.last()?.name.clone();
                match name.as_str() {
                    "bool" => Some(Layout::new(1, 1)),
                    "u8" | "i8" => Some(Layout::new(1, 1)),
                    "u16" | "i16" => Some(Layout::new(2, 2)),
                    "u32" | "i32" | "f32" | "char" | "c_int" | "c_uint" => Some(Layout::new(4, 4)),
                    "u64" | "i64" | "f64" | "c_long" | "c_ulong" | "c_size_t" | "c_ssize_t"
                    | "usize" | "isize" => Some(Layout::new(8, 8)),
                    "u128" | "i128" => Some(Layout::new(16, 16)),
                    "CStr" | "Ptr" | "Str" | "str" | "String" | "Vec" | "VecDeque" | "DynVec"
                    | "Box" | "StringBuf" | "ByteBuf" => Some(Layout::new(8, 8)),
                    "Arr" => None,
                    "Nat" | "Fin" => None,
                    "Cap" | "LockLevel" | "Region" | "CellTicket" | "Escrow" | "Mmio" => None,
                    other => {
                        let full = path
                            .segments
                            .iter()
                            .map(|i| i.name.as_str())
                            .collect::<Vec<_>>()
                            .join("::");
                        if let Some(l) = self.fixed.get(&full).or_else(|| self.fixed.get(other)) {
                            return Some(*l);
                        }
                        let (repr, fields) = self
                            .structs
                            .get(&full)
                            .or_else(|| self.structs.get(other))?;
                        if *repr != Repr::C {
                            // Non-`repr(C)` aggregates have no guaranteed layout.
                            return None;
                        }
                        let mut ls = Vec::new();
                        for f in fields {
                            ls.push(self.layout(f)?);
                        }
                        Some(Layout::aggregate(
                            &ls.iter()
                                .enumerate()
                                .map(|(i, l)| (i as u32, *l))
                                .collect::<Vec<_>>(),
                        ))
                    }
                }
            }
            TypeKind::Borrow { .. } | TypeKind::Slice(_) => Some(Layout::new(8, 8)),
            TypeKind::Tuple(ts) => {
                if ts.is_empty() {
                    return Some(Layout::new(0, 1));
                }
                let mut ls = Vec::new();
                for t in ts {
                    ls.push(self.layout(t)?);
                }
                Some(Layout::aggregate(
                    &ls.iter()
                        .enumerate()
                        .map(|(i, l)| (i as u32, *l))
                        .collect::<Vec<_>>(),
                ))
            }
            TypeKind::Own(inner) => self.layout(inner),
            _ => None,
        }
    }

    /// `_Static_assert` lines for every `repr(C)` struct in the environment.
    pub fn static_asserts(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (name, (repr, _)) in &self.structs {
            // A qualified key cannot be spelled as a C identifier here; the
            // layout still serves erasure and execution (D-119).
            if *repr != Repr::C || name.contains("::") {
                continue;
            }
            if let Some(l) = self.layout(&{
                let id = lattice_ast::surface::Ident::new(name.clone(), lattice_ast::Span::dummy());
                lattice_ast::surface::Type::path(lattice_ast::surface::Path::single(id))
            }) {
                out.push(format!(
                    "_Static_assert(sizeof({name}) == {0}, \"lat: {name} layout\");",
                    l.size
                ));
                out.push(format!(
                    "_Static_assert(_Alignof({name}) == {0}, \"lat: {name} alignment\");",
                    l.align
                ));
            }
        }
        out
    }
}

/// A `const` expression as a `u32` array length, when it literally is one.
pub fn const_u32(e: &lattice_ast::surface::Expr) -> Option<u32> {
    match &e.kind {
        lattice_ast::surface::ExprKind::Lit(lattice_ast::surface::Lit::Int { value, .. }) => {
            u32::try_from(*value).ok()
        }
        lattice_ast::surface::ExprKind::Path { path, .. } => path
            .segments
            .last()
            .and_then(|i| i.name.parse::<u32>().ok()),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn parse_type(src: &str) -> Type {
        crate::test_type(src)
    }

    fn env() -> LayoutEnv {
        let mut e = LayoutEnv::default();
        e.add_struct(
            "UartTxResult",
            Repr::C,
            vec![parse_type("u32"), parse_type("u8")],
        );
        e.add_struct("Pair", Repr::C, vec![parse_type("u8"), parse_type("u32")]);
        e.add_struct(
            "Triple",
            Repr::C,
            vec![parse_type("u8"), parse_type("u32"), parse_type("u8")],
        );
        e.add_struct("Opaque", Repr::None, vec![parse_type("u64")]);
        e
    }

    #[test]
    fn c_aggregate_layout_matches_c11() {
        let e = env();
        let l = e.layout(&parse_type("UartTxResult")).unwrap();
        assert_eq!(l.size, 8, "u32 + u8 pads to 8");
        assert_eq!(l.align, 4);
        let p = e.layout(&parse_type("Pair")).unwrap();
        assert_eq!(p.size, 8, "u8 + pad + u32 has size 8 in C11");
        assert_eq!(p.align, 4);
        let t = e.layout(&parse_type("Triple")).unwrap();
        assert_eq!(t.size, 12, "u8, u32, u8 pads to 12");
        assert_eq!(t.align, 4);
    }

    #[test]
    fn erased_tokens_have_no_layout() {
        let e = env();
        assert!(e.layout(&parse_type("Cap[sql]")).is_none());
        assert!(e.layout(&parse_type("Fin[8]")).is_none());
        assert!(e.layout(&parse_type("Opaque")).is_none());
    }

    #[test]
    fn static_asserts_are_generated_for_repr_c_only() {
        let e = env();
        let lines = e.static_asserts();
        assert!(lines
            .iter()
            .any(|l| l.contains("sizeof(UartTxResult) == 8")));
        assert!(!lines.iter().any(|l| l.contains("Opaque")));
    }

    #[test]
    fn pointers_and_tuples_are_laid_out() {
        let e = env();
        assert_eq!(e.layout(&parse_type("&u8")).unwrap().size, 8);
        let t = e.layout(&parse_type("(u8, u64)")).unwrap();
        assert_eq!(t.size, 16);
        assert_eq!(t.align, 8);
    }
}
