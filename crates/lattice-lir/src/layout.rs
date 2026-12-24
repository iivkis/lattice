//! `#[repr("C")]` layout (SPEC §11.1, C11 rules of §4.1).
//!
//! Layout is computed from the surface types an `EraseOptions` supplies; erasure
//! needs it for frame slots, trampoline signatures and `_Static_assert`s. The
//! rules are C11's: fields in declaration order, each at its natural alignment,
//! the aggregate padded to its strictest member.

use lattice_ast::surface::{Item, ItemKind, Type, TypeKind};
use std::collections::BTreeMap;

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
#[derive(Clone, Debug, Default)]
pub struct LayoutEnv {
    /// `struct name -> (repr, field types in declaration order)`
    pub structs: BTreeMap<String, (Repr, Vec<Type>)>,
    /// Explicit layout overrides (`#[repr("C", size = 8)]`-style facts).
    pub fixed: BTreeMap<String, Layout>,
}

impl LayoutEnv {
    pub fn add_struct(&mut self, name: impl Into<String>, repr: Repr, fields: Vec<Type>) {
        self.structs.insert(name.into(), (repr, fields));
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
                    "u32" | "i32" | "f32" | "c_int" | "c_uint" => Some(Layout::new(4, 4)),
                    "u64" | "i64" | "f64" | "c_long" | "c_ulong" | "c_size_t" | "c_ssize_t"
                    | "usize" | "isize" => Some(Layout::new(8, 8)),
                    "u128" | "i128" => Some(Layout::new(16, 16)),
                    "CStr" | "Ptr" | "Str" => Some(Layout::new(8, 8)),
                    "Arr" => None,
                    "Nat" | "Fin" => None,
                    "Cap" | "LockLevel" | "Region" | "CellTicket" | "Escrow" | "Mmio" => None,
                    other => {
                        if let Some(l) = self.fixed.get(other) {
                            return Some(*l);
                        }
                        let (repr, fields) = self.structs.get(other)?;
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

    /// Build the erasure layout from the expanded items of a module, recursing
    /// through nested `mod`s. The CLI's `EraseOptions::default()` used to have
    /// an empty environment, so every user struct erased to `None`: struct
    /// parameters of derived methods (`&self`, `other: S`) disappeared from LIR
    /// and the VM trapped with `E5005` (`LIR value %v is undefined`).
    pub fn from_items(items: &[Item]) -> LayoutEnv {
        fn collect(items: &[Item], env: &mut LayoutEnv) {
            for item in items {
                match &item.kind {
                    ItemKind::Struct(s) => {
                        // Value aggregates carry their fields in declaration
                        // order in the VM/by-value lowering; give every struct
                        // a layout so its parameters and fields survive erasure.
                        env.add_struct(
                            s.name.name.clone(),
                            Repr::C,
                            s.fields.iter().map(|f| f.ty.clone()).collect(),
                        );
                    }
                    ItemKind::Mod(m) => {
                        if let Some(inner) = &m.items {
                            collect(inner, env);
                        }
                    }
                    _ => {}
                }
            }
        }
        let mut env = LayoutEnv::default();
        collect(items, &mut env);
        env
    }

    /// `_Static_assert` lines for every `repr(C)` struct in the environment.
    pub fn static_asserts(&self) -> Vec<String> {
        let mut out = Vec::new();
        for (name, (repr, _)) in &self.structs {
            if *repr != Repr::C {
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
