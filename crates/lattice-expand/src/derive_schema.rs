//! Typed traversal schemas used by the remaining §12.2 derive generators.
//!
//! The surface generator and the executor must not independently invent a
//! field order. This module turns the already validated declarations into a
//! bounded schema; `lattice-ast::derive` owns its stable encoding.

use crate::types::{const_int, type_key};
use lattice_ast::derive as schema;
use lattice_ast::surface::*;
use std::collections::{BTreeMap, BTreeSet};

pub struct SchemaBuilder {
    declarations: Vec<Item>,
    generic_names: BTreeSet<String>,
    types: Vec<schema::DeriveType>,
    interned: BTreeMap<String, u32>,
}

impl SchemaBuilder {
    pub fn new(items: &[Item]) -> Self {
        let mut declarations = Vec::new();
        collect_declarations(items, &mut declarations);
        let mut generic_names = BTreeSet::new();
        for item in &declarations {
            let generics = match &item.kind {
                ItemKind::Struct(s) => Some(&s.generics),
                ItemKind::Enum(e) => Some(&e.generics),
                ItemKind::Fn(f) => Some(&f.generics),
                ItemKind::Trait(t) => Some(&t.generics),
                ItemKind::Impl(i) => Some(&i.generics),
                _ => None,
            };
            if let Some(generics) = generics {
                generic_names.extend(generics.params.iter().map(GenericParam::name));
            }
        }
        Self {
            declarations,
            generic_names,
            types: Vec::new(),
            interned: BTreeMap::new(),
        }
    }

    /// Treat `names` (the enclosing function's type and const parameters) as
    /// open generics rather than as opaque named types. A template lowered at
    /// its declaration site sees `T`, not the instantiation: a bare `T` must
    /// become `Generic("T")` so monomorphisation closes it, and so the
    /// call-site validation can tell "a type parameter, bounded at the
    /// declaration" from "an unknown type".
    pub fn with_generics(&mut self, names: &BTreeSet<String>) -> &mut Self {
        self.generic_names.extend(names.iter().cloned());
        self
    }

    pub fn for_item(&mut self, item: &Item) -> Option<schema::DeriveSchema> {
        let (name, generics, span) = match &item.kind {
            ItemKind::Struct(s) => (s.name.name.clone(), &s.generics, item.span),
            ItemKind::Enum(e) => (e.name.name.clone(), &e.generics, item.span),
            _ => return None,
        };
        let args = generics
            .params
            .iter()
            .map(|p| match p {
                GenericParam::Lifetime(l, _) => TypeArg::Lifetime(l.clone()),
                GenericParam::Type(id, _) => TypeArg::Type(Type::path(Path::single(id.clone()))),
                GenericParam::Const(id, _) => TypeArg::Const(Expr::new(
                    ExprKind::Path {
                        path: Path::single(id.clone()),
                        args: Vec::new(),
                    },
                    id.span,
                )),
            })
            .collect::<Vec<_>>();
        let ty = Type::new(
            TypeKind::Path {
                path: Path::single(Ident::new(name, span)),
                args,
            },
            span,
        );
        self.for_type(&ty)
    }

    /// Build a schema for an actual (possibly closed) type. In particular,
    /// `for_type(G[u64])` maps the declaration's `T` to `u64` while walking
    /// fields; it does not merely rename a generic node in the old schema.
    pub fn for_type(&mut self, ty: &Type) -> Option<schema::DeriveSchema> {
        self.interned.clear();
        self.types.clear();
        let root = self.intern_type(ty, &BTreeMap::new());
        Some(schema::DeriveSchema::new(
            std::mem::take(&mut self.types),
            root,
        ))
    }

    fn intern_type(&mut self, ty: &Type, env: &BTreeMap<String, TypeArg>) -> u32 {
        let ty = crate::types::substitute(ty, env);
        let key = type_key(&ty);
        if let Some(id) = self.interned.get(&key) {
            return *id;
        }
        let id = self.types.len() as u32;
        // Reserve before descending so recursive declarations are finite.
        self.types.push(schema::DeriveType::Opaque(key.clone()));
        self.interned.insert(key.clone(), id);
        let node = self.make_type(&ty, env);
        self.types[id as usize] = node;
        id
    }

    fn make_type(&mut self, ty: &Type, env: &BTreeMap<String, TypeArg>) -> schema::DeriveType {
        match &ty.kind {
            TypeKind::Unit | TypeKind::Never => schema::DeriveType::Unit,
            TypeKind::Tuple(items) => schema::DeriveType::Tuple(
                items
                    .iter()
                    .map(|item| self.intern_type(item, env))
                    .collect(),
            ),
            TypeKind::Own(inner) | TypeKind::Borrow { inner, .. } => {
                // Ownership and borrowing affect checking, not the stored
                // payload schema. Borrowed Deserialize fields are rejected
                // before this schema is used. `Ref` shares the payload node
                // instead of duplicating an aggregate declaration.
                let id = self.intern_type(inner, env);
                schema::DeriveType::Ref(id)
            }
            TypeKind::Slice(inner) => {
                if path_last(inner) == Some("u8") {
                    schema::DeriveType::Bytes
                } else {
                    let id = self.intern_type(inner, env);
                    schema::DeriveType::Vec(id)
                }
            }
            TypeKind::Path { path, args } => self.path_type(path, args, env),
            TypeKind::Impl(_) | TypeKind::Exists { .. } => schema::DeriveType::Opaque(type_key(ty)),
        }
    }

    fn path_type(
        &mut self,
        path: &Path,
        args: &[TypeArg],
        env: &BTreeMap<String, TypeArg>,
    ) -> schema::DeriveType {
        let name = path.segments.last().map(|i| i.name.as_str()).unwrap_or("");
        let type_arg = |index: usize| {
            args.get(index).and_then(|arg| match arg {
                TypeArg::Type(ty) => Some(ty.clone()),
                _ => None,
            })
        };
        match name {
            "bool" => schema::DeriveType::Bool,
            "char" => schema::DeriveType::Char,
            "str" => schema::DeriveType::Str,
            "String" | "StringBuf" => schema::DeriveType::String,
            "Bytes" | "ByteBuf" => schema::DeriveType::Bytes,
            "u8" | "u16" | "u32" | "u64" | "usize" | "i8" | "i16" | "i32" | "i64" | "isize" => {
                let bits = match name {
                    "u8" | "i8" => 8,
                    "u16" | "i16" => 16,
                    "u32" | "i32" => 32,
                    _ => 64,
                };
                schema::DeriveType::Int {
                    bits,
                    signed: name.starts_with('i') || name == "isize",
                }
            }
            "f16" | "bf16" | "f32" | "f64" => schema::DeriveType::Float {
                kind: match name {
                    "f16" => lattice_ast::core::FloatTy::F16,
                    "bf16" => lattice_ast::core::FloatTy::BF16,
                    "f32" => lattice_ast::core::FloatTy::F32,
                    _ => lattice_ast::core::FloatTy::F64,
                },
            },
            "Option" => {
                let Some(inner) = type_arg(0) else {
                    return schema::DeriveType::Opaque("Option<?>".into());
                };
                let id = self.intern_type(&inner, env);
                schema::DeriveType::Option(id)
            }
            "Result" => {
                let (Some(ok), Some(err)) = (type_arg(0), type_arg(1)) else {
                    return schema::DeriveType::Opaque("Result<?>".into());
                };
                let ok = self.intern_type(&ok, env);
                let err = self.intern_type(&err, env);
                schema::DeriveType::Result(ok, err)
            }
            "Secret" => {
                let Some(inner) = type_arg(0) else {
                    return schema::DeriveType::Opaque("Secret<?>".into());
                };
                let id = self.intern_type(&inner, env);
                schema::DeriveType::Secret(id)
            }
            "Vec" => {
                let Some(inner) = type_arg(0) else {
                    return schema::DeriveType::Opaque("Vec<?>".into());
                };
                let id = self.intern_type(&inner, env);
                schema::DeriveType::Vec(id)
            }
            "Arr" => {
                let (Some(inner), Some(len_arg)) = (type_arg(0), args.get(1)) else {
                    return schema::DeriveType::Opaque("Arr<?>".into());
                };
                let elem = self.intern_type(&inner, env);
                let len = match len_arg {
                    TypeArg::Const(expr) => const_int(expr).map(|n| n.max(0) as u64),
                    _ => None,
                };
                match len {
                    Some(len) => schema::DeriveType::Array { elem, len },
                    None => schema::DeriveType::Opaque(format!(
                        "Arr[{}:{}]",
                        type_key(&inner),
                        match len_arg {
                            TypeArg::Const(expr) => crate::lower::expr_text(expr),
                            _ => "?".into(),
                        }
                    )),
                }
            }
            _ => {
                if path.segments.len() == 1 && args.is_empty() && self.generic_names.contains(name)
                {
                    return schema::DeriveType::Generic(name.to_string());
                }
                self.make_named(path, args)
            }
        }
    }

    fn make_named(&mut self, path: &Path, args: &[TypeArg]) -> schema::DeriveType {
        let name = path.segments.last().map(|i| i.name.as_str()).unwrap_or("");
        let Some(decl) = self
            .declarations
            .iter()
            .find(|item| match &item.kind {
                ItemKind::Struct(s) => s.name.name == name,
                ItemKind::Enum(e) => e.name.name == name,
                _ => false,
            })
            .cloned()
        else {
            return schema::DeriveType::Opaque(path.text());
        };
        match &decl.kind {
            ItemKind::Struct(s) => {
                let map = generic_map(&s.generics, args);
                let rename_all = type_rename(&decl.attrs, "rename_all");
                let fields = s
                    .fields
                    .iter()
                    .map(|field| self.schema_field(field, &map, rename_all.as_deref()))
                    .collect();
                schema::DeriveType::Struct(schema::DeriveStruct {
                    name: s.name.name.clone(),
                    fields,
                })
            }
            ItemKind::Enum(e) => {
                let map = generic_map(&e.generics, args);
                let rename_all = type_rename(&decl.attrs, "rename_all");
                let rename_fields = type_rename(&decl.attrs, "rename_all_fields");
                let variants = e
                    .variants
                    .iter()
                    .map(|variant| {
                        let variant_wire = rename_name(
                            &variant.name.name,
                            rename_all.as_deref(),
                            explicit_rename(&variant.attrs),
                        );
                        let fields = if variant.named {
                            variant
                                .fields
                                .iter()
                                .map(|field| {
                                    let wire = rename_name(
                                        &field.name.name,
                                        rename_fields.as_deref().or(rename_all.as_deref()),
                                        explicit_rename(&field.attrs),
                                    );
                                    self.schema_field_with_wire(field, &map, wire)
                                })
                                .collect()
                        } else {
                            variant
                                .payload
                                .iter()
                                .enumerate()
                                .map(|(index, ty)| schema::DeriveField {
                                    name: index.to_string(),
                                    wire: index.to_string(),
                                    ty: self.intern_type(ty, &map),
                                    flags: 0,
                                })
                                .collect()
                        };
                        schema::DeriveVariant {
                            name: variant.name.name.clone(),
                            wire: variant_wire,
                            named: variant.named,
                            flags: variant_flags(&variant.attrs),
                            fields,
                        }
                    })
                    .collect();
                schema::DeriveType::Enum(schema::DeriveEnum {
                    name: e.name.name.clone(),
                    variants,
                })
            }
            _ => unreachable!(),
        }
    }

    fn schema_field(
        &mut self,
        field: &FieldDecl,
        env: &BTreeMap<String, TypeArg>,
        rename_all: Option<&str>,
    ) -> schema::DeriveField {
        let wire = rename_name(&field.name.name, rename_all, explicit_rename(&field.attrs));
        self.schema_field_with_wire(field, env, wire)
    }

    fn schema_field_with_wire(
        &mut self,
        field: &FieldDecl,
        env: &BTreeMap<String, TypeArg>,
        wire: String,
    ) -> schema::DeriveField {
        schema::DeriveField {
            name: field.name.name.clone(),
            wire,
            ty: self.intern_type(&field.ty, env),
            flags: field_flags(&field.attrs),
        }
    }
}

fn collect_declarations(items: &[Item], out: &mut Vec<Item>) {
    for item in items {
        if let ItemKind::Mod(m) = &item.kind {
            if let Some(inner) = &m.items {
                collect_declarations(inner, out);
            }
        }
        out.push(item.clone());
    }
}

fn path_last(ty: &Type) -> Option<&str> {
    match &ty.kind {
        TypeKind::Path { path, .. } => path.segments.last().map(|i| i.name.as_str()),
        _ => None,
    }
}

fn generic_map(generics: &Generics, args: &[TypeArg]) -> BTreeMap<String, TypeArg> {
    generics
        .params
        .iter()
        .zip(args.iter())
        .map(|(param, arg)| (param.name(), arg.clone()))
        .collect()
}

fn explicit_rename(attrs: &[Attr]) -> Option<String> {
    attrs.iter().find_map(|attr| {
        let Attr::Plain { name, args, .. } = attr else {
            return None;
        };
        if name.name != "ser" {
            return None;
        }
        args.iter().find_map(|arg| match arg {
            AttrArg::NameValue(id, AttrValue::Str(value)) if id.name == "rename" => {
                Some(value.clone())
            }
            _ => None,
        })
    })
}

fn type_rename(attrs: &[Attr], key: &str) -> Option<String> {
    attrs.iter().find_map(|attr| {
        let Attr::Plain { name, args, .. } = attr else {
            return None;
        };
        if name.name != "ser" {
            return None;
        }
        args.iter().find_map(|arg| match arg {
            AttrArg::NameValue(id, AttrValue::Str(value)) if id.name == key => Some(value.clone()),
            _ => None,
        })
    })
}

fn rename_name(name: &str, case: Option<&str>, explicit: Option<String>) -> String {
    if let Some(explicit) = explicit {
        return explicit;
    }
    match case {
        Some("snake_case") => snake_case(name),
        Some("camelCase") => {
            let snake = snake_case(name);
            let mut parts = snake.split('_');
            let Some(first) = parts.next() else {
                return snake;
            };
            let mut out = first.to_string();
            for part in parts {
                let mut chars = part.chars();
                if let Some(first) = chars.next() {
                    out.extend(first.to_uppercase());
                    out.push_str(chars.as_str());
                }
            }
            out
        }
        Some("PascalCase") => snake_case(name)
            .split('_')
            .filter(|part| !part.is_empty())
            .map(|part| {
                let mut chars = part.chars();
                chars
                    .next()
                    .map(|first| first.to_uppercase().collect::<String>() + chars.as_str())
                    .unwrap_or_default()
            })
            .collect(),
        _ => name.to_string(),
    }
}

fn snake_case(name: &str) -> String {
    let mut out = String::new();
    let chars = name.chars().collect::<Vec<_>>();
    for (index, c) in chars.iter().copied().enumerate() {
        if c.is_uppercase()
            && index > 0
            && (chars
                .get(index - 1)
                .is_some_and(|previous| previous.is_lowercase() || previous.is_numeric())
                || (chars
                    .get(index - 1)
                    .is_some_and(|previous| previous.is_uppercase())
                    && chars.get(index + 1).is_some_and(|next| next.is_lowercase())))
        {
            out.push('_');
        }
        out.extend(c.to_lowercase());
    }
    out
}

fn field_flags(attrs: &[Attr]) -> u8 {
    let mut flags = 0;
    for attr in attrs {
        let Attr::Plain { name, args, .. } = attr else {
            continue;
        };
        for arg in args {
            let option = match arg {
                AttrArg::Flag(id) | AttrArg::NameValue(id, _) => id.name.as_str(),
                _ => continue,
            };
            flags |= match (name.name.as_str(), option) {
                ("ser", "skip") => schema::SER_SKIP,
                ("ser", "default") => schema::SER_DEFAULT,
                ("ser", "transparent") => schema::SER_TRANSPARENT,
                ("dbg", "skip") => schema::DBG_SKIP,
                ("dbg", "redacted") => schema::DBG_REDACTED,
                _ => 0,
            };
        }
    }
    flags
}

fn variant_flags(attrs: &[Attr]) -> u8 {
    let mut flags = field_flags(attrs);
    if attrs
        .iter()
        .any(|attr| matches!(attr, Attr::Plain { name, .. } if name.name == "default"))
    {
        flags |= schema::DEFAULT_VARIANT;
    }
    flags
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renaming_is_deterministic() {
        assert_eq!(
            rename_name("HTTPServer", Some("snake_case"), None),
            "http_server"
        );
        assert_eq!(
            rename_name("some_field", Some("camelCase"), None),
            "someField"
        );
        assert_eq!(
            rename_name("some_field", Some("PascalCase"), None),
            "SomeField"
        );
    }
}
